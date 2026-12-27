#include "models.h"

#include <cinttypes>
#include <vector>

void llama_model_superintelligence::load_arch_hparams(llama_model_loader & ml) {
    ml.get_key(LLM_KV_ATTENTION_LAYERNORM_RMS_EPS, hparams.f_norm_rms_eps);

    const bool found_swa = ml.get_key(LLM_KV_ATTENTION_SLIDING_WINDOW, hparams.n_swa, false);
    if (found_swa && hparams.n_swa > 0) {
        hparams.swa_type = LLAMA_SWA_TYPE_STANDARD;
        load_swa_pattern(ml, 4);

        hparams.rope_freq_base_train_swa  = hparams.rope_freq_base_train;
        hparams.rope_freq_scale_train_swa = hparams.rope_freq_scale_train;
        ml.get_key(LLM_KV_ROPE_FREQ_BASE_SWA, hparams.rope_freq_base_train_swa, false);
    } else {
        hparams.swa_type = LLAMA_SWA_TYPE_NONE;
    }

    hparams.f_final_logit_softcapping = 0.0f;
    ml.get_key(LLM_KV_FINAL_LOGIT_SOFTCAPPING, hparams.f_final_logit_softcapping, false);

    hparams.attn_res_block_size = 0;
    ml.get_key(LLM_KV_ATTN_RES_BLOCK_SIZE, hparams.attn_res_block_size, false);

    type = LLM_TYPE_UNKNOWN;
}

void llama_model_superintelligence::load_arch_tensors(llama_model_loader & ml) {
    LLAMA_LOAD_LOCALS;

    tok_embd = create_tensor(tn(LLM_TENSOR_TOKEN_EMBD, "weight"), {n_embd, n_vocab}, 0);

    output_norm = create_tensor(tn(LLM_TENSOR_OUTPUT_NORM, "weight"), {n_embd}, 0);
    output      = create_tensor(tn(LLM_TENSOR_OUTPUT,      "weight"), {n_embd, n_vocab}, TENSOR_NOT_REQUIRED);
    if (output == NULL) {
        output = create_tensor(tn(LLM_TENSOR_TOKEN_EMBD, "weight"), {n_embd, n_vocab}, TENSOR_DUPLICATED);
    }

    const bool use_attn_res = hparams.attn_res_block_size > 0;
    if (use_attn_res) {
        output_res_query = create_tensor(tn(LLM_TENSOR_OUTPUT_RES_QUERY, "weight"), {n_embd}, 0);
    }

    const int64_t n_embd_q = n_embd_head_k * n_head;

    for (int i = 0; i < n_layer; ++i) {
        auto & layer = layers[i];

        layer.attn_norm = create_tensor(tn(LLM_TENSOR_ATTN_NORM, "weight", i), {n_embd}, 0);

        create_tensor_qkv(layer, i, n_embd, n_embd_q, n_embd_k_gqa, n_embd_v_gqa, 0);
        layer.wo = create_tensor(tn(LLM_TENSOR_ATTN_OUT, "weight", i), {n_embd_q, n_embd}, 0);

        layer.attn_q_norm = create_tensor(tn(LLM_TENSOR_ATTN_Q_NORM, "weight", i), {n_embd_head_k}, TENSOR_NOT_REQUIRED);
        layer.attn_k_norm = create_tensor(tn(LLM_TENSOR_ATTN_K_NORM, "weight", i), {n_embd_head_k}, TENSOR_NOT_REQUIRED);

        const auto gate_name = tn(LLM_TENSOR_ATTN_GATE, "weight", i);
        if (const auto * gate_meta = ml.get_tensor_meta(gate_name.str().c_str())) {
            const int64_t n_gate = gate_meta->ne[1];
            if (n_gate != n_head && n_gate != n_embd_q) {
                throw std::runtime_error(format("superintelligence: unexpected attn_gate dim %" PRId64 " in layer %d", n_gate, i));
            }
            layer.wqkv_gate = create_tensor(gate_name, {n_embd, n_gate}, 0);
        }

        if (i > 0) {
            layer.attn_vres_lambda = create_tensor(tn(LLM_TENSOR_ATTN_VRES_LAMBDA, "weight", i), {1}, TENSOR_NOT_REQUIRED);
        }

        if (use_attn_res) {
            layer.attn_res_query = create_tensor(tn(LLM_TENSOR_ATTN_RES_QUERY, "weight", i), {n_embd}, 0);
            layer.ffn_res_query  = create_tensor(tn(LLM_TENSOR_FFN_RES_QUERY,  "weight", i), {n_embd}, 0);
        }

        layer.attn_post_norm = create_tensor(tn(LLM_TENSOR_ATTN_POST_NORM, "weight", i), {n_embd}, TENSOR_NOT_REQUIRED);

        layer.ffn_norm      = create_tensor(tn(LLM_TENSOR_FFN_NORM,      "weight", i), {n_embd},       0);
        layer.ffn_gate      = create_tensor(tn(LLM_TENSOR_FFN_GATE,      "weight", i), {n_embd, n_ff}, 0);
        layer.ffn_up        = create_tensor(tn(LLM_TENSOR_FFN_UP,        "weight", i), {n_embd, n_ff}, 0);
        layer.ffn_down      = create_tensor(tn(LLM_TENSOR_FFN_DOWN,      "weight", i), {n_ff, n_embd}, 0);
        layer.ffn_post_norm = create_tensor(tn(LLM_TENSOR_FFN_POST_NORM, "weight", i), {n_embd},       TENSOR_NOT_REQUIRED);
    }
}

std::unique_ptr<llm_graph_context> llama_model_superintelligence::build_arch_graph(const llm_graph_params & params) const {
    if (hparams.swa_type == LLAMA_SWA_TYPE_STANDARD) {
        return std::make_unique<graph<true>>(params);
    }
    return std::make_unique<graph<false>>(params);
}

template <bool iswa>
llama_model_superintelligence::graph<iswa>::graph(const llm_graph_params & params) : llm_graph_context(params) {
    const int64_t n_embd_head = hparams.n_embd_head_k();
    GGML_ASSERT(n_embd_head == hparams.n_embd_head_v());

    ggml_tensor * cur;
    ggml_tensor * inpL = build_inp_embd(model.tok_embd);

    ggml_tensor * inp_pos = build_inp_pos();

    using inp_attn_type = std::conditional_t<iswa, llm_graph_input_attn_kv_iswa, llm_graph_input_attn_kv>;
    inp_attn_type * inp_attn = nullptr;
    if constexpr (iswa) {
        inp_attn = build_attn_inp_kv_iswa();
    } else {
        inp_attn = build_attn_inp_kv();
    }

    ggml_tensor * inp_out_ids = build_inp_out_ids();

    const float kq_scale = 1.0f / sqrtf(float(n_embd_head));

    const uint32_t block_size   = hparams.attn_res_block_size;
    const bool     use_attn_res = block_size > 0;

    auto build_attn_res = [&](const std::vector<ggml_tensor *> & blocks, ggml_tensor * partial, ggml_tensor * query) -> ggml_tensor * {
        std::vector<ggml_tensor *> sources = blocks;
        if (partial != nullptr) {
            sources.push_back(partial);
        }
        if (sources.size() == 1) {
            return sources[0];
        }
        ggml_tensor * V = ggml_view_3d(ctx0, sources[0], n_embd, 1, n_tokens, sources[0]->nb[1], sources[0]->nb[1], 0);
        for (size_t s = 1; s < sources.size(); ++s) {
            ggml_tensor * next = ggml_view_3d(ctx0, sources[s], n_embd, 1, n_tokens, sources[s]->nb[1], sources[s]->nb[1], 0);
            V = ggml_concat(ctx0, V, next, 1);
        }
        ggml_tensor * K      = ggml_rms_norm(ctx0, V, hparams.f_norm_rms_eps);
        ggml_tensor * q_view = ggml_reshape_3d(ctx0, query, n_embd, 1, 1);
        ggml_tensor * logits = ggml_mul_mat(ctx0, K, q_view);
        ggml_tensor * alpha  = ggml_soft_max(ctx0, logits);
        ggml_tensor * V_t    = ggml_cont(ctx0, ggml_transpose(ctx0, V));
        ggml_tensor * mixed  = ggml_mul_mat(ctx0, V_t, alpha);
        return ggml_reshape_2d(ctx0, mixed, n_embd, n_tokens);
    };

    ggml_tensor * v0 = nullptr;
    std::vector<ggml_tensor *> blocks;
    ggml_tensor * partial = nullptr;
    if (use_attn_res) {
        blocks.push_back(inpL);
    }

    for (int il = 0; il < n_layer; ++il) {
        const auto & layer = model.layers[il];

        ggml_tensor * attn_src = use_attn_res ? build_attn_res(blocks, partial, layer.attn_res_query) : inpL;
        res->t_layer_inp[il] = attn_src;

        ggml_tensor * inpSA = inpL;

        cur = build_norm(attn_src, layer.attn_norm, NULL, LLM_NORM_RMS, il);
        cb(cur, "attn_norm", il);

        ggml_tensor * attn_inp = cur;

        {
            auto [Qcur, Kcur, Vcur] = build_qkv(layer, attn_inp, n_embd_head, n_head, n_head_kv, il);

            if (il == 0) {
                v0 = Vcur;
            } else if (layer.attn_vres_lambda && v0 != nullptr) {
                ggml_tensor * lam = ggml_sigmoid(ctx0, layer.attn_vres_lambda);
                Vcur = ggml_add(ctx0, Vcur, ggml_mul(ctx0, ggml_sub(ctx0, v0, Vcur), lam));
                cb(Vcur, "Vcur_vres", il);
            }

            if (layer.attn_q_norm) {
                Qcur = build_norm(Qcur, layer.attn_q_norm, NULL, LLM_NORM_RMS, il);
                cb(Qcur, "Qcur_normed", il);
            }
            if (layer.attn_k_norm) {
                Kcur = build_norm(Kcur, layer.attn_k_norm, NULL, LLM_NORM_RMS, il);
                cb(Kcur, "Kcur_normed", il);
            }

            Qcur = build_rope(Qcur, inp_pos, il);
            Kcur = build_rope(Kcur, inp_pos, il);

            cb(Qcur, "Qcur", il);
            cb(Kcur, "Kcur", il);
            cb(Vcur, "Vcur", il);

            cur = build_attn(inp_attn, NULL, NULL, Qcur, Kcur, Vcur, nullptr, nullptr, nullptr, kq_scale, il);
            cb(cur, "attn_out_raw", il);

            if (!use_attn_res && il == n_layer - 1 && inp_out_ids) {
                cur   = ggml_get_rows(ctx0,   cur, inp_out_ids);
                inpSA = ggml_get_rows(ctx0, inpSA, inp_out_ids);
                if (layer.wqkv_gate) {
                    attn_inp = ggml_get_rows(ctx0, attn_inp, inp_out_ids);
                }
            }

            if (layer.wqkv_gate) {
                const int64_t n_cur = cur->ne[1];
                ggml_tensor * gate = build_lora_mm(layer.wqkv_gate, attn_inp);
                gate = ggml_sigmoid(ctx0, gate);
                cb(gate, "attn_gate", il);
                if (layer.wqkv_gate->ne[1] == n_head) {
                    cur  = ggml_reshape_3d(ctx0, cur,  n_embd_head, n_head, n_cur);
                    gate = ggml_reshape_3d(ctx0, gate, 1,           n_head, n_cur);
                    cur  = ggml_mul(ctx0, cur, gate);
                    cur  = ggml_reshape_2d(ctx0, cur,  n_embd_head * n_head, n_cur);
                } else {
                    cur = ggml_mul(ctx0, cur, gate);
                }
                cb(cur, "attn_gated", il);
            }

            cur = build_lora_mm(layer.wo, cur);
            cb(cur, "attn_out", il);
        }

        if (layer.attn_post_norm) {
            cur = build_norm(cur, layer.attn_post_norm, NULL, LLM_NORM_RMS, il);
            cb(cur, "attn_post_norm", il);
        }

        ggml_tensor * ffn_inp;
        if (use_attn_res) {
            partial = (partial == nullptr) ? cur : ggml_add(ctx0, partial, cur);
            ffn_inp = build_attn_res(blocks, partial, layer.ffn_res_query);
        } else {
            ffn_inp = ggml_add(ctx0, cur, inpSA);
        }
        cb(ffn_inp, "ffn_inp", il);

        cur = build_norm(ffn_inp, layer.ffn_norm, NULL, LLM_NORM_RMS, il);
        cb(cur, "ffn_norm", il);

        cur = build_ffn(cur,
                layer.ffn_up,   NULL,
                layer.ffn_gate, NULL,
                layer.ffn_down, NULL,
                NULL, LLM_FFN_SILU, LLM_FFN_PAR, il);
        cb(cur, "ffn_out", il);

        if (layer.ffn_post_norm) {
            cur = build_norm(cur, layer.ffn_post_norm, NULL, LLM_NORM_RMS, il);
            cb(cur, "ffn_post_norm", il);
        }

        if (use_attn_res) {
            partial = ggml_add(ctx0, partial, cur);
            partial = build_cvec(partial, il);
            cb(partial, "l_out", il);
            if ((uint32_t)(il + 1) % block_size == 0 && (il + 1) < n_layer) {
                blocks.push_back(partial);
                partial = nullptr;
            }
        } else {
            cur = ggml_add(ctx0, cur, ffn_inp);
            cur = build_cvec(cur, il);
            cb(cur, "l_out", il);
            inpL = cur;
        }
    }

    if (use_attn_res) {
        inpL = build_attn_res(blocks, partial, model.output_res_query);
        if (inp_out_ids) {
            inpL = ggml_get_rows(ctx0, inpL, inp_out_ids);
        }
    }

    cur = build_norm(inpL, model.output_norm, NULL, LLM_NORM_RMS, -1);
    cb(cur, "result_norm", -1);
    res->t_embd = cur;

    cur = build_lora_mm(model.output, cur);

    if (hparams.f_final_logit_softcapping > 0.0f) {
        cur = ggml_scale(ctx0, cur, 1.0f / hparams.f_final_logit_softcapping);
        cur = ggml_tanh(ctx0, cur);
        cur = ggml_scale(ctx0, cur, hparams.f_final_logit_softcapping);
    }

    cb(cur, "result_output", -1);
    res->t_logits = cur;
}

template struct llama_model_superintelligence::graph<false>;
template struct llama_model_superintelligence::graph<true>;
