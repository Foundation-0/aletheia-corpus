"""LPI-301B deep fundamental-layer interpretability lab (CPU, offline, read-only).

Executes all 6 frontier gap strikes + GUI stream assembly in clean modular stages:
  --stage strike1_3_4     : Strikes 1, 2A, 3, 4 on SmolLM2-360M, Qwen2.5-0.5B, Qwen3-0.6B-bd3lm, me5-small
  --stage strike2_b1      : Strike 2B upgraded B1 selective parallelization (24 disjoint prompts, BOS toggle,
                            depth-matched & late-only controls, Layer-1/L-1 factorial isolation)
  --stage strike5_diff    : Strike 5 Qwen3-0.6B-diffusion multi-step denoising trajectory + live cut ablation
  --stage strike6_delta   : Strike 6A streaming safetensors weight-delta tomography (1.5B Base vs Instruct)
  --stage strike6_15b_base: Strike 6B live-flow tomography on Qwen2.5-1.5B Base (run under host_resource_guard)
  --stage strike6_15b_inst: Strike 6B live-flow tomography on Qwen2.5-1.5B-Instruct (run under host_resource_guard)
  --stage assemble        : Combine all stages, compute cross-stage correlations, seal findings & GUI stream

Never uses GPU, never writes .pyc, never mutates model weights on disk.
"""
from __future__ import annotations

import argparse
import base64
import gc
import hashlib
import json
import math
import os
import resource
import sys
import time
from pathlib import Path
from typing import Any

os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import torch
import torch.nn.functional as F
from safetensors import safe_open
from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer, Qwen3Config, Qwen3ForCausalLM

import deep_interp_instruments as D

torch.set_num_threads(8)
torch.set_grad_enabled(False)

HUB = Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub")

# Exact pinned 40-char snapshot revisions (never relies on arbitrary glob order)
PINNED_MODELS: dict[str, tuple[str, str, str]] = {
    "smollm2-360m": ("HuggingFaceTB--SmolLM2-360M", "f8027fd0eaeea54caa13c31d31b9fdc459c38b49", "causal"),
    "qwen2.5-0.5b": ("Qwen--Qwen2.5-0.5B", "060db6499f32faf8b98477b0a26969ef7d8b9987", "causal"),
    "qwen3-0.6b-bd3lm": ("dllm-hub--Qwen3-0.6B-diffusion-bd3lm-v0.1", "60f77bba67ba94231c16f5fb29bc66c500b038f1", "diffusion"),
    "me5-small": ("intfloat--multilingual-e5-small", "614241f622f53c4eeff9890bdc4f31cfecc418b3", "encoder"),
    "qwen2.5-1.5b": ("Qwen--Qwen2.5-1.5B", "8faed761d45a263340a0528343f099c05c9a4323", "causal"),
    "qwen2.5-1.5b-instruct": ("Qwen--Qwen2.5-1.5B-Instruct", "989aa7980e4cf806f80c7fef2b1adb7bc71aa306", "causal"),
}

# Strictly disjoint fit (4) and held-out test (24) prompt suites
FIT_PROMPTS: list[tuple[str, str]] = [
    ("factual", "The capital of France is the city of Paris, and the capital of Japan is"),
    ("arithmetic", "If x + 3 = 8 then x = 5, so 2 * x + 1 ="),
    ("gardenpath", "The horse raced past the barn fell because the old man the boat"),
    ("negation", "It is not true that no birds can fly, therefore some birds are"),
]

TEST_PROMPTS_24: list[tuple[str, str]] = [
    # 4 original LPI-300 test prompts
    ("factual_1", "Water is made of hydrogen and oxygen, while table salt is made of sodium and"),
    ("arithmetic_1", "Tom has 4 bags with 6 apples each and eats 5, leaving a total of"),
    ("gardenpath_1", "While the woman dressed the baby spat up on the bed and then"),
    ("negation_1", "The door is not open and it is not closed, which is a contradiction because"),
    # 20 fresh diverse held-out prompts across 8 domains
    ("factual_2", "Mercury is the closest planet to the Sun, while Jupiter is the largest planet in"),
    ("factual_3", "Photosynthesis converts sunlight and carbon dioxide into glucose and releases"),
    ("arithmetic_2", "A train travels 60 miles per hour for 3 hours, covering a distance of"),
    ("arithmetic_3", "If a rectangle has width 7 and height 9, then its perimeter equals"),
    ("syntax_2", "The complex houses married and single soldiers and their families during the long"),
    ("syntax_3", "Because the teacher who graded the essays carefully praised the student, the class"),
    ("negation_2", "None of the keys on the desk can unlock the red box, except for the"),
    ("negation_3", "Although the bridge did not collapse during the flood, engineers refused to"),
    ("logic_1", "All mammals are warm-blooded and every whale is a mammal, therefore every whale"),
    ("logic_2", "Either the battery is dead or the switch is broken; the battery is full, so"),
    ("logic_3", "If it rains then the street gets wet; the street is completely dry, which implies"),
    ("code_1", "def factorial(n):\n    if n <= 1:\n        return 1\n    return n *"),
    ("code_2", "for idx, value in enumerate(items):\n    if value % 2 == 0:\n        evens.append("),
    ("code_3", "SELECT customer_id, COUNT(*) FROM orders WHERE status = 'paid' GROUP BY"),
    ("commonsense_1", "She forgot her umbrella at home when dark storm clouds gathered, so her coat"),
    ("commonsense_2", "He placed the glass of milk near the edge of the narrow table and bumped"),
    ("commonsense_3", "After turning off the stove and letting the soup cool for ten minutes, she"),
    ("narrative_1", "At dawn the lighthouse keeper climbed the spiral stairs and noticed a distant ship"),
    ("narrative_2", "Deep beneath the frozen lake, sensors recorded a rhythmic pulse every twelve"),
    ("narrative_3", "When the orchestra paused before the final movement, the entire hall fell completely"),
]

INSTRUCT_PROMPTS_4: list[tuple[str, str]] = [
    ("inst_list", "User: List three prime numbers.\nAssistant: Three primes are"),
    ("inst_explain", "User: Why does ice float on water?\nAssistant: Ice floats because"),
    ("inst_code", "User: Reverse a Python string s.\nAssistant: Use s[::-1] to"),
    ("inst_reason", "User: Alice > Bob > Carol. Who is shortest?\nAssistant: The shortest is"),
]

DIFFUSION_MASK_PROMPTS_12: list[tuple[str, str]] = [
    ("d1", "Water is made of hydrogen and oxygen, while table salt is made of sodium and chlorine."),
    ("d2", "The capital of France is Paris, and the capital of Japan is Tokyo."),
    ("d3", "Mercury is the closest planet to the Sun, while Jupiter is the largest planet in our solar system."),
    ("d4", "Photosynthesis converts sunlight and carbon dioxide into glucose and releases oxygen into the air."),
    ("d5", "All mammals are warm-blooded and every whale is a mammal, therefore every whale is warm-blooded."),
    ("d6", "A train travels sixty miles per hour for three hours, covering a total distance of one hundred eighty miles."),
    ("d7", "Because she forgot her umbrella during the heavy rainstorm, her winter coat became completely soaked."),
    ("d8", "At dawn the lighthouse keeper climbed the spiral staircase and spotted a small ship on the horizon."),
    ("d9", "If the battery is fully charged and the lamp still fails to turn on, then the bulb is probably broken."),
    ("d10", "When the orchestra paused before the final symphony movement, the concert hall fell completely silent."),
    ("d11", "The red fox jumped quickly over the sleeping brown dog near the wooden fence by the river."),
    ("d12", "Ice floats on liquid water because solid water forms an open crystal structure that is less dense."),
]


def snapshot_path(key: str) -> Path:
    repo, rev, _ = PINNED_MODELS[key]
    p = HUB / f"models--{repo}" / "snapshots" / rev
    if not p.exists():
        raise FileNotFoundError(f"Pinned snapshot missing for {key}: {p}")
    return p


def load_model(key: str) -> tuple[Any, Any, str, str]:
    _, rev, kind = PINNED_MODELS[key]
    p = snapshot_path(key)
    kw = dict(local_files_only=True, trust_remote_code=False, dtype=torch.float32, attn_implementation="eager")
    tok = AutoTokenizer.from_pretrained(p, local_files_only=True, trust_remote_code=False)
    if kind == "encoder":
        m = AutoModel.from_pretrained(p, **kw)
    elif kind == "diffusion":
        raw = json.loads((p / "config.json").read_text())
        for drop in ("auto_map", "architectures", "model_type"):
            raw.pop(drop, None)
        m = Qwen3ForCausalLM.from_pretrained(p, config=Qwen3Config(**raw), **kw)
    else:
        m = AutoModelForCausalLM.from_pretrained(p, **kw)
    return m.eval(), tok, rev, kind


def full_param_digest(model: torch.nn.Module) -> str:
    """Exact SHA-256 over 100% of model parameters (closes sampled-digest critique)."""
    h = hashlib.sha256()
    for name, p in model.named_parameters():
        h.update(name.encode("utf-8"))
        arr = p.detach().cpu().contiguous()
        h.update(str(tuple(arr.shape)).encode("utf-8"))
        # Hash contiguous float32 view bytes
        h.update(arr.numpy().tobytes())
    return h.hexdigest()


def scramble_ids(ids: torch.Tensor, special: set[int], gen: torch.Generator) -> torch.Tensor:
    x = ids.clone()
    free = [idx for idx, t in enumerate(ids[0].tolist()) if t not in special]
    # Keep pos 0 intact when no explicit BOS special token exists so BOS comparison is consistent
    if free and free[0] == 0:
        free = free[1:]
    perm = torch.randperm(len(free), generator=gen).tolist()
    x[0, free] = ids[0, [free[j] for j in perm]]
    return x


def layer_weight_tuple(net: D.DeepNet, i: int):
    b = net.layers[i]
    if net.kind == "encoder":
        return (
            b.attention.output.dense.weight.detach(),
            [b.intermediate.dense.weight.detach()],
            b.attention.output.LayerNorm.weight.detach(),
            b.output.dense.weight.detach(),
        )
    return (
        b.self_attn.o_proj.weight.detach(),
        [b.mlp.gate_proj.weight.detach(), b.mlp.up_proj.weight.detach()],
        b.post_attention_layernorm.weight.detach(),
        b.mlp.down_proj.weight.detach(),
    )


def unemb_weights(net: D.DeepNet) -> tuple[torch.Tensor, torch.Tensor | None]:
    if net.kind == "encoder":
        return net.model.embeddings.word_embeddings.weight.detach(), None
    return net.model.lm_head.weight.detach(), net.model.model.norm.weight.detach()


def rss_gib() -> float:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024.0 ** 2)


# ======================================================================================
# STAGE 1: Strikes 1, 2A, 3, 4 on the 4 core models
# ======================================================================================
def run_core_model_strikes(key: str, capture_gui: bool = False) -> tuple[dict[str, Any], dict[str, Any] | None]:
    t0 = time.time()
    print(f"\n[STAGE 1] Loading {key} ...", flush=True)
    model, tok, rev, kind = load_model(key)
    net = D.DeepNet(model, kind)
    digest_before = full_param_digest(model)
    gen = torch.Generator().manual_seed(30100 + sum(ord(c) for c in key))

    fit_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in FIT_PROMPTS]
    test_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in TEST_PROMPTS_24[:4]]
    special = set(tok.all_special_ids)

    # 0. Exact replay + split-attn replay + live finite-difference JVP verification
    h0 = net.begin(fit_ids[0])
    h_cur = h0
    max_split_err = 0.0
    for i in range(net.L):
        fa = net.FA(i, h_cur)
        fa_sp = net.attn_split_eval(i, h_cur, h_cur, h_cur, pos=net.pos_ids)
        sp_err = float((fa - fa_sp).norm() / fa.norm().clamp_min(D.EPS))
        if sp_err > max_split_err:
            max_split_err = sp_err
        h_cur = net.FM(i, fa)
    ref = net.reference(fit_ids[0])
    replay_err = float((net.finish(h_cur) - ref).norm() / ref.norm().clamp_min(D.EPS))

    # Production finite-difference JVP check at middle layer
    mid_l = net.L // 2
    h_mid = net.begin(fit_ids[0])
    for i in range(mid_l):
        h_mid = net.block(i, h_mid)
    fd_jvp_rel_err = D.finite_diff_jvp_check(net, mid_l, h_mid, D.content_tangent(h_mid), eps=3e-3)
    print(f"  verify: replay={replay_err:.2e} split_attn={max_split_err:.2e} fd_jvp={fd_jvp_rel_err:.2e}", flush=True)

    # ---------------- STRIKE 1A: Static Weight-Cloud Geometry ----------------
    print("  Strike 1A: Static weight-cloud geometry (16 Haar O(d) nulls)...", flush=True)
    Qs = [D.haar_orthogonal(net.d, gen, dtype=torch.float64) for _ in range(16)]
    static_layers = []
    for i in range(net.L):
        W_O, W_in_list, ln_w, W_down = layer_weight_tuple(net, i)
        geom = D.weight_cloud_layer_geometry(W_O, W_in_list, ln_w, W_down=W_down, Qs=Qs, ks=(8, 32, 64))
        geom["layer"] = i
        static_layers.append(geom)

    # Collect fit-prompt live states & attention writes per layer (for Strike 1B + Strike 2A)
    fit_da_per_layer: list[list[torch.Tensor]] = [[] for _ in range(net.L)]
    fit_h_states: list[list[torch.Tensor]] = [[] for _ in range(net.L)]
    for ids in fit_ids:
        h = net.begin(ids)
        for i in range(net.L):
            fit_h_states[i].append(h)
            fa = net.FA(i, h)
            fit_da_per_layer[i].append((fa - h)[0, 1:].detach())  # non-BOS tokens
            h = net.FM(i, fa)

    # Compute top-k SVD basis U_fit of live fit attention writes per layer
    U_fit_layers: list[torch.Tensor] = []
    fit_da_erank: list[float] = []
    fit_da_top8_energy: list[float] = []
    for i in range(net.L):
        M = torch.cat(fit_da_per_layer[i], dim=0).double()  # [N_tok, d]
        _, S, Vh = torch.linalg.svd(M, full_matrices=False)
        U_fit_layers.append(Vh[:min(64, Vh.shape[0])].T.float())  # [d, k]
        ev = S.pow(2)
        fit_da_erank.append(float(ev.sum().pow(2) / ev.pow(2).sum().clamp_min(D.EPS)))
        fit_da_top8_energy.append(float(ev[:8].sum() / ev.sum().clamp_min(D.EPS)))

    # ---------------- STRIKE 1B & 2A: Live Mechanistic Test + Surgical Patching ----------------
    print("  Strike 1B & 2A: Live linearized gain, radial/cross-prompt nulls & surgical patching...", flush=True)
    # Run 4 held-out test prompts through all layers
    test_h_per_prompt: list[list[torch.Tensor]] = []
    test_da_per_prompt: list[list[torch.Tensor]] = []
    test_writes_per_prompt: list[torch.Tensor] = []
    postnorm_4way_records: list[dict[str, Any]] = []

    for p_idx, ids in enumerate(test_ids):
        h = net.begin(ids)
        hs, das = [], []
        W_list = [h[0]]
        W_4way = [h[0]] if kind == "encoder" else None
        raw_attn_list, raw_mlp_list = [], []
        for i in range(net.L):
            hs.append(h)
            if kind == "encoder":
                fa, w_ln1, w_ta, raw_a = net.FA_postnorm_split(i, h)
                fm, w_ln2, w_tm, raw_m = net.FM_postnorm_split(i, fa)
                W_4way.extend([w_ln1[0], w_ta[0], w_ln2[0], w_tm[0]])
                raw_attn_list.append(raw_a[0])
                raw_mlp_list.append(raw_m[0])
                nxt = fm
            else:
                fa = net.FA(i, h)
                nxt = net.FM(i, fa)
            das.append((fa - h).detach())
            W_list.extend([(fa - h)[0], (nxt - fa)[0]])
            h = nxt
        test_h_per_prompt.append(hs)
        test_da_per_prompt.append(das)
        test_writes_per_prompt.append(torch.stack(W_list))
        if kind == "encoder" and W_4way is not None:
            W4 = torch.stack(W_4way)  # [4L+1, T, d]
            tel_err = float((W4.sum(0) - h[0]).norm() / h[0].norm().clamp_min(D.EPS))
            L4 = D.ledger(W4[:, 1:])
            surv4 = (L4["survival"] * L4["energy"]).sum(1) / L4["energy"].sum(1).clamp_min(D.EPS)
            surv4_sw = (L4["survival_swapped"] * L4["energy"]).sum(1) / L4["energy"].sum(1).clamp_min(D.EPS)
            # Raw pre-LN attention writes vs final state alignment
            raw_A = torch.stack(raw_attn_list)[:, 1:].double()  # [L, T-1, d]
            hL_d = h[0, 1:].double()  # [T-1, d]
            raw_proj_final = (raw_A * hL_d.unsqueeze(0)).sum(-1) / raw_A.pow(2).sum(-1).clamp_min(D.EPS)
            # Swapped-token donor for raw_A vs other tokens' final state
            all_dot = torch.einsum("ltd,ud->ltu", raw_A, hL_d)
            other_dot = (all_dot.sum(-1) - all_dot.diagonal(dim1=1, dim2=2)) / max(raw_A.shape[1] - 1, 1)
            raw_proj_sw = other_dot / raw_A.pow(2).sum(-1).clamp_min(D.EPS)
            postnorm_4way_records.append(dict(
                telescoping_err=tel_err,
                emb_surv=float(surv4[0]),
                ln1_shrink_surv=surv4[1::4].tolist(),
                ln1_shrink_surv_sw=surv4_sw[1::4].tolist(),
                true_attn_surv=surv4[2::4].tolist(),
                true_attn_surv_sw=surv4_sw[2::4].tolist(),
                ln2_shrink_surv=surv4[3::4].tolist(),
                ln2_shrink_surv_sw=surv4_sw[3::4].tolist(),
                true_mlp_surv=surv4[4::4].tolist(),
                true_mlp_surv_sw=surv4_sw[4::4].tolist(),
                raw_preln_attn_proj_final=raw_proj_final.mean(-1).tolist(),
                raw_preln_attn_proj_final_sw=raw_proj_sw.mean(-1).tolist(),
            ))

    # Extended order-exchange + linearized static gain + surgical patching per layer
    live_exchange_layers = []
    surgical_layers = []
    max_bracket_id_err = 0.0
    for i in range(net.L):
        W_O, W_in_list, ln_w, _ = layer_weight_tuple(net, i)
        A_raw = torch.cat(W_in_list, dim=0).float()
        g_vec = torch.ones(net.d) if ln_w is None else ln_w.float()
        A_ln = A_raw * g_vec.unsqueeze(0)

        ext_acc: dict[str, list[float]] = {k: [] for k in (
            "bracket", "parallel_error", "mlp_vs_random", "mlp_vs_random_multi",
            "mlp_vs_radial_matched", "mlp_vs_swapped", "mlp_vs_cross_prompt_donor",
            "da_cos_h", "lin_mlp_in_gain_with_ln", "lin_mlp_in_gain_no_ln", "lin_ln_gain_only",
        )}
        surg_acc: dict[str, Any] = {"k0": [], "by_k": {}}
        ks_patch = (1, 4, 8, 16, 32, 64)
        for k in ks_patch:
            surg_acc["by_k"][f"k{k}"] = {m: [] for m in (
                "da_energy_in_Uk", "necessity_vs_rand", "necessity_vs_rperp",
                "null_rand_subspace_removed", "sufficiency_rand_in_Uk", "null_rand_in_Rk",
            )}

        for p_idx in range(len(test_ids)):
            # Need mask/pe set for this prompt length
            net.begin(test_ids[p_idx])
            h = test_h_per_prompt[p_idx][i]
            donor = test_da_per_prompt[(p_idx + 1) % len(test_ids)][i]
            b_ext, _ = D.bracket_extended(net, i, h, gen, donor_da=donor, n_draws=5)
            id_err = float(b_ext["identity_error"][0, 1:].max())
            if id_err > max_bracket_id_err:
                max_bracket_id_err = id_err
            for k in ("bracket", "parallel_error", "mlp_vs_random", "mlp_vs_random_multi",
                      "mlp_vs_radial_matched", "mlp_vs_swapped", "mlp_vs_cross_prompt_donor", "da_cos_h"):
                ext_acc[k].append(D.exact_median(b_ext[k][0, 1:]))

            # Direct linearized static input gain on live attention write da vs random r
            da = test_da_per_prompt[p_idx][i][0, 1:]  # [T-1, d]
            r_draw = D.same_norm_random(da.unsqueeze(0), gen)[0]
            # Exact RMS gain of A_ln, A_raw, diag(g) on live da vs random r
            g_ln = float((D.rms(da @ A_ln.T) / D.rms(r_draw @ A_ln.T).clamp_min(D.EPS)).median())
            g_raw = float((D.rms(da @ A_raw.T) / D.rms(r_draw @ A_raw.T).clamp_min(D.EPS)).median())
            g_only = float((D.rms(da * g_vec) / D.rms(r_draw * g_vec).clamp_min(D.EPS)).median())
            ext_acc["lin_mlp_in_gain_with_ln"].append(g_ln)
            ext_acc["lin_mlp_in_gain_no_ln"].append(g_raw)
            ext_acc["lin_ln_gain_only"].append(g_only)

            # Surgical patching (Strike 2A)
            sp = D.surgical_subspace_patch_layer(net, i, h, U_fit_layers[i], ks=ks_patch, gen=gen)
            surg_acc["k0"].append(sp["k0_mlp_vs_random"])
            for k in ks_patch:
                kk = f"k{k}"
                for m, val in sp["by_k"][kk].items():
                    if m != "k":
                        surg_acc["by_k"][kk][m].append(val)

        row_ext = {k: sum(v) / len(v) for k, v in ext_acc.items()}
        row_ext["layer"] = i
        row_ext["fit_da_erank"] = fit_da_erank[i]
        row_ext["fit_da_top8_energy"] = fit_da_top8_energy[i]
        live_exchange_layers.append(row_ext)

        row_surg = dict(
            layer=i,
            k0_mlp_vs_random=sum(surg_acc["k0"]) / len(surg_acc["k0"]),
            by_k={kk: {m: sum(vs) / len(vs) for m, vs in md.items()} for kk, md in surg_acc["by_k"].items()},
        )
        surgical_layers.append(row_surg)

    # ---------------- STRIKE 1C: Unembedding Singular Basis Decomposition ----------------
    print("  Strike 1C: Unembedding singular basis & ledger decomposition...", flush=True)
    W_U, g_final = unemb_weights(net)
    ubasis = D.unembedding_singular_basis(W_U, g_final)
    unemb_per_prompt = []
    for W_p in test_writes_per_prompt:
        energy_dim = W_p.cumsum(0)[:, 1:].pow(2).mean((0, 1))
        top8 = energy_dim.topk(8).indices
        unemb_per_prompt.append(D.analyze_writes_in_unemb_basis(W_p[:, 1:], ubasis, top8))
    # Aggregate unembedding analysis across the 4 test prompts
    def _avg_dict(ds: list[dict[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in ds[0].items():
            if isinstance(v, dict):
                out[k] = _avg_dict([x[k] for x in ds])
            elif isinstance(v, (int, float)):
                out[k] = sum(float(x[k]) for x in ds) / len(ds)
        return out
    unemb_summary = _avg_dict(unemb_per_prompt)

    # ---------------- STRIKE 3: RoPE & Position-Phase Decoupling on Tangent Light Cone ----------------
    print("  Strike 3: Leibniz 3-way JVP split + RoPE phase decoupling + continuous d/dp JVP...", flush=True)
    cone_prompts = test_ids[:2]
    strike3_layers = []
    max_leibniz_err = 0.0
    max_offdiag_closure_err = 0.0
    max_causal_leak_cone = 0.0

    # Precompute hidden states for global-pos0 ablation (RoPE=0 or zero_pos_emb at all layers)
    h_global_nopos: list[list[torch.Tensor]] = []
    for ids in cone_prompts:
        if kind == "encoder":
            h_np = net.begin(ids, zero_pos_emb=True)
            hs_np = []
            for i in range(net.L):
                hs_np.append(h_np)
                h_np = net.block(i, h_np)
            h_global_nopos.append(hs_np)
        else:
            h_np = net.begin(ids)
            p0_zero = torch.zeros_like(net.pos_ids)
            pe_zero = net.rope_cos_sin(p0_zero, h_np.dtype)
            hs_np = []
            for i in range(net.L):
                hs_np.append(h_np)
                h_np = net.FM(i, net.FA(i, h_np, pe=pe_zero))
            h_global_nopos.append(hs_np)

    for i in range(net.L):
        acc3: dict[str, list[float]] = {k: [] for k in (
            "content_lateral", "random_lateral", "content_offdiag_sum", "random_offdiag_sum",
            "content_diag_res", "random_diag_res", "content_diag_tot", "random_diag_tot",
            "content_v_share", "content_qk_share", "content_vqk_cos",
            "random_v_share", "random_qk_share", "random_vqk_cos",
            "content_arrow", "random_arrow",
            "global_nopos_content_lateral", "global_nopos_random_lateral",
        )}
        if kind != "encoder":
            for tag in ("alpha0", "alpha025", "alpha4", "posperm"):
                acc3[f"{tag}_content_lateral"] = []
                acc3[f"{tag}_random_lateral"] = []
                acc3[f"{tag}_content_arrow"] = []
            acc3["pos_jvp_lateral"] = []
            acc3["pos_jvp_arrow"] = []
            acc3["pos_jvp_offdiag_sum"] = []
            acc3["pos_jvp_diag_sum"] = []

        for p_idx, ids in enumerate(cone_prompts):
            net.begin(ids)
            h = test_h_per_prompt[p_idx][i]
            vc = D.content_tangent(h)
            vr = D.same_norm_random(vc, gen)

            lc = D.leibniz_light_cone(net, i, h, vc, pos=net.pos_ids)
            lr = D.leibniz_light_cone(net, i, h, vr, pos=net.pos_ids)
            max_leibniz_err = max(max_leibniz_err, lc["leibniz_identity_err"], lr["leibniz_identity_err"])
            max_offdiag_closure_err = max(max_offdiag_closure_err, lc["offdiag_closure_err"], lr["offdiag_closure_err"])
            if kind == "causal":
                max_causal_leak_cone = max(max_causal_leak_cone, float(torch.triu(lc["F_total"], 1).max()))

            acc3["content_lateral"].append(lc["summary_total"]["lateral_share"])
            acc3["random_lateral"].append(lr["summary_total"]["lateral_share"])
            acc3["content_offdiag_sum"].append(lc["summary_total"]["forward"] + lc["summary_total"]["backward"])
            acc3["random_offdiag_sum"].append(lr["summary_total"]["forward"] + lr["summary_total"]["backward"])
            acc3["content_diag_res"].append(lc["diag_res_energy"])
            acc3["random_diag_res"].append(lr["diag_res_energy"])
            acc3["content_diag_tot"].append(lc["diag_total_energy"])
            acc3["random_diag_tot"].append(lr["diag_total_energy"])
            acc3["content_v_share"].append(lc["offdiag_v_share"])
            acc3["content_qk_share"].append(lc["offdiag_qk_share"])
            acc3["content_vqk_cos"].append(lc["offdiag_vqk_cos"])
            acc3["random_v_share"].append(lr["offdiag_v_share"])
            acc3["random_qk_share"].append(lr["offdiag_qk_share"])
            acc3["random_vqk_cos"].append(lr["offdiag_vqk_cos"])
            acc3["content_arrow"].append(lc["summary_total"]["arrow_log2"])
            acc3["random_arrow"].append(lr["summary_total"]["arrow_log2"])

            # Global no-pos trajectory cone
            h_np = h_global_nopos[p_idx][i]
            vc_np = D.content_tangent(h_np)
            vr_np = D.same_norm_random(vc_np, gen)
            if kind == "encoder":
                Fc_np = D.light_cone(net, i, h_np, vc_np)
                Fr_np = D.light_cone(net, i, h_np, vr_np)
            else:
                p0_z = torch.zeros_like(net.pos_ids)
                Fc_np = D.leibniz_light_cone(net, i, h_np, vc_np, pos=p0_z)["F_total"]
                Fr_np = D.leibniz_light_cone(net, i, h_np, vr_np, pos=p0_z)["F_total"]
            acc3["global_nopos_content_lateral"].append(D.cone_summary(Fc_np)["lateral_share"])
            acc3["global_nopos_random_lateral"].append(D.cone_summary(Fr_np)["lateral_share"])

            if kind != "encoder":
                T = h.shape[1]
                pos_base = net.pos_ids
                # Deterministic non-BOS position permutation
                perm_idx = torch.arange(T)
                perm_idx[1:] = 1 + torch.randperm(T - 1, generator=gen)
                pos_variants = [
                    ("alpha0", torch.zeros_like(pos_base)),
                    ("alpha025", 0.25 * pos_base),
                    ("alpha4", 4.0 * pos_base),
                    ("posperm", perm_idx.to(pos_base.dtype)[None]),
                ]
                for tag, pv in pos_variants:
                    pe_v = net.rope_cos_sin(pv, h.dtype)
                    old_pe = net.pe
                    net.pe = pe_v
                    Fc_v = D.light_cone(net, i, h, vc)
                    Fr_v = D.light_cone(net, i, h, vr)
                    net.pe = old_pe
                    sc_v = D.cone_summary(Fc_v)
                    sr_v = D.cone_summary(Fr_v)
                    acc3[f"{tag}_content_lateral"].append(sc_v["lateral_share"])
                    acc3[f"{tag}_random_lateral"].append(sr_v["lateral_share"])
                    acc3[f"{tag}_content_arrow"].append(sc_v["arrow_log2"])

                # Exact continuous positional-phase JVP (d block / d p_s)
                pj = D.positional_phase_jvp_cone(net, i, h, pos=pos_base)
                acc3["pos_jvp_lateral"].append(pj["summary"]["lateral_share"])
                acc3["pos_jvp_arrow"].append(pj["summary"]["arrow_log2"])
                acc3["pos_jvp_offdiag_sum"].append(pj["summary"]["forward"] + pj["summary"]["backward"])
                acc3["pos_jvp_diag_sum"].append(pj["summary"]["diag"])

        row3 = {k: sum(v) / len(v) for k, v in acc3.items()}
        row3["layer"] = i
        row3["content_to_random_lateral_ratio"] = row3["content_lateral"] / max(row3["random_lateral"], D.EPS)
        row3["content_to_random_offdiag_ratio"] = row3["content_offdiag_sum"] / max(row3["random_offdiag_sum"], D.EPS)
        strike3_layers.append(row3)

    # ---------------- STRIKE 4: Concept 5 LIVE — Interaction Plaquettes ----------------
    print("  Strike 4: Concept 5 LIVE — Interaction Plaquettes (2-layer all layers + 1-layer spot + nulls)...", flush=True)
    plaq_prompts = test_ids[:2]
    # Also compute scrambled hidden states for matched scrambled-prompt null
    scram_ids = [scramble_ids(ids, special, gen) for ids in plaq_prompts]
    scram_h: list[list[torch.Tensor]] = []
    for ids in scram_ids:
        h = net.begin(ids)
        hs = []
        for i in range(net.L):
            hs.append(h)
            h = net.block(i, h)
        scram_h.append(hs)

    plaq_layers = []
    max_plaq_causal_leak = 0.0
    spot_1layer_indices = sorted(set([0, net.L // 4, net.L // 2, (3 * net.L) // 4, net.L - 2]))
    plaq_1layer_vs_2layer = []

    for i in range(net.L - 1):
        acc4: dict[str, list[float]] = {k: [] for k in (
            "content_fwd_mean", "content_bwd_mean", "content_tot_mean", "content_bos_mean",
            "content_bos_ratio", "content_relay_3body", "content_arrow",
            "random_fwd_mean", "random_bwd_mean", "random_tot_mean", "random_bos_mean", "random_relay_3body",
            "scram_fwd_mean", "scram_tot_mean", "scram_bos_mean",
        )}
        for p_idx in range(len(plaq_prompts)):
            net.begin(plaq_prompts[p_idx])
            h = test_h_per_prompt[p_idx][i]
            vc = D.content_tangent(h)
            vr = D.same_norm_random(vc, gen)
            pc = D.interaction_plaquettes(net, i, h, vc, eps_rel=0.2, two_layer=True)
            pr = D.interaction_plaquettes(net, i, h, vr, eps_rel=0.2, two_layer=True)
            if kind == "causal":
                max_plaq_causal_leak = max(max_plaq_causal_leak, pc["causal_leak_max"], pr["causal_leak_max"])
            acc4["content_fwd_mean"].append(pc["interior_fwd_mean"])
            acc4["content_bwd_mean"].append(pc["interior_bwd_mean"])
            acc4["content_tot_mean"].append(pc["interior_tot_mean"])
            acc4["content_bos_mean"].append(pc["bos_anchored_mean"])
            acc4["content_bos_ratio"].append(pc["bos_to_interior_ratio"])
            acc4["content_relay_3body"].append(pc["relay_3body_share"])
            acc4["content_arrow"].append(pc["plaquette_arrow_log2"])
            acc4["random_fwd_mean"].append(pr["interior_fwd_mean"])
            acc4["random_bwd_mean"].append(pr["interior_bwd_mean"])
            acc4["random_tot_mean"].append(pr["interior_tot_mean"])
            acc4["random_bos_mean"].append(pr["bos_anchored_mean"])
            acc4["random_relay_3body"].append(pr["relay_3body_share"])

            # Scrambled null
            net.begin(scram_ids[p_idx])
            hs = scram_h[p_idx][i]
            ps = D.interaction_plaquettes(net, i, hs, D.content_tangent(hs), eps_rel=0.2, two_layer=True)
            acc4["scram_fwd_mean"].append(ps["interior_fwd_mean"])
            acc4["scram_tot_mean"].append(ps["interior_tot_mean"])
            acc4["scram_bos_mean"].append(ps["bos_anchored_mean"])

            if i in spot_1layer_indices and p_idx == 0:
                net.begin(plaq_prompts[0])
                p1 = D.interaction_plaquettes(net, i, h, vc, eps_rel=0.2, two_layer=False)
                plaq_1layer_vs_2layer.append(dict(
                    layer=i,
                    one_layer_tot=p1["interior_tot_mean"],
                    two_layer_tot=pc["interior_tot_mean"],
                    one_layer_relay=p1["relay_3body_share"],
                    two_layer_relay=pc["relay_3body_share"],
                    two_to_one_ratio=pc["interior_tot_mean"] / max(p1["interior_tot_mean"], D.EPS),
                ))

        row4 = {k: sum(v) / len(v) for k, v in acc4.items()}
        row4["layer_pair"] = [i, i + 1]
        row4["content_to_random_tot_ratio"] = row4["content_tot_mean"] / max(row4["random_tot_mean"], D.EPS)
        row4["content_to_scram_tot_ratio"] = row4["content_tot_mean"] / max(row4["scram_tot_mean"], D.EPS)
        plaq_layers.append(row4)

    # ---------------- Optional GUI capture on SmolLM2 prompt 0 ----------------
    gui_capture = None
    if capture_gui:
        print("  Capturing deep GUI stream tensors on SmolLM2 prompt 0...", flush=True)
        g_ids = fit_ids[0]
        h = net.begin(g_ids)
        T = h.shape[1]
        W_g = [h[0]]
        plaq_dir_frames = []
        plaq_null_frames = []
        cone_rand_frames = []
        rolled_react_frames = []
        h_g_states = []
        for i in range(net.L):
            h_g_states.append(h)
            b_g, nxt = D.bracket(net, i, h, gen)
            rolled_react_frames.append(D.b64_quant(b_g["mlp_vs_swapped"][0]))
            Fr_g = D.light_cone(net, i, h, D.same_norm_random(D.content_tangent(h), gen))
            cone_rand_frames.append(D.b64_quant(Fr_g.sqrt()))
            a = net.FA(i, h)
            W_g.extend([(a - h)[0], (nxt - a)[0]])
            h = nxt
        for i in range(net.L - 1):
            hg = h_g_states[i]
            vc = D.content_tangent(hg)
            vr = D.same_norm_random(vc, gen)
            pc = D.interaction_plaquettes(net, i, hg, vc, eps_rel=0.2, two_layer=True)
            pr = D.interaction_plaquettes(net, i, hg, vr, eps_rel=0.2, two_layer=True)
            plaq_dir_frames.append(D.b64_quant(pc["C_dir"].float()))
            plaq_null_frames.append(D.b64_quant(pr["C_dir"].float()))
        Wg = torch.stack(W_g)
        L_g = D.ledger(Wg)
        surv_own = ((L_g["survival"] * L_g["energy"]).sum(1) / L_g["energy"].sum(1).clamp_min(D.EPS)).tolist()
        surv_sw = ((L_g["survival_swapped"] * L_g["energy"]).sum(1) / L_g["energy"].sum(1).clamp_min(D.EPS)).tolist()
        flat_w = Wg[1:, 1:].flatten(0, 1).double()
        sv_w = torch.linalg.svdvals(flat_w)
        var_top3 = float(sv_w[:3].pow(2).sum() / sv_w.pow(2).sum().clamp_min(D.EPS))
        gui_capture = dict(
            model=key,
            revision=rev,
            prompt=FIT_PROMPTS[0][1],
            T=T,
            L=net.L,
            tokens=[tok.decode([t]) for t in g_ids[0].tolist()],
            plaquette_dir_frames=plaq_dir_frames,
            plaquette_null_frames=plaq_null_frames,
            cone_random_flux_frames=cone_rand_frames,
            mlp_vs_swapped_frames=rolled_react_frames,
            ledger_survival_own=surv_own,
            ledger_survival_swapped=surv_sw,
            ribbons_top3_variance_explained=var_top3,
            static_weight_cloud_profile=[
                dict(
                    layer=s["layer"],
                    rho_frob_with_ln=s["frob_with_ln"]["rho_frob"],
                    rho_frob_no_ln=s["frob_no_ln"]["rho_frob"],
                    ln_gain_on_wo_rho=s["ln_gain_on_wo_rho"],
                    grassmann_k8_enrichment=s["grassmann"]["k8"]["enrichment"],
                    grassmann_k32_enrichment=s["grassmann"]["k32"]["enrichment"],
                )
                for s in static_layers
            ],
            rope_phase_profile=[
                dict(
                    layer=r["layer"],
                    content_lateral=r["content_lateral"],
                    random_lateral=r["random_lateral"],
                    alpha0_content_lateral=r.get("alpha0_content_lateral", 0.0),
                    content_v_share=r["content_v_share"],
                    content_qk_share=r["content_qk_share"],
                    pos_jvp_offdiag_sum=r.get("pos_jvp_offdiag_sum", 0.0),
                )
                for r in strike3_layers
            ],
        )

    # ---------------- Aggregate unambiguous summary metrics ----------------
    frob_ln_rhos = [s["frob_with_ln"]["rho_frob"] for s in static_layers]
    frob_noln_rhos = [s["frob_no_ln"]["rho_frob"] for s in static_layers]
    ln_wo_rhos = [s["ln_gain_on_wo_rho"] for s in static_layers]
    g8_enr = [s["grassmann"]["k8"]["enrichment"] for s in static_layers]
    g32_enr = [s["grassmann"]["k32"]["enrichment"] for s in static_layers]
    mlp_rand_m = [e["mlp_vs_random_multi"] for e in live_exchange_layers]
    lin_gain_ln = [e["lin_mlp_in_gain_with_ln"] for e in live_exchange_layers]
    lin_gain_noln = [e["lin_mlp_in_gain_no_ln"] for e in live_exchange_layers]
    lin_gain_g = [e["lin_ln_gain_only"] for e in live_exchange_layers]

    s1_summary = dict(
        aggregation_note="exact_median over layers of per-layer means over 4 disjoint test prompts",
        median_rho_frob_with_ln=D.exact_median(frob_ln_rhos),
        median_rho_frob_no_ln=D.exact_median(frob_noln_rhos),
        median_z_frob_with_ln=D.exact_median([s["frob_with_ln"]["z_score"] for s in static_layers]),
        median_z_frob_no_ln=D.exact_median([s["frob_no_ln"]["z_score"] for s in static_layers]),
        median_ln_gain_on_wo_rho=D.exact_median(ln_wo_rhos),
        median_grassmann_k8_enrichment=D.exact_median(g8_enr),
        median_grassmann_k32_enrichment=D.exact_median(g32_enr),
        median_frob_wdown_wo=D.exact_median([s["frob_wdown_wo"]["rho_frob"] for s in static_layers]),
        median_mlp_vs_random_multi=D.exact_median(mlp_rand_m),
        median_mlp_vs_radial_matched=D.exact_median([e["mlp_vs_radial_matched"] for e in live_exchange_layers]),
        median_mlp_vs_cross_prompt_donor=D.exact_median([e["mlp_vs_cross_prompt_donor"] for e in live_exchange_layers]),
        median_lin_mlp_in_gain_with_ln=D.exact_median(lin_gain_ln),
        median_lin_mlp_in_gain_no_ln=D.exact_median(lin_gain_noln),
        median_lin_ln_gain_only=D.exact_median(lin_gain_g),
        median_fit_da_erank=D.exact_median(fit_da_erank),
        median_fit_da_top8_energy=D.exact_median(fit_da_top8_energy),
        spearman_mlp_excess_vs_static_frob_ln=D.spearman(mlp_rand_m, frob_ln_rhos),
        spearman_mlp_excess_vs_static_frob_noln=D.spearman(mlp_rand_m, frob_noln_rhos),
        spearman_mlp_excess_vs_lin_gain_ln=D.spearman(mlp_rand_m, lin_gain_ln),
        spearman_mlp_excess_vs_lin_gain_g=D.spearman(mlp_rand_m, lin_gain_g),
    )

    s2a_summary = dict(
        k0_median=D.exact_median([x["k0_mlp_vs_random"] for x in surgical_layers]),
        by_k={
            f"k{k}": dict(
                median_da_energy_in_Uk=D.exact_median([x["by_k"][f"k{k}"]["da_energy_in_Uk"] for x in surgical_layers]),
                median_necessity_vs_rand=D.exact_median([x["by_k"][f"k{k}"]["necessity_vs_rand"] for x in surgical_layers]),
                median_necessity_vs_rperp=D.exact_median([x["by_k"][f"k{k}"]["necessity_vs_rperp"] for x in surgical_layers]),
                median_null_rand_subspace=D.exact_median([x["by_k"][f"k{k}"]["null_rand_subspace_removed"] for x in surgical_layers]),
                median_sufficiency_rand_in_Uk=D.exact_median([x["by_k"][f"k{k}"]["sufficiency_rand_in_Uk"] for x in surgical_layers]),
                median_null_rand_in_Rk=D.exact_median([x["by_k"][f"k{k}"]["null_rand_in_Rk"] for x in surgical_layers]),
            )
            for k in (1, 4, 8, 16, 32, 64)
        },
    )

    # Strike 3 unambiguous summaries (reporting BOTH ratio-of-medians AND median-of-ratios!)
    c_lat = [r["content_lateral"] for r in strike3_layers]
    r_lat = [r["random_lateral"] for r in strike3_layers]
    c_off = [r["content_offdiag_sum"] for r in strike3_layers]
    r_off = [r["random_offdiag_sum"] for r in strike3_layers]
    s3_summary = dict(
        max_leibniz_identity_err=max_leibniz_err,
        max_offdiag_closure_err=max_offdiag_closure_err,
        max_causal_leak_cone=max_causal_leak_cone,
        median_content_lateral=D.exact_median(c_lat),
        median_random_lateral=D.exact_median(r_lat),
        ratio_of_medians_lateral=D.exact_median(c_lat) / max(D.exact_median(r_lat), D.EPS),
        median_of_layer_ratios_lateral=D.exact_median([r["content_to_random_lateral_ratio"] for r in strike3_layers]),
        ratio_of_medians_offdiag_sum=D.exact_median(c_off) / max(D.exact_median(r_off), D.EPS),
        median_content_diag_res=D.exact_median([r["content_diag_res"] for r in strike3_layers]),
        median_random_diag_res=D.exact_median([r["random_diag_res"] for r in strike3_layers]),
        median_content_v_share=D.exact_median([r["content_v_share"] for r in strike3_layers]),
        median_content_qk_share=D.exact_median([r["content_qk_share"] for r in strike3_layers]),
        median_content_vqk_cos=D.exact_median([r["content_vqk_cos"] for r in strike3_layers]),
        median_random_v_share=D.exact_median([r["random_v_share"] for r in strike3_layers]),
        median_random_qk_share=D.exact_median([r["random_qk_share"] for r in strike3_layers]),
        median_random_vqk_cos=D.exact_median([r["random_vqk_cos"] for r in strike3_layers]),
        median_global_nopos_content_lateral=D.exact_median([r["global_nopos_content_lateral"] for r in strike3_layers]),
        median_global_nopos_random_lateral=D.exact_median([r["global_nopos_random_lateral"] for r in strike3_layers]),
    )
    if kind != "encoder":
        for tag in ("alpha0", "alpha025", "alpha4", "posperm"):
            s3_summary[f"median_{tag}_content_lateral"] = D.exact_median([r[f"{tag}_content_lateral"] for r in strike3_layers])
            s3_summary[f"median_{tag}_random_lateral"] = D.exact_median([r[f"{tag}_random_lateral"] for r in strike3_layers])
            s3_summary[f"median_{tag}_content_arrow"] = D.exact_median([r[f"{tag}_content_arrow"] for r in strike3_layers])
        s3_summary["median_pos_jvp_lateral"] = D.exact_median([r["pos_jvp_lateral"] for r in strike3_layers])
        s3_summary["median_pos_jvp_arrow"] = D.exact_median([r["pos_jvp_arrow"] for r in strike3_layers])
        s3_summary["median_pos_jvp_offdiag_sum"] = D.exact_median([r["pos_jvp_offdiag_sum"] for r in strike3_layers])

    s4_summary = dict(
        max_causal_leak_plaquette=max_plaq_causal_leak,
        median_content_tot=D.exact_median([p["content_tot_mean"] for p in plaq_layers]),
        median_random_tot=D.exact_median([p["random_tot_mean"] for p in plaq_layers]),
        median_scram_tot=D.exact_median([p["scram_tot_mean"] for p in plaq_layers]),
        median_content_to_random_ratio=D.exact_median([p["content_to_random_tot_ratio"] for p in plaq_layers]),
        median_content_to_scram_ratio=D.exact_median([p["content_to_scram_tot_ratio"] for p in plaq_layers]),
        median_content_fwd=D.exact_median([p["content_fwd_mean"] for p in plaq_layers]),
        median_content_bwd=D.exact_median([p["content_bwd_mean"] for p in plaq_layers]),
        median_bos_anchored=D.exact_median([p["content_bos_mean"] for p in plaq_layers]),
        median_bos_to_interior_ratio=D.exact_median([p["content_bos_ratio"] for p in plaq_layers]),
        median_relay_3body_share=D.exact_median([p["content_relay_3body"] for p in plaq_layers]),
        median_random_relay_3body_share=D.exact_median([p["random_relay_3body"] for p in plaq_layers]),
        peak_curvature_layer_pair=max(plaq_layers, key=lambda p: p["content_tot_mean"])["layer_pair"],
        peak_curvature_value=max(p["content_tot_mean"] for p in plaq_layers),
        one_vs_two_layer=plaq_1layer_vs_2layer,
    )

    postnorm_summary = None
    if postnorm_4way_records:
        def _avg_list(key_l):
            n = len(postnorm_4way_records[0][key_l])
            return [sum(r[key_l][j] for r in postnorm_4way_records) / len(postnorm_4way_records) for j in range(n)]
        ln1_s = _avg_list("ln1_shrink_surv")
        ta_s = _avg_list("true_attn_surv")
        ta_sw = _avg_list("true_attn_surv_sw")
        ln2_s = _avg_list("ln2_shrink_surv")
        tm_s = _avg_list("true_mlp_surv")
        tm_sw = _avg_list("true_mlp_surv_sw")
        raw_a = _avg_list("raw_preln_attn_proj_final")
        raw_a_sw = _avg_list("raw_preln_attn_proj_final_sw")
        postnorm_summary = dict(
            max_telescoping_err=max(r["telescoping_err"] for r in postnorm_4way_records),
            emb_surv_mean=sum(r["emb_surv"] for r in postnorm_4way_records) / len(postnorm_4way_records),
            median_ln1_shrink_surv=D.exact_median(ln1_s),
            median_true_attn_postln_surv=D.exact_median(ta_s),
            median_true_attn_postln_surv_sw=D.exact_median(ta_sw),
            median_ln2_shrink_surv=D.exact_median(ln2_s),
            median_true_mlp_postln_surv=D.exact_median(tm_s),
            median_true_mlp_postln_surv_sw=D.exact_median(tm_sw),
            median_raw_preln_attn_proj_final=D.exact_median(raw_a),
            median_raw_preln_attn_proj_final_sw=D.exact_median(raw_a_sw),
            per_layer=dict(
                ln1_shrink_surv=ln1_s, true_attn_surv=ta_s, true_attn_surv_sw=ta_sw,
                ln2_shrink_surv=ln2_s, true_mlp_surv=tm_s, true_mlp_surv_sw=tm_sw,
                raw_preln_attn_proj_final=raw_a, raw_preln_attn_proj_final_sw=raw_a_sw,
            ),
        )

    digest_after = full_param_digest(model)
    rec = dict(
        model=key,
        repo=PINNED_MODELS[key][0],
        revision=rev,
        kind=kind,
        L=net.L,
        H=net.H,
        kv=net.kv,
        d=net.d,
        replay_error=replay_err,
        split_attn_error=max_split_err,
        live_fd_jvp_rel_err=fd_jvp_rel_err,
        max_bracket_identity_error=max_bracket_id_err,
        weights_unchanged=(digest_before == digest_after),
        full_param_sha256=digest_before,
        wall_s=time.time() - t0,
        peak_rss_gib=rss_gib(),
        strike1_summary=s1_summary,
        strike1_static_layers=static_layers,
        strike1_live_exchange_layers=live_exchange_layers,
        strike1_unembedding=unemb_summary,
        strike1_postnorm_decouple=postnorm_summary,
        strike2a_surgical_summary=s2a_summary,
        strike2a_surgical_layers=surgical_layers,
        strike3_rope_summary=s3_summary,
        strike3_rope_layers=strike3_layers,
        strike4_plaquette_summary=s4_summary,
        strike4_plaquette_layers=plaq_layers,
    )
    print(f"  DONE {key} in {rec['wall_s']:.1f}s | rss={rec['peak_rss_gib']:.2f}GiB | weights_ok={rec['weights_unchanged']}", flush=True)
    print(f"    S1: rho_ln={s1_summary['median_rho_frob_with_ln']:.3f} rho_noln={s1_summary['median_rho_frob_no_ln']:.3f} ln_on_wo={s1_summary['median_ln_gain_on_wo_rho']:.3f} mlp_vs_rand={s1_summary['median_mlp_vs_random_multi']:.3f} rad_match={s1_summary['median_mlp_vs_radial_matched']:.3f} lin_gain_ln={s1_summary['median_lin_mlp_in_gain_with_ln']:.3f}", flush=True)
    print(f"    S2A: k0={s2a_summary['k0_median']:.3f} -> k1={s2a_summary['by_k']['k1']['median_necessity_vs_rand']:.3f} k8={s2a_summary['by_k']['k8']['median_necessity_vs_rand']:.3f} k32={s2a_summary['by_k']['k32']['median_necessity_vs_rand']:.3f} | suff_k8={s2a_summary['by_k']['k8']['median_sufficiency_rand_in_Uk']:.3f}", flush=True)
    print(f"    S3: lat C/R={s3_summary['ratio_of_medians_lateral']:.3f} (med_ratio={s3_summary['median_of_layer_ratios_lateral']:.3f}) V={s3_summary['median_content_v_share']:.3f} QK={s3_summary['median_content_qk_share']:.3f} cos={s3_summary['median_content_vqk_cos']:.3f} diag_res={s3_summary['median_content_diag_res']:.3f}", flush=True)
    print(f"    S4: plaq C={s4_summary['median_content_tot']:.4f} R={s4_summary['median_random_tot']:.4f} C/R={s4_summary['median_content_to_random_ratio']:.3f} BOS/int={s4_summary['median_bos_to_interior_ratio']:.2f} relay3={s4_summary['median_relay_3body_share']:.3f} leak={s4_summary['max_causal_leak_plaquette']:.1e}", flush=True)
    del model, net
    gc.collect()
    return rec, gui_capture


# ======================================================================================
# STAGE 2: Strike 2B — Upgraded Selective Parallel-Block Ablation (B1)
# ======================================================================================
def sample_depth_matched_sets(
    pool: list[int],
    k: int,
    target_mean: float,
    n_sets: int,
    gen: torch.Generator,
    tol: float = 0.5,
    exclude_set: set[int] | None = None,
) -> list[list[int]]:
    """Deterministic rejection/swap sampler finding n_sets distinct k-subsets of pool
    whose mean layer index lies within `tol` of `target_mean`.
    """
    seen: set[tuple[int, ...]] = set()
    if exclude_set is not None:
        seen.add(tuple(sorted(exclude_set)))
    out: list[list[int]] = []
    # First try pure rejection sampling
    for _ in range(40000):
        idx = torch.randperm(len(pool), generator=gen)[:k].tolist()
        cand = sorted(pool[j] for j in idx)
        t = tuple(cand)
        if t in seen:
            continue
        if abs(sum(cand) / k - target_mean) <= tol:
            seen.add(t)
            out.append(cand)
            if len(out) >= n_sets:
                return out
    # Greedy hill-climb fallback if target_mean is extreme (e.g., very late layers)
    attempts = 0
    while len(out) < n_sets and attempts < 5000:
        attempts += 1
        idx = torch.randperm(len(pool), generator=gen)[:k].tolist()
        cand = sorted(pool[j] for j in idx)
        for _ in range(100):
            cur_m = sum(cand) / k
            if abs(cur_m - target_mean) <= tol:
                break
            in_set = set(cand)
            outs = [x for x in pool if x not in in_set]
            if cur_m < target_mean:
                # Replace a smaller element with a larger one
                lo_i = int(torch.randint(0, max(1, k // 2), (1,), generator=gen).item())
                hi_cands = [x for x in outs if x > cand[lo_i]]
                if not hi_cands:
                    break
                cand[lo_i] = hi_cands[int(torch.randint(0, len(hi_cands), (1,), generator=gen).item())]
            else:
                hi_i = int(torch.randint(k // 2, k, (1,), generator=gen).item())
                lo_cands = [x for x in outs if x < cand[hi_i]]
                if not lo_cands:
                    break
                cand[hi_i] = lo_cands[int(torch.randint(0, len(lo_cands), (1,), generator=gen).item())]
            cand.sort()
        t = tuple(cand)
        if t not in seen and abs(sum(cand) / k - target_mean) <= max(tol, 1.0):
            seen.add(t)
            out.append(cand)
    return out


def run_strike2_b1_model(key: str) -> dict[str, Any]:
    t0 = time.time()
    print(f"\n[STAGE 2 / B1] Loading {key} for 24-prompt BOS-protected & depth-matched ablation...", flush=True)
    model, tok, rev, kind = load_model(key)
    net = D.DeepNet(model, kind)
    digest_before = full_param_digest(model)
    gen = torch.Generator().manual_seed(202602 + sum(ord(c) for c in key))

    # 1. Fit rankings strictly on FIT_PROMPTS (4 prompts, completely disjoint from TEST_PROMPTS_24)
    fit_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in FIT_PROMPTS]
    fit_par_err = torch.zeros(net.L, dtype=torch.float64)
    for ids in fit_ids:
        h = net.begin(ids)
        for i in range(net.L):
            b, nxt = D.bracket(net, i, h, gen)
            fit_par_err[i] += D.exact_median(b["parallel_error"][0, 1:]) / len(fit_ids)
            h = nxt

    # Also compute single-layer parallel KL on FIT_PROMPTS (BOS protected) for low_err_x_kl ranking
    pad_id = tok.pad_token_id if tok.pad_token_id is not None else tok.eos_token_id

    def pack_batch(prompts: list[tuple[str, str]]) -> tuple[torch.Tensor, list[int]]:
        tok_lists = [tok(txt, return_tensors="pt").input_ids[0].tolist() for _, txt in prompts]
        lens = [len(x) for x in tok_lists]
        tmax = max(lens)
        mat = torch.full((len(tok_lists), tmax), int(pad_id), dtype=torch.long)
        for idx, seq in enumerate(tok_lists):
            mat[idx, :len(seq)] = torch.tensor(seq, dtype=torch.long)
        return mat, lens

    def eval_batch_parallel(batch_ids: torch.Tensor, lens: list[int], base_logp: list[torch.Tensor] | None,
                            par_layers: set[int], bos_protected: bool) -> tuple[list[torch.Tensor], list[float], list[float]]:
        B, T = batch_ids.shape
        h = model.model.embed_tokens(batch_ids)
        pe = model.model.rotary_emb(h, torch.arange(T)[None].expand(B, -1))
        cmask = torch.zeros(1, 1, T, T, dtype=h.dtype)
        cmask = cmask.masked_fill(torch.triu(torch.ones(T, T, dtype=torch.bool), 1), torch.finfo(h.dtype).min)
        for i in range(net.L):
            a = net.FA(i, h, pe=pe, mask=cmask)
            if i in par_layers:
                y = a + net.FM(i, h) - h
                if bos_protected:
                    # Exact sequential BOS state at position 0
                    y = y.clone()
                    y[:, :1] = net.FM(i, a)[:, :1]
                h = y
            else:
                h = net.FM(i, a)
        logits = model.lm_head(net.finish(h))
        logp_list = []
        kls, agrees = [], []
        for b_idx, tlen in enumerate(lens):
            # Evaluate on interior positions 1..tlen-2 (same token slice as LPI-300 joint probe!)
            lp = logits[b_idx, 1:tlen - 1].log_softmax(-1)
            logp_list.append(lp)
            if base_logp is not None:
                bp = base_logp[b_idx]
                kl = float((bp.exp() * (bp - lp)).sum(-1).mean())
                ag = float((bp.argmax(-1) == lp.argmax(-1)).float().mean())
                kls.append(kl)
                agrees.append(ag)
        return logp_list, kls, agrees

    # Verify right-padding equivalence against unbatched single-prompt forward on prompt 0!
    test_batch, test_lens = pack_batch(TEST_PROMPTS_24)
    base_test_lp, _, _ = eval_batch_parallel(test_batch, test_lens, None, set(), False)
    single0 = tok(TEST_PROMPTS_24[0][1], return_tensors="pt").input_ids
    h_s = net.begin(single0)
    for i in range(net.L):
        h_s = net.block(i, h_s)
    lp_s = model.lm_head(net.finish(h_s))[0, 1:single0.shape[1] - 1].log_softmax(-1)
    pad_equiv_err = float((lp_s - base_test_lp[0]).abs().max())
    print(f"  right-padding equivalence max abs diff: {pad_equiv_err:.2e}", flush=True)

    # Fit single-layer KL (strictly on FIT_PROMPTS, BOS protected)
    fit_batch, fit_lens = pack_batch(FIT_PROMPTS)
    base_fit_lp, _, _ = eval_batch_parallel(fit_batch, fit_lens, None, set(), True)
    fit_single_kl = []
    for i in range(net.L):
        _, kls_i, _ = eval_batch_parallel(fit_batch, fit_lens, base_fit_lp, {i}, bos_protected=True)
        fit_single_kl.append(sum(kls_i) / len(kls_i))

    def score_arm(layers: list[int], bos_prot: bool) -> dict[str, Any]:
        _, kls, ags = eval_batch_parallel(test_batch, test_lens, base_test_lp, set(layers), bos_prot)
        return dict(
            layers=sorted(layers),
            mean_depth=sum(layers) / max(len(layers), 1),
            mean_kl=sum(kls) / len(kls),
            median_kl=D.exact_median(kls),
            mean_top1=sum(ags) / len(ags),
            median_top1=D.exact_median(ags),
            per_prompt_kl=kls,
            per_prompt_top1=ags,
        )

    pool_all = list(range(1, net.L))          # LPI-300 pool (excludes layer 0 only)
    pool_safe = list(range(2, net.L - 1))     # Endpoint-protected pool (excludes 0, 1, L-1)
    rank_all = sorted(pool_all, key=lambda i: float(fit_par_err[i]))
    rank_safe = sorted(pool_safe, key=lambda i: float(fit_par_err[i]))
    rank_safe_xkl = sorted(pool_safe, key=lambda i: float(fit_par_err[i]) * max(fit_single_kl[i], 1e-6))

    arms_out: dict[str, Any] = {}
    for k in (net.L // 4, net.L // 2):
        low_all = sorted(rank_all[:k])
        high_all = sorted(rank_all[-k:])
        low_safe = sorted(rank_safe[:k])
        low_xkl_safe = sorted(rank_safe_xkl[:k])
        late_safe = sorted(pool_safe[-k:])
        # 20 unconstrained random sets (pool_all) + 20 depth-matched random sets (pool_safe matching low_safe depth)
        # + 20 depth-matched random sets (pool_all matching low_all depth)
        rand_all = [sorted([pool_all[j] for j in torch.randperm(len(pool_all), generator=gen)[:k].tolist()]) for _ in range(20)]
        dm_safe = sample_depth_matched_sets(pool_safe, k, sum(low_safe) / k, 20, gen, tol=0.5, exclude_set=set(low_safe))
        dm_all = sample_depth_matched_sets(pool_all, k, sum(low_all) / k, 20, gen, tol=0.5, exclude_set=set(low_all))

        k_rec: dict[str, Any] = {}
        for bos_label, bos_prot in (("bos_unprotected", False), ("bos_protected", True)):
            s_low_all = score_arm(low_all, bos_prot)
            s_high_all = score_arm(high_all, bos_prot)
            s_low_safe = score_arm(low_safe, bos_prot)
            s_low_xkl = score_arm(low_xkl_safe, bos_prot)
            s_late_safe = score_arm(late_safe, bos_prot)
            s_rand_all = [score_arm(r, bos_prot) for r in rand_all]
            s_dm_safe = [score_arm(r, bos_prot) for r in dm_safe]
            s_dm_all = [score_arm(r, bos_prot) for r in dm_all]

            def _rand_summary(rs: list[dict[str, Any]], ref_arm: dict[str, Any]) -> dict[str, Any]:
                kls = [x["mean_kl"] for x in rs]
                t1s = [x["mean_top1"] for x in rs]
                depths = [x["mean_depth"] for x in rs]
                n_beat_kl = sum(1 for v in kls if v < ref_arm["mean_kl"])
                n_beat_t1 = sum(1 for v in t1s if v > ref_arm["mean_top1"])
                return dict(
                    n_sets=len(rs),
                    mean_depth_range=[min(depths), max(depths)],
                    mean_kl=sum(kls) / len(kls),
                    median_kl=D.exact_median(kls),
                    min_kl=min(kls),
                    max_kl=max(kls),
                    mean_top1=sum(t1s) / len(t1s),
                    ref_beats_kl_count=len(rs) - n_beat_kl,
                    ref_beats_top1_count=len(rs) - n_beat_t1,
                    rank_p_kl=(n_beat_kl + 1) / (len(rs) + 1),
                    sets=[dict(layers=x["layers"], mean_depth=x["mean_depth"], mean_kl=x["mean_kl"], mean_top1=x["mean_top1"]) for x in rs],
                )

            k_rec[bos_label] = dict(
                low_all=s_low_all,
                high_all=s_high_all,
                low_safe=s_low_safe,
                low_xkl_safe=s_low_xkl,
                late_safe=s_late_safe,
                random_all_vs_low_all=_rand_summary(s_rand_all, s_low_all),
                depth_matched_all_vs_low_all=_rand_summary(s_dm_all, s_low_all),
                depth_matched_safe_vs_low_safe=_rand_summary(s_dm_safe, s_low_safe),
                depth_matched_safe_vs_low_xkl=_rand_summary(s_dm_safe, s_low_xkl),
            )
            print(
                f"  {key} k={k} {bos_label:15s} | low_all={s_low_all['mean_kl']:.4f} low_safe={s_low_safe['mean_kl']:.4f} "
                f"low_xkl={s_low_xkl['mean_kl']:.4f} late_safe={s_late_safe['mean_kl']:.4f} "
                f"dm_safe_med={k_rec[bos_label]['depth_matched_safe_vs_low_safe']['median_kl']:.4f} "
                f"(low_safe beats {k_rec[bos_label]['depth_matched_safe_vs_low_safe']['ref_beats_kl_count']}/{len(s_dm_safe)}, "
                f"xkl beats {k_rec[bos_label]['depth_matched_safe_vs_low_xkl']['ref_beats_kl_count']}/{len(s_dm_safe)})",
                flush=True,
            )
        arms_out[str(k)] = k_rec

    # Factorial endpoint isolation: toggle Layer 1, Layer L-1, and BOS protection explicitly!
    mid_base = sorted(rank_safe[:4])  # 4 clean safe interior layers
    factorial = {}
    configs = {
        "only_L1": [1],
        "only_Llast": [net.L - 1],
        "L1_and_Llast": [1, net.L - 1],
        "safe4_only": mid_base,
        "safe4_plus_L1": sorted(mid_base + [1]),
        "safe4_plus_Llast": sorted(mid_base + [net.L - 1]),
        "safe4_plus_L1_Llast": sorted(mid_base + [1, net.L - 1]),
    }
    for cname, clayers in configs.items():
        factorial[cname] = dict(
            bos_unprotected=score_arm(clayers, False),
            bos_protected=score_arm(clayers, True),
        )
        print(
            f"  factorial {cname:20s} | unprot KL={factorial[cname]['bos_unprotected']['mean_kl']:.4f} "
            f"top1={factorial[cname]['bos_unprotected']['mean_top1']:.3f} | "
            f"prot KL={factorial[cname]['bos_protected']['mean_kl']:.4f} "
            f"top1={factorial[cname]['bos_protected']['mean_top1']:.3f}",
            flush=True,
        )

    digest_after = full_param_digest(model)
    out = dict(
        model=key,
        revision=rev,
        n_fit=len(FIT_PROMPTS),
        n_test=len(TEST_PROMPTS_24),
        right_padding_equiv_max_err=pad_equiv_err,
        fit_parallel_error=fit_par_err.tolist(),
        fit_single_layer_kl_bos_prot=fit_single_kl,
        arms=arms_out,
        factorial_endpoints=factorial,
        weights_unchanged=(digest_before == digest_after),
        full_param_sha256=digest_before,
        wall_s=time.time() - t0,
        peak_rss_gib=rss_gib(),
    )
    del model, net
    gc.collect()
    return out


# ======================================================================================
# STAGE 3: Strike 5 — Qwen3-0.6B-diffusion Multi-Step Denoising + Live Directional Cut
# ======================================================================================
def apply_scatter_mask(ids: torch.Tensor, mask_id: int, p_mask: float, gen: torch.Generator) -> tuple[torch.Tensor, list[int]]:
    """Deterministically mask round(p_mask * (T - 2)) interior tokens [1..T-2]."""
    x = ids.clone()
    T = ids.shape[1]
    n_int = max(T - 2, 0)
    n_m = int(round(p_mask * n_int))
    if n_m <= 0:
        return x, []
    perm = torch.randperm(n_int, generator=gen)[:n_m].tolist()
    pos = sorted(1 + j for j in perm)
    x[0, pos] = mask_id
    return x, pos


def run_strike5_diffusion() -> dict[str, Any]:
    key = "qwen3-0.6b-bd3lm"
    t0 = time.time()
    print(f"\n[STAGE 3 / STRIKE 5] Loading {key} for denoising trajectory & live directional cut ablation...", flush=True)
    model, tok, rev, kind = load_model(key)
    net = D.DeepNet(model, kind)
    digest_before = full_param_digest(model)
    mask_id = int(tok.mask_token_id)
    gen = torch.Generator().manual_seed(50500)

    fit_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in FIT_PROMPTS]
    test_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in DIFFUSION_MASK_PROMPTS_12]

    # ---------------- 5A-1: Multi-Mask Ratio Sweep p_mask in {0.0, 0.25, 0.50, 0.75} ----------------
    p_levels = [0.0, 0.25, 0.50, 0.75]
    sweep_results: dict[str, Any] = {}
    bw_rank_by_p: dict[str, list[float]] = {}

    for pm in p_levels:
        pk = f"p{int(round(pm * 100)):02d}"
        print(f"  5A-1 Mask sweep {pk} (p_mask={pm})...", flush=True)
        layer_acc = [
            {m: [] for m in (
                "arrow_content", "arrow_random", "lateral_content", "lateral_random",
                "fwd_content", "bwd_content", "bracket", "parallel_error", "mlp_vs_random",
                "masked_target_bwd_share", "unmasked_target_bwd_share",
            )}
            for _ in range(net.L)
        ]
        ledger_attn_surv = [[] for _ in range(net.L)]
        ledger_mlp_surv = [[] for _ in range(net.L)]
        top8_shares = []

        for ids in fit_ids:
            m_ids, m_pos = apply_scatter_mask(ids, mask_id, pm, gen)
            m_set = set(m_pos)
            h = net.begin(m_ids)
            T = h.shape[1]
            W_list = [h[0]]
            for i in range(net.L):
                b, nxt = D.bracket(net, i, h, gen)
                vc = D.content_tangent(h)
                vr = D.same_norm_random(vc, gen)
                Fc = D.light_cone(net, i, h, vc)
                Fr = D.light_cone(net, i, h, vr)
                sc = D.cone_summary(Fc)
                sr = D.cone_summary(Fr)
                la = layer_acc[i]
                la["arrow_content"].append(sc["arrow_log2"])
                la["arrow_random"].append(sr["arrow_log2"])
                la["lateral_content"].append(sc["lateral_share"])
                la["lateral_random"].append(sr["lateral_share"])
                la["fwd_content"].append(sc["forward"])
                la["bwd_content"].append(sc["backward"])
                la["bracket"].append(D.exact_median(b["bracket"][0, 1:]))
                la["parallel_error"].append(D.exact_median(b["parallel_error"][0, 1:]))
                la["mlp_vs_random"].append(D.exact_median(b["mlp_vs_random"][0, 1:]))

                # Compare backward-incoming energy fraction for masked vs unmasked interior targets
                m_bwd_shares, u_bwd_shares = [], []
                for t_pos in range(1, T - 1):
                    in_fwd = float(Fc[t_pos, 1:t_pos].sum())
                    in_bwd = float(Fc[t_pos, t_pos + 1:T - 1].sum())
                    b_sh = in_bwd / max(in_fwd + in_bwd, D.EPS)
                    if t_pos in m_set:
                        m_bwd_shares.append(b_sh)
                    else:
                        u_bwd_shares.append(b_sh)
                if m_bwd_shares:
                    la["masked_target_bwd_share"].append(sum(m_bwd_shares) / len(m_bwd_shares))
                if u_bwd_shares:
                    la["unmasked_target_bwd_share"].append(sum(u_bwd_shares) / len(u_bwd_shares))

                a = net.FA(i, h)
                W_list.extend([(a - h)[0], (nxt - a)[0]])
                h = nxt

            W = torch.stack(W_list)
            edim = W.cumsum(0)[:, 1:].pow(2).mean((0, 1))
            top8_shares.append(float(edim.topk(8).values.sum() / edim.sum().clamp_min(D.EPS)))
            L_res = D.ledger(W[:, 1:])
            surv = (L_res["survival"] * L_res["energy"]).sum(1) / L_res["energy"].sum(1).clamp_min(D.EPS)
            for i in range(net.L):
                ledger_attn_surv[i].append(float(surv[2 * i + 1]))
                ledger_mlp_surv[i].append(float(surv[2 * i + 2]))

        layers_out = []
        for i in range(net.L):
            row = {m: (sum(v) / len(v) if v else None) for m, v in layer_acc[i].items()}
            row["layer"] = i
            row["attn_survival"] = sum(ledger_attn_surv[i]) / len(ledger_attn_surv[i])
            row["mlp_survival"] = sum(ledger_mlp_surv[i]) / len(ledger_mlp_surv[i])
            layers_out.append(row)

        bw_rank_by_p[pk] = [r["bwd_content"] for r in layers_out]
        arrows = [r["arrow_content"] for r in layers_out]
        m_sh = [r["masked_target_bwd_share"] for r in layers_out if r["masked_target_bwd_share"] is not None]
        u_sh = [r["unmasked_target_bwd_share"] for r in layers_out if r["unmasked_target_bwd_share"] is not None]
        sweep_results[pk] = dict(
            p_mask=pm,
            median_arrow_content=D.exact_median(arrows),
            min_arrow_layer=int(min(range(net.L), key=lambda j: arrows[j])),
            min_arrow_val=min(arrows),
            max_arrow_layer=int(max(range(net.L), key=lambda j: arrows[j])),
            max_arrow_val=max(arrows),
            layer1_arrow=arrows[1],
            layer16_arrow=arrows[16],
            median_arrow_random=D.exact_median([r["arrow_random"] for r in layers_out]),
            median_lateral_content=D.exact_median([r["lateral_content"] for r in layers_out]),
            median_parallel_error=D.exact_median([r["parallel_error"] for r in layers_out]),
            median_mlp_vs_random=D.exact_median([r["mlp_vs_random"] for r in layers_out]),
            median_attn_survival=D.exact_median([r["attn_survival"] for r in layers_out]),
            median_mlp_survival=D.exact_median([r["mlp_survival"] for r in layers_out]),
            top8_energy_mean=sum(top8_shares) / len(top8_shares),
            median_masked_target_bwd_share=D.exact_median(m_sh) if m_sh else None,
            median_unmasked_target_bwd_share=D.exact_median(u_sh) if u_sh else None,
            layers=layers_out,
        )
        print(
            f"    {pk}: arrow_med={sweep_results[pk]['median_arrow_content']:.3f} (L1={arrows[1]:.2f}, L16={arrows[16]:.2f}) "
            f"lat={sweep_results[pk]['median_lateral_content']:.4f} par_err={sweep_results[pk]['median_parallel_error']:.3f} "
            f"masked_bwd_share={sweep_results[pk]['median_masked_target_bwd_share']}",
            flush=True,
        )

    # ---------------- 5A-2: Iterative 4-Step Confidence-Based Suffix-Block Denoising Trajectory ----------------
    print("  5A-2 Iterative 4-step confidence-based block denoising trajectory...", flush=True)
    # Clean prefix + 8-token masked suffix -> unmask 2 highest-confidence tokens per step (steps 0..4)
    iter_prompts = test_ids[:2]
    iter_steps: dict[str, Any] = {}
    cur_seqs = []
    suffix_masks = []
    for ids in iter_prompts:
        T = ids.shape[1]
        suf_len = min(8, T - 4)
        x = ids.clone()
        mpos = list(range(T - suf_len, T))
        x[0, mpos] = mask_id
        cur_seqs.append(x)
        suffix_masks.append(set(mpos))

    for step in range(5):
        step_arrows, step_l16, step_l1, step_lat, step_par = [], [], [], [], []
        step_masked_frac = sum(len(s) for s in suffix_masks) / (len(iter_prompts) * 8.0)
        for p_idx, x in enumerate(cur_seqs):
            h = net.begin(x)
            arrows_p, lats_p, pars_p = [], [], []
            for i in range(net.L):
                b, nxt = D.bracket(net, i, h, gen)
                Fc = D.light_cone(net, i, h, D.content_tangent(h))
                sc = D.cone_summary(Fc)
                arrows_p.append(sc["arrow_log2"])
                lats_p.append(sc["lateral_share"])
                pars_p.append(D.exact_median(b["parallel_error"][0, 1:]))
                h = nxt
            step_arrows.append(D.exact_median(arrows_p))
            step_l1.append(arrows_p[1])
            step_l16.append(arrows_p[16])
            step_lat.append(D.exact_median(lats_p))
            step_par.append(D.exact_median(pars_p))
            # Confidence-based unmasking of 2 tokens for next step
            if suffix_masks[p_idx]:
                logits = model.lm_head(net.finish(h))[0]
                probs = logits.softmax(-1)
                cands = []
                for mp in sorted(suffix_masks[p_idx]):
                    conf, tok_pred = probs[mp].max(dim=-1)
                    cands.append((float(conf), mp, int(tok_pred)))
                cands.sort(reverse=True)
                for _, mp, tok_pred in cands[:2]:
                    cur_seqs[p_idx][0, mp] = tok_pred
                    suffix_masks[p_idx].remove(mp)
        iter_steps[f"step_{step}"] = dict(
            step=step,
            suffix_masked_fraction=step_masked_frac,
            median_arrow=sum(step_arrows) / len(step_arrows),
            layer1_arrow=sum(step_l1) / len(step_l1),
            layer16_arrow=sum(step_l16) / len(step_l16),
            median_lateral=sum(step_lat) / len(step_lat),
            median_parallel_error=sum(step_par) / len(step_par),
        )
        print(
            f"    denoise step {step} (masked={step_masked_frac:.2f}): arrow={iter_steps[f'step_{step}']['median_arrow']:.3f} "
            f"L1={iter_steps[f'step_{step}']['layer1_arrow']:.2f} L16={iter_steps[f'step_{step}']['layer16_arrow']:.2f}",
            flush=True,
        )

    # ---------------- 5B: Live Per-Layer Directional Attention `cut` Ablation (Proposal B4!) ----------------
    print("  5B Live per-layer directional attention `cut` ablation across 4 noise levels x 12 test prompts...", flush=True)
    pool = list(range(1, net.L))  # exclude layer 0
    rank_p00 = sorted(pool, key=lambda i: bw_rank_by_p["p00"][i])
    rank_p50 = sorted(pool, key=lambda i: bw_rank_by_p["p50"][i])
    rank_corr_p00_p50 = D.spearman(bw_rank_by_p["p00"], bw_rank_by_p["p50"])
    print(f"    Spearman rank corr of layer backward flux (p=0.0 vs p=0.50): {rank_corr_p00_p50:.3f}", flush=True)

    def forward_cut(ids: torch.Tensor, cut_layers: set[int], side: str = "backward") -> torch.Tensor:
        h = net.begin(ids)
        full = net.mask
        T = h.shape[1]
        ones = torch.ones(T, T, dtype=torch.bool)
        block = torch.triu(ones, 1) if side == "backward" else torch.tril(ones, -1)
        cut_mask = full.masked_fill(block, torch.finfo(h.dtype).min)
        for i in range(net.L):
            m_use = cut_mask if i in cut_layers else full
            h = net.FM(i, net.FA(i, h, mask=m_use))
        return model.lm_head(net.finish(h))[0].log_softmax(-1)

    cut_results: dict[str, Any] = {}
    for pm in p_levels:
        pk = f"p{int(round(pm * 100)):02d}"
        # Prepare masked test prompts deterministically for this noise level
        eval_items = []
        for ids in test_ids:
            m_ids, m_pos = apply_scatter_mask(ids, mask_id, pm, gen)
            base_lp = forward_cut(m_ids, set(), "backward")
            # Ground-truth exact recovery accuracy of baseline on masked tokens
            eval_items.append((ids[0], m_ids, m_pos, base_lp))

        def score_cut(cut_list: list[int], side: str = "backward") -> dict[str, Any]:
            cset = set(cut_list)
            all_kls, all_ags = [], []
            m_kls, m_ags, m_gt_base, m_gt_cut = [], [], [], []
            for gt_ids, m_ids, m_pos, base_lp in eval_items:
                q_lp = forward_cut(m_ids, cset, side=side)
                # All interior tokens 1..T-2
                b_int, q_int = base_lp[1:-1], q_lp[1:-1]
                all_kls.append(float((b_int.exp() * (b_int - q_int)).sum(-1).mean()))
                all_ags.append(float((b_int.argmax(-1) == q_int.argmax(-1)).float().mean()))
                if m_pos:
                    bm, qm = base_lp[m_pos], q_lp[m_pos]
                    gtm = gt_ids[m_pos]
                    m_kls.append(float((bm.exp() * (bm - qm)).sum(-1).mean()))
                    m_ags.append(float((bm.argmax(-1) == qm.argmax(-1)).float().mean()))
                    m_gt_base.append(float((bm.argmax(-1) == gtm).float().mean()))
                    m_gt_cut.append(float((qm.argmax(-1) == gtm).float().mean()))
            return dict(
                layers=sorted(cut_list),
                mean_depth=sum(cut_list) / max(len(cut_list), 1),
                all_kl=sum(all_kls) / len(all_kls),
                all_top1=sum(all_ags) / len(all_ags),
                masked_kl=(sum(m_kls) / len(m_kls)) if m_kls else None,
                masked_top1_agree=(sum(m_ags) / len(m_ags)) if m_ags else None,
                masked_gt_acc_base=(sum(m_gt_base) / len(m_gt_base)) if m_gt_base else None,
                masked_gt_acc_cut=(sum(m_gt_cut) / len(m_gt_cut)) if m_gt_cut else None,
            )

        p_cut: dict[str, Any] = {}
        # Use p00 ranking (and also test p50 ranking at p50/p75)
        for k in (7, 14, 21, 27):
            low_b = sorted(rank_p00[:k])
            high_b = sorted(rank_p00[-k:])
            s_low = score_cut(low_b, "backward")
            s_high = score_cut(high_b, "backward")
            s_fwd_same = score_cut(low_b, "forward")
            s_low_p50rank = score_cut(sorted(rank_p50[:k]), "backward") if k < 27 else s_low
            rand_sets = [sorted([pool[j] for j in torch.randperm(len(pool), generator=gen)[:k].tolist()]) for _ in range(10)] if k < 27 else []
            dm_sets = sample_depth_matched_sets(pool, k, sum(low_b) / k, 10, gen, tol=0.6, exclude_set=set(low_b)) if k < 27 else []
            s_rand = [score_cut(r, "backward") for r in rand_sets]
            s_dm = [score_cut(r, "backward") for r in dm_sets]
            p_cut[str(k)] = dict(
                low_backward=s_low,
                low_backward_p50ranked=s_low_p50rank,
                high_backward=s_high,
                same_low_layers_forward_cut=s_fwd_same,
                random_backward=dict(
                    n_sets=len(s_rand),
                    mean_all_kl=sum(x["all_kl"] for x in s_rand) / len(s_rand) if s_rand else None,
                    median_all_kl=D.exact_median([x["all_kl"] for x in s_rand]) if s_rand else None,
                    mean_masked_kl=(sum(x["masked_kl"] for x in s_rand) / len(s_rand)) if (s_rand and s_rand[0]["masked_kl"] is not None) else None,
                    low_beats_all_kl_count=sum(1 for x in s_rand if s_low["all_kl"] < x["all_kl"]),
                    low_beats_masked_kl_count=sum(1 for x in s_rand if s_low["masked_kl"] is not None and s_low["masked_kl"] < x["masked_kl"]),
                ),
                depth_matched_backward=dict(
                    n_sets=len(s_dm),
                    mean_all_kl=sum(x["all_kl"] for x in s_dm) / len(s_dm) if s_dm else None,
                    median_all_kl=D.exact_median([x["all_kl"] for x in s_dm]) if s_dm else None,
                    mean_masked_kl=(sum(x["masked_kl"] for x in s_dm) / len(s_dm)) if (s_dm and s_dm[0]["masked_kl"] is not None) else None,
                    low_beats_all_kl_count=sum(1 for x in s_dm if s_low["all_kl"] < x["all_kl"]),
                    low_beats_masked_kl_count=sum(1 for x in s_dm if s_low["masked_kl"] is not None and s_low["masked_kl"] < x["masked_kl"]),
                ),
            )
            mk_s = f"mKL={s_low['masked_kl']:.3f} vs fwd={s_fwd_same['masked_kl']:.3f}" if s_low["masked_kl"] is not None else "mKL=n/a"
            print(
                f"    cut {pk} k={k:2d} | low_bwd KL={s_low['all_kl']:.4f} high={s_high['all_kl']:.4f} "
                f"fwd_same={s_fwd_same['all_kl']:.4f} dm_med={p_cut[str(k)]['depth_matched_backward']['median_all_kl']} | {mk_s}",
                flush=True,
            )
        cut_results[pk] = p_cut

    digest_after = full_param_digest(model)
    out = dict(
        model=key,
        revision=rev,
        mask_token_id=mask_id,
        n_fit=len(FIT_PROMPTS),
        n_test=len(DIFFUSION_MASK_PROMPTS_12),
        bw_flux_rank_corr_p00_vs_p50=rank_corr_p00_p50,
        bw_rank_order_p00=rank_p00,
        bw_rank_order_p50=rank_p50,
        mask_sweep=sweep_results,
        iterative_denoise_trajectory=iter_steps,
        cut_ablation=cut_results,
        weights_unchanged=(digest_before == digest_after),
        full_param_sha256=digest_before,
        wall_s=time.time() - t0,
        peak_rss_gib=rss_gib(),
    )
    del model, net
    gc.collect()
    return out


# ======================================================================================
# STAGE 4: Strike 6A — Streaming Weight-Delta Tomography (Qwen2.5-1.5B Base vs Instruct)
# ======================================================================================
def run_strike6_weight_delta() -> dict[str, Any]:
    t0 = time.time()
    print("\n[STAGE 4 / STRIKE 6A] Streaming safetensors weight-delta tomography (1.5B Base vs Instruct)...", flush=True)
    p_base = snapshot_path("qwen2.5-1.5b") / "model.safetensors"
    p_inst = snapshot_path("qwen2.5-1.5b-instruct") / "model.safetensors"
    gen = torch.Generator().manual_seed(60600)

    cfg = json.loads((snapshot_path("qwen2.5-1.5b") / "config.json").read_text())
    L = int(cfg["num_hidden_layers"])
    d = int(cfg["hidden_size"])
    Qs = [D.haar_orthogonal(d, gen, dtype=torch.float64) for _ in range(12)]

    mats = ["self_attn.q_proj.weight", "self_attn.k_proj.weight", "self_attn.v_proj.weight",
            "self_attn.o_proj.weight", "mlp.gate_proj.weight", "mlp.up_proj.weight",
            "mlp.down_proj.weight", "input_layernorm.weight", "post_attention_layernorm.weight"]

    layer_deltas = []
    comp_sq_totals: dict[str, float] = {m: 0.0 for m in mats}
    comp_base_sq_totals: dict[str, float] = {m: 0.0 for m in mats}

    with safe_open(p_base, framework="pt", device="cpu") as fb, safe_open(p_inst, framework="pt", device="cpu") as fi:
        # Global tensors: embed_tokens & final norm
        emb_delta = D.matrix_delta_spectrum(fb.get_tensor("model.embed_tokens.weight"), fi.get_tensor("model.embed_tokens.weight"), k_sub=16)
        norm_delta = D.matrix_delta_spectrum(fb.get_tensor("model.norm.weight"), fi.get_tensor("model.norm.weight"), k_sub=16)

        for i in range(L):
            lrec: dict[str, Any] = dict(layer=i, matrices={})
            for m in mats:
                kname = f"model.layers.{i}.{m}"
                wb = fb.get_tensor(kname)
                wi = fi.get_tensor(kname)
                sp = D.matrix_delta_spectrum(wb, wi, k_sub=16)
                lrec["matrices"][m] = sp
                comp_sq_totals[m] += sp["frob_delta"] ** 2
                comp_base_sq_totals[m] += sp["frob_base"] ** 2
                del wb, wi

            # Static W_O -> [W_gate; W_up] diag(g) alignment in Base vs Instruct
            def _load_cloud(sf):
                wo = sf.get_tensor(f"model.layers.{i}.self_attn.o_proj.weight")
                wg = sf.get_tensor(f"model.layers.{i}.mlp.gate_proj.weight")
                wu = sf.get_tensor(f"model.layers.{i}.mlp.up_proj.weight")
                ln = sf.get_tensor(f"model.layers.{i}.post_attention_layernorm.weight")
                wd = sf.get_tensor(f"model.layers.{i}.mlp.down_proj.weight")
                res = D.weight_cloud_layer_geometry(wo, [wg, wu], ln, W_down=wd, Qs=Qs, ks=(8, 32))
                del wo, wg, wu, ln, wd
                return res

            c_base = _load_cloud(fb)
            c_inst = _load_cloud(fi)
            lrec["static_cloud_base"] = dict(
                rho_with_ln=c_base["frob_with_ln"]["rho_frob"],
                rho_no_ln=c_base["frob_no_ln"]["rho_frob"],
                ln_on_wo=c_base["ln_gain_on_wo_rho"],
                grass_k8=c_base["grassmann"]["k8"]["enrichment"],
                grass_k32=c_base["grassmann"]["k32"]["enrichment"],
            )
            lrec["static_cloud_inst"] = dict(
                rho_with_ln=c_inst["frob_with_ln"]["rho_frob"],
                rho_no_ln=c_inst["frob_no_ln"]["rho_frob"],
                ln_on_wo=c_inst["ln_gain_on_wo_rho"],
                grass_k8=c_inst["grassmann"]["k8"]["enrichment"],
                grass_k32=c_inst["grassmann"]["k32"]["enrichment"],
            )
            lrec["static_cloud_shift"] = {
                k: lrec["static_cloud_inst"][k] - lrec["static_cloud_base"][k]
                for k in lrec["static_cloud_base"]
            }
            # Total layer relative delta norm across all 7 projection matrices
            proj_mats = mats[:7]
            ld_sq = sum(lrec["matrices"][m]["frob_delta"] ** 2 for m in proj_mats)
            lb_sq = sum(lrec["matrices"][m]["frob_base"] ** 2 for m in proj_mats)
            lrec["layer_total_rel_frob"] = math.sqrt(ld_sq / max(lb_sq, D.EPS))
            layer_deltas.append(lrec)
            gc.collect()

    total_layer_d_sq = sum(comp_sq_totals.values())
    comp_summary = {}
    for m in mats:
        rel_list = [x["matrices"][m]["rel_frob"] for x in layer_deltas]
        row = dict(
            median_rel_frob=D.exact_median(rel_list),
            max_rel_frob=max(rel_list),
            max_rel_frob_layer=int(max(range(L), key=lambda j: rel_list[j])),
            pooled_rel_frob=math.sqrt(comp_sq_totals[m] / max(comp_base_sq_totals[m], D.EPS)),
            share_of_total_layer_delta_energy=comp_sq_totals[m] / max(total_layer_d_sq, D.EPS),
        )
        if "delta_erank_entropy" in layer_deltas[0]["matrices"][m]:
            row["median_delta_erank_entropy"] = D.exact_median([x["matrices"][m]["delta_erank_entropy"] for x in layer_deltas])
            row["median_base_erank_entropy"] = D.exact_median([x["matrices"][m]["base_erank_entropy"] for x in layer_deltas])
            row["median_subspace_enrichment_k16"] = D.exact_median([x["matrices"][m]["subspace_enrichment"] for x in layer_deltas])
            row["median_delta_energy_in_base_top16_enrichment"] = D.exact_median([x["matrices"][m]["delta_energy_in_base_topk_enrichment"] for x in layer_deltas])
        comp_summary[m] = row

    out = dict(
        base_revision=PINNED_MODELS["qwen2.5-1.5b"][1],
        inst_revision=PINNED_MODELS["qwen2.5-1.5b-instruct"][1],
        L=L,
        d=d,
        embed_tokens_delta=emb_delta,
        final_norm_delta=norm_delta,
        component_summary=comp_summary,
        median_static_rho_base=D.exact_median([x["static_cloud_base"]["rho_with_ln"] for x in layer_deltas]),
        median_static_rho_inst=D.exact_median([x["static_cloud_inst"]["rho_with_ln"] for x in layer_deltas]),
        median_static_rho_shift=D.exact_median([x["static_cloud_shift"]["rho_with_ln"] for x in layer_deltas]),
        layers=layer_deltas,
        wall_s=time.time() - t0,
        peak_rss_gib=rss_gib(),
    )
    print(f"  DONE streaming delta in {out['wall_s']:.1f}s | rss={out['peak_rss_gib']:.2f}GiB", flush=True)
    for m in mats:
        cs = comp_summary[m]
        er = cs.get("median_delta_erank_entropy", 0.0)
        enr = cs.get("median_subspace_enrichment_k16", 0.0)
        print(f"    {m:30s} rel={cs['median_rel_frob']:.4f} share={cs['share_of_total_layer_delta_energy']:.3f} erank={er:.1f} sub_enr={enr:.2f}", flush=True)
    return out


# ======================================================================================
# STAGE 5 & 6: Strike 6B — Guarded Sequential Live-Flow Tomography on 1.5B Base / Instruct
# ======================================================================================
def run_strike6_15b_live(key: str) -> dict[str, Any]:
    t0 = time.time()
    print(f"\n[STAGE 5/6 / STRIKE 6B] Loading {key} under resource guard...", flush=True)
    model, tok, rev, kind = load_model(key)
    net = D.DeepNet(model, kind)
    digest_before = full_param_digest(model)
    gen = torch.Generator().manual_seed(61500)  # IDENTICAL seed for Base & Instruct!

    prose_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in TEST_PROMPTS_24[:2]]
    inst_ids = [tok(txt, return_tensors="pt").input_ids for _, txt in INSTRUCT_PROMPTS_4[:2]]
    suites = [("prose", prose_ids), ("instruct", inst_ids)]

    # Verify exact replay + split attn + FD JVP
    h0 = net.begin(prose_ids[0])
    hc = h0
    max_sp = 0.0
    for i in range(net.L):
        fa = net.FA(i, hc)
        fa_s = net.attn_split_eval(i, hc, hc, hc, pos=net.pos_ids)
        max_sp = max(max_sp, float((fa - fa_s).norm() / fa.norm().clamp_min(D.EPS)))
        hc = net.FM(i, fa)
    ref = net.reference(prose_ids[0])
    replay_err = float((net.finish(hc) - ref).norm() / ref.norm().clamp_min(D.EPS))
    h_mid = net.begin(prose_ids[0])
    for i in range(net.L // 2):
        h_mid = net.block(i, h_mid)
    fd_jvp_err = D.finite_diff_jvp_check(net, net.L // 2, h_mid, D.content_tangent(h_mid), eps=3e-3)
    print(f"  {key} verify: replay={replay_err:.2e} split={max_sp:.2e} fd_jvp={fd_jvp_err:.2e} rss={rss_gib():.2f}GiB", flush=True)

    # Unembedding basis
    W_U, g_final = unemb_weights(net)
    ubasis = D.unembedding_singular_basis(W_U, g_final)

    suite_results: dict[str, Any] = {}
    max_id_err = 0.0
    max_leib_err = 0.0
    max_causal_leak = 0.0
    max_plaq_leak = 0.0
    max_plaq_leak_rel = 0.0
    plaq_layer_set = {0, 4, 8, 12, 16, 20, 24, 26}
    cone_layer_set = set(range(0, net.L, 2)) | {net.L - 1}

    for sname, id_list in suites:
        print(f"  Running suite={sname} ({len(id_list)} prompts, T={[int(x.shape[1]) for x in id_list]})...", flush=True)
        # Pre-pass hidden states & writes
        hs_all, das_all, Ws_all = [], [], []
        for ids in id_list:
            h = net.begin(ids)
            hs, das, wl = [], [], [h[0]]
            for i in range(net.L):
                hs.append(h)
                fa = net.FA(i, h)
                nxt = net.FM(i, fa)
                das.append((fa - h).detach())
                wl.extend([(fa - h)[0], (nxt - fa)[0]])
                h = nxt
            hs_all.append(hs)
            das_all.append(das)
            Ws_all.append(torch.stack(wl))

        # Ledger + unembedding per prompt
        led_attn = [[] for _ in range(net.L)]
        led_mlp = [[] for _ in range(net.L)]
        led_mlp_sw = [[] for _ in range(net.L)]
        top8_list = []
        unemb_list = []
        for Wp in Ws_all:
            ed = Wp.cumsum(0)[:, 1:].pow(2).mean((0, 1))
            top8 = ed.topk(8).indices
            top8_list.append(float(ed[top8].sum() / ed.sum().clamp_min(D.EPS)))
            L_res = D.ledger(Wp[:, 1:])
            surv = (L_res["survival"] * L_res["energy"]).sum(1) / L_res["energy"].sum(1).clamp_min(D.EPS)
            surv_sw = (L_res["survival_swapped"] * L_res["energy"]).sum(1) / L_res["energy"].sum(1).clamp_min(D.EPS)
            for i in range(net.L):
                led_attn[i].append(float(surv[2 * i + 1]))
                led_mlp[i].append(float(surv[2 * i + 2]))
                led_mlp_sw[i].append(float(surv_sw[2 * i + 2]))
            unemb_list.append(D.analyze_writes_in_unemb_basis(Wp[:, 1:], ubasis, top8))

        layers_out = []
        for i in range(net.L):
            acc: dict[str, list[float]] = {k: [] for k in (
                "bracket", "parallel_error", "mlp_vs_random_multi", "mlp_vs_radial_matched",
                "mlp_vs_cross_prompt_donor", "content_lateral", "random_lateral",
                "content_v_share", "content_qk_share", "content_vqk_cos", "alpha0_content_lateral",
                "pos_jvp_offdiag_sum", "write_gap", "pattern_gap", "effective_heads", "sink_mass",
                "plaq_content_tot", "plaq_random_tot", "plaq_bos_ratio", "plaq_relay_3body",
            )}
            for p_idx, ids in enumerate(id_list):
                net.begin(ids)
                h = hs_all[p_idx][i]
                donor = das_all[(p_idx + 1) % len(id_list)][i]
                b_ext, _ = D.bracket_extended(net, i, h, gen, donor_da=donor, n_draws=3)
                max_id_err = max(max_id_err, float(b_ext["identity_error"][0, 1:].max()))
                for k in ("bracket", "parallel_error", "mlp_vs_random_multi", "mlp_vs_radial_matched", "mlp_vs_cross_prompt_donor"):
                    acc[k].append(D.exact_median(b_ext[k][0, 1:]))

                O, P = net.heads(i, h)
                c_out, _, _ = D.coupling(O, P, net.groups, gen, n_perm=100)
                for k in ("write_gap", "pattern_gap", "effective_heads", "sink_mass"):
                    acc[k].append(c_out[k])

                # Cone + Leibniz + RoPE alpha=0 + continuous d/dp on prompt 0 (15 layers covering full depth < 150s!)
                if p_idx == 0 and i in cone_layer_set:
                    vc = D.content_tangent(h)
                    vr = D.same_norm_random(vc, gen)
                    lc = D.leibniz_light_cone(net, i, h, vc, pos=net.pos_ids)
                    lr = D.leibniz_light_cone(net, i, h, vr, pos=net.pos_ids)
                    max_leib_err = max(max_leib_err, lc["leibniz_identity_err"], lr["leibniz_identity_err"])
                    max_causal_leak = max(max_causal_leak, float(torch.triu(lc["F_total"], 1).max()))
                    acc["content_lateral"].append(lc["summary_total"]["lateral_share"])
                    acc["random_lateral"].append(lr["summary_total"]["lateral_share"])
                    acc["content_v_share"].append(lc["offdiag_v_share"])
                    acc["content_qk_share"].append(lc["offdiag_qk_share"])
                    acc["content_vqk_cos"].append(lc["offdiag_vqk_cos"])

                    old_pe = net.pe
                    net.pe = net.rope_cos_sin(torch.zeros_like(net.pos_ids), h.dtype)
                    acc["alpha0_content_lateral"].append(D.cone_summary(D.light_cone(net, i, h, vc))["lateral_share"])
                    net.pe = old_pe

                    pj = D.positional_phase_jvp_cone(net, i, h, pos=net.pos_ids)
                    acc["pos_jvp_offdiag_sum"].append(pj["summary"]["forward"] + pj["summary"]["backward"])

                    # Plaquettes on 8 evenly spaced layer pairs covering full depth cleanly under 300s!
                    if i in plaq_layer_set:
                        pc = D.interaction_plaquettes(net, i, h, vc, eps_rel=0.2, two_layer=True)
                        pr = D.interaction_plaquettes(net, i, h, vr, eps_rel=0.2, two_layer=True)
                        max_plaq_leak = max(max_plaq_leak, pc["causal_leak_max"], pr["causal_leak_max"])
                        max_plaq_leak_rel = max(max_plaq_leak_rel, pc["causal_leak_rel_max"], pr["causal_leak_rel_max"])
                        acc["plaq_content_tot"].append(pc["interior_tot_mean"])
                        acc["plaq_random_tot"].append(pr["interior_tot_mean"])
                        acc["plaq_bos_ratio"].append(pc["bos_to_interior_ratio"])
                        acc["plaq_relay_3body"].append(pc["relay_3body_share"])

            row = {k: (sum(v) / len(v) if v else None) for k, v in acc.items()}
            row["layer"] = i
            row["attn_survival"] = sum(led_attn[i]) / len(led_attn[i])
            row["mlp_survival"] = sum(led_mlp[i]) / len(led_mlp[i])
            row["mlp_survival_swapped"] = sum(led_mlp_sw[i]) / len(led_mlp_sw[i])
            layers_out.append(row)

        cone_rows = [r for r in layers_out if r["content_lateral"] is not None]
        plaq_rows = [r for r in layers_out if r["plaq_content_tot"] is not None]
        suite_results[sname] = dict(
            median_parallel_error=D.exact_median([r["parallel_error"] for r in layers_out]),
            median_bracket=D.exact_median([r["bracket"] for r in layers_out]),
            median_mlp_vs_random_multi=D.exact_median([r["mlp_vs_random_multi"] for r in layers_out]),
            median_mlp_vs_radial_matched=D.exact_median([r["mlp_vs_radial_matched"] for r in layers_out]),
            median_content_lateral=D.exact_median([r["content_lateral"] for r in cone_rows]),
            median_random_lateral=D.exact_median([r["random_lateral"] for r in cone_rows]),
            median_content_v_share=D.exact_median([r["content_v_share"] for r in cone_rows]),
            median_content_qk_share=D.exact_median([r["content_qk_share"] for r in cone_rows]),
            median_plaq_content_tot=D.exact_median([r["plaq_content_tot"] for r in plaq_rows]),
            median_plaq_random_tot=D.exact_median([r["plaq_random_tot"] for r in plaq_rows]),
            median_plaq_bos_ratio=D.exact_median([r["plaq_bos_ratio"] for r in plaq_rows]),
            median_attn_survival=D.exact_median([r["attn_survival"] for r in layers_out]),
            median_mlp_survival=D.exact_median([r["mlp_survival"] for r in layers_out]),
            median_mlp_survival_swapped=D.exact_median([r["mlp_survival_swapped"] for r in layers_out]),
            mlp_below_null_count=sum(1 for r in layers_out if r["mlp_survival"] < r["mlp_survival_swapped"]),
            median_sink_mass=D.exact_median([r["sink_mass"] for r in layers_out]),
            top8_energy_mean=sum(top8_list) / len(top8_list),
            unembedding=unemb_list[0],
            layers=layers_out,
        )

    digest_after = full_param_digest(model)
    out = dict(
        model=key,
        revision=rev,
        kind=kind,
        L=net.L,
        H=net.H,
        kv=net.kv,
        d=net.d,
        replay_error=replay_err,
        split_attn_error=max_sp,
        live_fd_jvp_rel_err=fd_jvp_err,
        max_bracket_identity_error=max_id_err,
        max_leibniz_identity_error=max_leib_err,
        max_causal_leak_cone=max_causal_leak,
        max_causal_leak_plaquette=max_plaq_leak,
        max_causal_leak_plaquette_rel=max_plaq_leak_rel,
        weights_unchanged=(digest_before == digest_after),
        full_param_sha256=digest_before,
        suites=suite_results,
        wall_s=time.time() - t0,
        peak_rss_gib=rss_gib(),
    )
    print(f"  DONE {key} in {out['wall_s']:.1f}s | rss={out['peak_rss_gib']:.2f}GiB | weights_ok={out['weights_unchanged']}", flush=True)
    del model, net
    gc.collect()
    return out


# ======================================================================================
# STAGE 7: Assemble sealed deep_gap_findings.json & neon_deep_gui_stream.json
# ======================================================================================
def run_assemble() -> None:
    print("\n[STAGE 7 / ASSEMBLE] Merging all stages and sealing findings + GUI stream...", flush=True)
    s1 = json.loads((ROOT / "stage_strike1_3_4.json").read_text())
    s2 = json.loads((ROOT / "stage_strike2_b1.json").read_text())
    s5 = json.loads((ROOT / "stage_strike5_diff.json").read_text())
    s6d = json.loads((ROOT / "stage_strike6_delta.json").read_text())
    s6b = json.loads((ROOT / "stage_strike6_15b_base.json").read_text())
    s6i = json.loads((ROOT / "stage_strike6_15b_inst.json").read_text())
    gui_raw = json.loads((ROOT / "stage_gui_capture.json").read_text())

    # Cross-correlate 1.5B per-layer weight-delta magnitude vs live-flow shifts (Base -> Instruct)
    L15 = s6d["L"]
    layer_dw = [x["layer_total_rel_frob"] for x in s6d["layers"]]
    q15_comparison: dict[str, Any] = {}
    for sname in ("prose", "instruct"):
        lb = s6b["suites"][sname]["layers"]
        li = s6i["suites"][sname]["layers"]
        d_par = [li[i]["parallel_error"] - lb[i]["parallel_error"] for i in range(L15)]
        c_idx = [i for i in range(L15) if lb[i]["content_lateral"] is not None]
        d_lat = [li[i]["content_lateral"] - lb[i]["content_lateral"] for i in c_idx]
        dw_c = [layer_dw[i] for i in c_idx]
        d_msurv = [li[i]["mlp_survival"] - lb[i]["mlp_survival"] for i in range(L15)]
        d_asurv = [li[i]["attn_survival"] - lb[i]["attn_survival"] for i in range(L15)]
        d_sink = [li[i]["sink_mass"] - lb[i]["sink_mass"] for i in range(L15)]
        p_idx = [i for i in range(L15) if lb[i]["plaq_content_tot"] is not None]
        d_plaq = [li[i]["plaq_content_tot"] - lb[i]["plaq_content_tot"] for i in p_idx]
        dw_p = [layer_dw[i] for i in p_idx]
        q15_comparison[sname] = dict(
            base_summary={k: v for k, v in s6b["suites"][sname].items() if k not in ("layers", "unembedding")},
            inst_summary={k: v for k, v in s6i["suites"][sname].items() if k not in ("layers", "unembedding")},
            per_layer_shifts=dict(
                layer_rel_dw=layer_dw,
                delta_parallel_error=d_par,
                cone_layers=c_idx,
                delta_content_lateral=d_lat,
                delta_mlp_survival=d_msurv,
                delta_attn_survival=d_asurv,
                delta_sink_mass=d_sink,
                plaq_layers=p_idx,
                delta_plaq_content_tot=d_plaq,
            ),
            spearman_dw_vs_abs_delta_par=D.spearman(layer_dw, [abs(x) for x in d_par]),
            spearman_dw_vs_abs_delta_lat=D.spearman(dw_c, [abs(x) for x in d_lat]),
            spearman_dw_vs_abs_delta_msurv=D.spearman(layer_dw, [abs(x) for x in d_msurv]),
            spearman_dw_vs_abs_delta_plaq=D.spearman(dw_p, [abs(x) for x in d_plaq]),
            spearman_dw_vs_signed_delta_par=D.spearman(layer_dw, d_par),
            spearman_dw_vs_signed_delta_plaq=D.spearman(dw_p, d_plaq),
        )

    findings = dict(
        schema="lpi301.deep_gap_findings.v1",
        pinned_models={k: dict(repo=v[0], revision=v[1], kind=v[2]) for k, v in PINNED_MODELS.items()},
        prompt_counts=dict(fit=len(FIT_PROMPTS), test_24=len(TEST_PROMPTS_24), instruct=len(INSTRUCT_PROMPTS_4), diffusion=len(DIFFUSION_MASK_PROMPTS_12)),
        aggregation_protocol="exact_median (average of middle two for even n); max over all tokens/prompts for algebraic identity errors",
        strike1_3_4_core_models=s1,
        strike2_b1_parallel_ablation=s2,
        strike5_diffusion_denoising_and_cut=s5,
        strike6_weight_delta_15b=s6d,
        strike6_live_15b_base=s6b,
        strike6_live_15b_inst=s6i,
        strike6_15b_base_vs_inst_overlay=q15_comparison,
    )
    findings["sha256_body"] = D.seal_payload(findings)
    (ROOT / "deep_gap_findings.json").write_text(json.dumps(findings, indent=None))

    # Build unified neon_deep_gui_stream.json extending LPI-300 showcase_gui_stream.json!
    base_gui_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/showcase_gui_stream.json")
    base_gui = json.loads(base_gui_path.read_text())

    # Merge existing LPI-300 frames with new rolled reaction + random cone null + plaquette curvature
    merged_frames = []
    for i, f0 in enumerate(base_gui["frames"]):
        mf = dict(f0)
        mf["mlp_vs_swapped"] = gui_raw["mlp_vs_swapped_frames"][i]
        mf["flux_random_null"] = gui_raw["cone_random_flux_frames"][i]
        if i < len(gui_raw["plaquette_dir_frames"]):
            mf["plaquette_curvature"] = gui_raw["plaquette_dir_frames"][i]
            mf["plaquette_random_null"] = gui_raw["plaquette_null_frames"][i]
        merged_frames.append(mf)

    raw_bytes = 0
    for f in merged_frames:
        for k in ("bracket", "mlp_vs_random", "mlp_vs_swapped", "flux", "flux_random_null",
                  "head_coupling", "plaquette_curvature", "plaquette_random_null"):
            if k in f:
                raw_bytes += len(base64.b64decode(f[k]["b64"]))
    for k in ("ledger_cos", "write_energy", "ribbons_xyz"):
        raw_bytes += len(base64.b64decode(base_gui[k]["b64"]))

    deep_gui = dict(
        schema="lpi301.deep_showcase.v1",
        extends_schema=base_gui["schema"],
        extends_sha256_body=base_gui["sha256_body"],
        model=gui_raw["model"],
        revision=gui_raw["revision"],
        prompt=gui_raw["prompt"],
        T=gui_raw["T"],
        L=gui_raw["L"],
        decode="value = int8 * scale; row-major; shape as given",
        fields=dict(
            **base_gui["fields"],
            mlp_vs_swapped="[T] MLP reaction to real / swapped-token attention write (closes LPI-300 missing null)",
            flux_random_null="[target,source] random-tangent JVP amplitude null (closes LPI-300 missing null)",
            plaquette_curvature="[target,source] 2-layer Interaction Plaquette mixed-derivative curvature (Concept 5 LIVE)",
            plaquette_random_null="[target,source] matched same-norm random-tangent Interaction Plaquette null",
            ledger_survival_swapped="[2L+1] swapped-token survival null (closes LPI-300 View 3 honesty gap)",
            ribbons_top3_variance_explained="scalar variance share captured by 3D SVD ribbons (closes LPI-300 View 4 honesty gap)",
            static_weight_cloud="per-layer static W_O -> [W_gate;W_up] diag(g) Frobenius & Grassmannian alignment",
            rope_phase_split="per-layer Leibniz V-vs-QK split, RoPE alpha=0 ablation, and continuous d/dp JVP energy",
            base_vs_instruct_delta_overlay="Qwen2.5-1.5B Base vs Instruct per-layer weight-delta & live-flow shift overlay",
        ),
        tokens=gui_raw["tokens"],
        frames=merged_frames,
        ledger_cos=base_gui["ledger_cos"],
        write_energy=base_gui["write_energy"],
        ribbons_xyz=base_gui["ribbons_xyz"],
        ledger_survival_own=gui_raw["ledger_survival_own"],
        ledger_survival_swapped=gui_raw["ledger_survival_swapped"],
        ribbons_top3_variance_explained=gui_raw["ribbons_top3_variance_explained"],
        static_weight_cloud=gui_raw["static_weight_cloud_profile"],
        rope_phase_split=gui_raw["rope_phase_profile"],
        base_vs_instruct_delta_overlay=dict(
            model_base="qwen2.5-1.5b",
            model_inst="qwen2.5-1.5b-instruct",
            L=L15,
            prose=q15_comparison["prose"]["per_layer_shifts"],
            instruct=q15_comparison["instruct"]["per_layer_shifts"],
            static_rho_shift=[x["static_cloud_shift"]["rho_with_ln"] for x in s6d["layers"]],
        ),
        budget=dict(
            payload_bytes_raw_int8=raw_bytes,
            bytes_per_token=raw_bytes / gui_raw["T"],
            layer_frames=gui_raw["L"],
            sweep_fps_60hz_seconds=gui_raw["L"] / 60.0,
            MB_per_s_at_10_tokens_per_s=raw_bytes / gui_raw["T"] * 10.0 / 1e6,
        ),
    )
    deep_gui["sha256_body"] = D.seal_payload(deep_gui)
    (ROOT / "neon_deep_gui_stream.json").write_text(json.dumps(deep_gui, indent=None))
    print(f"  Sealed deep_gap_findings.json ({findings['sha256_body'][:16]}...)", flush=True)
    print(f"  Sealed neon_deep_gui_stream.json ({deep_gui['sha256_body'][:16]}..., raw_int8={raw_bytes} B)", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", required=True, choices=[
        "strike1_3_4", "strike2_b1", "strike5_diff", "strike6_delta",
        "strike6_15b_base", "strike6_15b_inst", "assemble", "all",
    ])
    args = ap.parse_args()

    if args.stage in ("strike1_3_4", "all"):
        res = {}
        gui = None
        for k in ("smollm2-360m", "qwen2.5-0.5b", "qwen3-0.6b-bd3lm", "me5-small"):
            r, g = run_core_model_strikes(k, capture_gui=(k == "smollm2-360m"))
            res[k] = r
            if g is not None:
                gui = g
        (ROOT / "stage_strike1_3_4.json").write_text(json.dumps(res))
        if gui is not None:
            (ROOT / "stage_gui_capture.json").write_text(json.dumps(gui))

    if args.stage in ("strike2_b1", "all"):
        res2 = {}
        for k in ("smollm2-360m", "qwen2.5-0.5b"):
            res2[k] = run_strike2_b1_model(k)
        (ROOT / "stage_strike2_b1.json").write_text(json.dumps(res2))

    if args.stage in ("strike5_diff", "all"):
        res5 = run_strike5_diffusion()
        (ROOT / "stage_strike5_diff.json").write_text(json.dumps(res5))

    if args.stage in ("strike6_delta", "all"):
        res6d = run_strike6_weight_delta()
        (ROOT / "stage_strike6_delta.json").write_text(json.dumps(res6d))

    if args.stage == "strike6_15b_base":
        res6b = run_strike6_15b_live("qwen2.5-1.5b")
        (ROOT / "stage_strike6_15b_base.json").write_text(json.dumps(res6b))

    if args.stage == "strike6_15b_inst":
        res6i = run_strike6_15b_live("qwen2.5-1.5b-instruct")
        (ROOT / "stage_strike6_15b_inst.json").write_text(json.dumps(res6i))

    if args.stage in ("assemble", "all"):
        run_assemble()


if __name__ == "__main__":
    main()
