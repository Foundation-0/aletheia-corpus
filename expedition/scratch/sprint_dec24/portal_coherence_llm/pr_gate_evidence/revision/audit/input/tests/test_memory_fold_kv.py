"""Tests for FoldKVCache, 3-bit KIVI, clean IR radar, Semantic IVF, 64K re-basing, and HF parity."""

from __future__ import annotations

import torch
from transformers import LlamaConfig, LlamaForCausalLM, Qwen3Config, Qwen3ForCausalLM

from coherence_llm.memory import (
    FoldKVCache,
    FoldKVConfig,
    SphericalIVFIndex,
    apply_rope,
    attach_fold_memory,
    invert_rope,
    pack_kivi_groupwise,
    quantize_4bit_clean,
    rope_cos_sin,
    unpack_kivi_groupwise,
)


def _tiny_qwen3() -> Qwen3ForCausalLM:
    torch.manual_seed(20)
    cfg = Qwen3Config(
        vocab_size=128,
        hidden_size=64,
        intermediate_size=128,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=16,
        max_position_embeddings=512,
    )
    return Qwen3ForCausalLM(cfg).eval()


def _tiny_llama() -> LlamaForCausalLM:
    torch.manual_seed(21)
    cfg = LlamaConfig(
        vocab_size=128,
        hidden_size=64,
        intermediate_size=128,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        max_position_embeddings=512,
    )
    return LlamaForCausalLM(cfg).eval()


def test_rope_exact_invertibility_full_and_partial() -> None:
    inv_freq = 1.0 / (10000.0 ** (torch.arange(0, 16, 2, dtype=torch.float32) / 16.0))
    pos = torch.arange(0, 48, dtype=torch.float32)
    # Full rotary
    c, s = rope_cos_sin(inv_freq, pos, head_dim=16)
    x = torch.randn(1, 2, 48, 16)
    rec = invert_rope(apply_rope(x, c.view(1, 1, 48, 16), s.view(1, 1, 48, 16)), c.view(1, 1, 48, 16), s.view(1, 1, 48, 16))
    assert float((rec - x).abs().max().item()) < 1e-5

    # Partial rotary (16 rotary + 16 NoPE)
    c_p, s_p = rope_cos_sin(inv_freq, pos)
    x_p = torch.randn(1, 2, 48, 32)
    y_p = apply_rope(x_p, c_p.view(1, 1, 48, 16), s_p.view(1, 1, 48, 16))
    assert float((y_p[..., 16:] - x_p[..., 16:]).abs().max().item()) == 0.0
    rec_p = invert_rope(y_p, c_p.view(1, 1, 48, 16), s_p.view(1, 1, 48, 16))
    assert float((rec_p - x_p).abs().max().item()) < 1e-5


def test_clean_4bit_ir_mask_zero_uv_leak_and_kivi_compression() -> None:
    mask = torch.zeros(32, dtype=torch.bool)
    mask[8:16] = True
    mask[24:32] = True
    x = torch.randn(1, 4, 10, 32) * 5.0
    q = quantize_4bit_clean(x, mask=mask, mode="nearest")
    assert float(q[..., ~mask].abs().max().item()) == 0.0
    # Active IR dims should be closely approximated
    ir_err = float((q[..., mask] - x[..., mask]).abs().mean().item())
    assert ir_err < 1.0

    # Real 3-bit KIVI compression saves substantial bytes vs BF16
    k = torch.randn(1, 4, 128, 32)
    v = torch.randn(1, 4, 128, 32)
    qb = pack_kivi_groupwise(k, v, n_bits=3, group_size=64, offload_to_cpu=True)
    native_bf16 = k.numel() * 2 * 2
    assert qb.theoretical_packed_bytes < native_bf16 / 3.5
    kr, vr = unpack_kivi_groupwise(qb, dtype=torch.float32)
    assert kr.shape == k.shape and vr.shape == v.shape
    assert float(torch.nn.functional.cosine_similarity(k.flatten(), kr.flatten(), dim=0).item()) > 0.96
    assert float(torch.nn.functional.cosine_similarity(v.flatten(), vr.flatten(), dim=0).item()) > 0.96


def test_exact_parity_against_stock_hf_qwen3_and_llama() -> None:
    """When cold_bits=None and k_unfold >= all blocks, FoldKVCache MUST match stock HF exactly."""
    for model in (_tiny_qwen3(), _tiny_llama()):
        prompt = torch.randint(0, 128, (1, 96))
        next_toks = torch.randint(0, 128, (1, 4))
        full = torch.cat([prompt, next_toks], dim=1)

        with torch.inference_mode():
            ref_logits = model(input_ids=full, use_cache=False).logits

        # Run streaming prefill + 4 incremental decode steps with lossless unfold-all FoldKVCache
        cfg = FoldKVConfig(
            block_size=16,
            sink_tokens=4,
            window_size=32,
            k_unfold=64,         # >= all archived blocks (4 blocks)
            cold_bits=None,      # exact lossless cold shadow
            rebase_positions=False,
        )
        with attach_fold_memory(model, cfg) as cache:
            with torch.inference_mode():
                out_pre = model(input_ids=prompt, past_key_values=cache, use_cache=True)
                dec_logits = []
                for step in range(4):
                    tok = next_toks[:, step : step + 1]
                    out_d = model(input_ids=tok, past_key_values=cache, use_cache=True)
                    dec_logits.append(out_d.logits)
            assert cache.get_layer(0).num_archived_blocks >= 3

        got_all = torch.cat([out_pre.logits] + dec_logits, dim=1)
        max_diff = float((got_all - ref_logits).abs().max().item())
        assert max_diff < 1e-4, f"Exact unfold-all parity failed on {type(model).__name__}: max_diff={max_diff}"


def test_streaming_ivf_and_rebased_generate_end_to_end() -> None:
    model = _tiny_qwen3()
    prompt = torch.randint(0, 128, (1, 160))

    # 1. Standard M7+M8 3-bit KIVI + clean IR radar + Semantic IVF
    cfg_ivf = FoldKVConfig(
        block_size=8,
        sink_tokens=4,
        window_size=24,
        k_unfold=4,
        cold_bits=3,
        radar_mode="ir_centroid_clean",
        index_mode="ivf",
        ivf_clusters=6,
        ivf_nprobe=2,
        rebase_positions=False,
    )
    with attach_fold_memory(model, cfg_ivf) as cache:
        with torch.inference_mode():
            gen = model.generate(
                input_ids=prompt,
                past_key_values=cache,
                max_new_tokens=6,
                do_sample=False,
                pad_token_id=0,
            )
        assert gen.shape == (1, 166)
        stats = cache.memory_stats()
        assert stats["archived_blocks_per_layer"] >= 15
        assert stats["hot_compression_ratio"] > 2.5
        assert stats["whole_cache_compression_ratio"] > 1.4
        assert cache.get_layer(0).last_ivf_scanned_nodes < cache.get_layer(0).num_archived_blocks

    # 2. Gate 17D Window-Anchored Content-Frame Position Re-Basing
    cfg_rebase = FoldKVConfig(
        block_size=8,
        sink_tokens=4,
        window_size=24,
        k_unfold=4,
        cold_bits=3,
        rebase_positions=True,
    )
    with attach_fold_memory(model, cfg_rebase) as cache_re:
        with torch.inference_mode():
            gen_re = model.generate(
                input_ids=prompt,
                past_key_values=cache_re,
                max_new_tokens=6,
                do_sample=False,
                pad_token_id=0,
            )
        assert gen_re.shape == (1, 166)
        assert cache_re.memory_stats()["rebase_positions"] is True


def test_pure_hf_cache_without_hooks_and_spherical_ivf_unit() -> None:
    """FoldKVCache also works cleanly as a bare HF Cache without any model hooks attached."""
    model = _tiny_llama()
    cache = FoldKVCache.from_model(model, block_size=8, sink_tokens=4, window_size=16, cold_bits=3)
    prompt = torch.randint(0, 128, (1, 48))
    with torch.inference_mode():
        out = model(input_ids=prompt, past_key_values=cache, use_cache=True)
        assert out.logits.shape == (1, 48, 128)
        assert cache.get_seq_length() == 48
        assert cache.get_layer(0).num_archived_blocks >= 3

    # Direct SphericalIVFIndex unit test
    X = torch.randn(4, 64, 16)
    ivf = SphericalIVFIndex.build(X, num_clusters=8, n_iters=8)
    q = torch.randn(4, 2, 5, 16)
    mask, scanned = ivf.probe(q, n_probe=2)
    assert mask.shape == (4, 5, 64)
    assert scanned < 64.0
