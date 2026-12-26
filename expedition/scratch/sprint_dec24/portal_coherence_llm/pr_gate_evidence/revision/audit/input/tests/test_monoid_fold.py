"""Claim-verification tests for real-time binary-counter MonoidFoldCache (flat W + O(log T) inference)."""

from __future__ import annotations

import math

import torch
import torch.nn.functional as F
from transformers import LlamaConfig, LlamaForCausalLM, Qwen3Config, Qwen3ForCausalLM

from coherence_llm.memory import (
    MonoidFoldCache,
    MonoidFoldConfig,
    MonoidFoldLayer,
    apply_rope,
    attach_monoid_fold,
    rope_cos_sin,
)


def _tiny_qwen3(seed: int = 90) -> Qwen3ForCausalLM:
    torch.manual_seed(seed)
    cfg = Qwen3Config(
        vocab_size=96,
        hidden_size=48,
        intermediate_size=96,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=12,
        max_position_embeddings=256,
    )
    return Qwen3ForCausalLM(cfg).eval()


def _tiny_llama(seed: int = 91) -> LlamaForCausalLM:
    torch.manual_seed(seed)
    cfg = LlamaConfig(
        vocab_size=96,
        hidden_size=48,
        intermediate_size=96,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        max_position_embeddings=256,
    )
    return LlamaForCausalLM(cfg).eval()


def test_monoid_binary_counter_popcount_and_uniform_conservation() -> None:
    """Binary-counter O(log T) popcount bound + Lean Theorem monoid_fold_unfold_conservation_and_block_deriv."""
    torch.manual_seed(101)
    d_h = 16
    layer = MonoidFoldLayer(
        layer_idx=0,
        head_dim=d_h,
        config=MonoidFoldConfig(sink_tokens=4, exact_window=16, rung="floor"),
        inv_freq=None,
    )

    # Stream 1..500 tokens and check exact popcount(M) and mass conservation at every milestone
    for step in range(500):
        k = torch.randn(1, 2, 1, d_h)
        v = torch.randn(1, 2, 1, d_h)
        layer.append_tokens(k, v)
        m = layer.evicted_tokens
        assert layer.conserved_mass == layer.total_tokens == step + 1
        assert len(layer.bins) == m.bit_count()
        if m >= 1:
            assert len(layer.bins) <= math.floor(math.log2(m)) + 1
        # Strict chronological ordering across octave-aged bins
        for i in range(len(layer.bins) - 1):
            assert layer.bins[i].pos_hi < layer.bins[i + 1].pos_lo

    # Exact uniform-block conservation (s_b + log B == B identical tokens in exact softmax)
    cons_layer = MonoidFoldLayer(
        layer_idx=0,
        head_dim=d_h,
        config=MonoidFoldConfig(sink_tokens=0, exact_window=4, rung="floor"),
        inv_freq=None,
    )
    k_blk = torch.randn(1, 2, 1, d_h).expand(1, 2, 16, d_h).clone()
    v_blk = torch.randn(1, 2, 1, d_h).expand(1, 2, 16, d_h).clone()
    k_win = torch.randn(1, 2, 4, d_h)
    v_win = torch.randn(1, 2, 4, d_h)
    k_new = torch.randn(1, 2, 1, d_h)
    v_new = torch.randn(1, 2, 1, d_h)
    q = torch.randn(1, 2, 1, d_h)
    scaling = 1.0 / math.sqrt(d_h)

    cons_layer.append_tokens(torch.cat([k_blk, k_win], dim=2), torch.cat([v_blk, v_win], dim=2))
    assert cons_layer.n_live_bins == 1 and cons_layer.bins[0].mass == 16

    out_folded = cons_layer.attend_chunk(
        q, q, k_new, v_new, torch.tensor([20.0]), scaling=scaling
    )
    k_full = torch.cat([k_blk, k_win, k_new], dim=2)
    v_full = torch.cat([v_blk, v_win, v_new], dim=2)
    out_exact = torch.matmul(F.softmax(torch.matmul(q, k_full.transpose(-2, -1)) * scaling, dim=-1), v_full)
    diff = float((out_folded - out_exact).abs().max().item())
    assert diff < 1e-5, f"Uniform-block +log(B) conservation violated: diff={diff}"


def test_monoid_fold_exact_hf_parity_and_flat_scaling_generate() -> None:
    """Exact <1e-4 parity vs stock HF before eviction, and flat W + O(log T) live generate() after eviction."""
    torch.manual_seed(102)
    short_ids = torch.randint(0, 96, (1, 18))
    long_ids = torch.randint(0, 96, (1, 160))

    for model in (_tiny_qwen3(), _tiny_llama()):
        with torch.inference_mode():
            ref_logits = model(input_ids=short_ids, use_cache=False).logits

        # 1. Exact parity when seq_len <= sink_tokens + exact_window
        with attach_monoid_fold(model, sink_tokens=4, exact_window=32, rung="floor") as cache:
            with torch.inference_mode():
                fold_logits = model(input_ids=short_ids, past_key_values=cache, use_cache=True).logits
            assert cache.get_layer(0).n_live_bins == 0
        diff = float((fold_logits - ref_logits).abs().max().item())
        assert diff < 1e-4, f"Pre-eviction HF parity failed for {type(model).__name__}: {diff}"

        # 2. Long-context flat W + O(log T) prefill + autoregressive generate()
        for rung in ("floor", "c3l-gated"):
            with attach_monoid_fold(
                model,
                sink_tokens=4,
                exact_window=16,
                rung=rung,
                value_corr=(rung == "c3l-gated"),
            ) as cache:
                gen = model.generate(
                    long_ids,
                    past_key_values=cache,
                    max_new_tokens=6,
                    do_sample=False,
                )
                assert gen.shape == (1, 166)
                stats = cache.memory_stats()
                assert stats["seq_len"] == 165  # last generated token isn't fed back into cache
                assert stats["conserved_mass"] == stats["seq_len"]
                assert stats["n_live_bins"] == (stats["evicted_tokens"]).bit_count()
                assert stats["n_live_entries"] <= 4 + 16 + 8
                assert stats["slot_compression_ratio"] > 5.0


def test_monoid_c3l_gated_laplace_and_value_correction() -> None:
    """C3-L 2nd-moment curvature adds exact positive Laplace correction on high-variance bins & supports partial RoPE."""
    torch.manual_seed(103)
    d_h = 16
    # Partial RoPE: only half the head dims rotate (rot_dim = 8 < 16 = head_dim)
    inv_freq_partial = 1.0 / (10000.0 ** (torch.arange(0, 8, 2, dtype=torch.float32) / 8.0))
    scaling = 1.0 / math.sqrt(d_h)

    # Construct a heterogeneous 4-token bin with opposing keys (+a, -a, +a, -a) -> mean_k == 0, var(k) == a^2 > 0
    a = torch.zeros(1, 1, 1, d_h)
    a[0, 0, 0, 8:] = 2.0  # pure NoPE coordinates so variance is exact even with partial RoPE
    k_het = torch.cat([a, -a, a, -a], dim=2)
    v_het = torch.cat([a, -a, a, -a], dim=2)  # correlated k-v so cov(k, v) > 0 for value_corr
    k_win = torch.zeros(1, 1, 2, d_h)
    v_win = torch.zeros(1, 1, 2, d_h)
    q_pre = torch.zeros(1, 1, 1, d_h)
    q_pre[0, 0, 0, 8:] = 1.5
    pos_q = torch.tensor([6.0])
    cos_q, sin_q = rope_cos_sin(inv_freq_partial, pos_q)
    q_lab = apply_rope(q_pre, cos_q.view(1, 1, 1, 8), sin_q.view(1, 1, 1, 8))

    outs = {}
    for rung, vcorr in (("floor", False), ("c3l", False), ("c3l-gated", True), ("c3l-full", False)):
        layer = MonoidFoldLayer(
            layer_idx=0,
            head_dim=d_h,
            config=MonoidFoldConfig(
                sink_tokens=0,
                exact_window=2,
                rung=rung,
                value_corr=vcorr,
                gate_mass_thresh=0.01,
            ),
            inv_freq=inv_freq_partial,
        )
        layer.append_tokens(torch.cat([k_het, k_win], dim=2), torch.cat([v_het, v_win], dim=2))
        assert layer.n_live_bins == 1 and layer.bins[0].mass == 4
        out = layer.attend_chunk(q_lab, q_pre, torch.zeros(1, 1, 1, d_h), torch.zeros(1, 1, 1, d_h), pos_q, scaling=scaling)
        assert torch.isfinite(out).all()
        outs[(rung, vcorr)] = out

    # On floor, mean_v == 0 so output is 0; with c3l-gated + value_corr, cov(k, v) * q produces strong aligned signal!
    assert float(outs[("floor", False)].abs().max().item()) < 1e-6
    assert float(outs[("c3l-gated", True)][0, 0, 0, 8:].mean().item()) > 0.5


def test_monoid_strict_unfold_refold_bit_exact_hash_and_auto_unfold_needle() -> None:
    """Strict monoid-inverse unfold/refold preserves SHA-256 bit-for-bit, and auto-unfold recovers buried needle."""
    torch.manual_seed(104)
    d_h = 32
    inv_freq = 1.0 / (10000.0 ** (torch.arange(0, d_h, 2, dtype=torch.float32) / d_h))
    scaling = 1.0 / math.sqrt(d_h)

    # 1. Bit-exact SHA-256 strict unfold -> refold round-trip
    strict_layer = MonoidFoldLayer(
        layer_idx=0,
        head_dim=d_h,
        config=MonoidFoldConfig(sink_tokens=2, exact_window=8, rung="c3l-gated", retain_evicted=True),
        inv_freq=inv_freq,
    )
    strict_layer.append_tokens(torch.randn(1, 2, 42, d_h), torch.randn(1, 2, 42, d_h))
    assert strict_layer.evicted_tokens == 32
    assert strict_layer.n_live_bins == 1 and strict_layer.bins[0].mass == 32

    h_before = strict_layer.folded_state_hash()
    added = strict_layer.unfold_retained_indices([3, 7, 15, 29], q_pos=42.0, strict=True)
    assert added == 4
    assert strict_layer.n_unfolded == 4
    assert strict_layer.bins[0].mass == 28
    assert strict_layer.conserved_mass == 42
    assert strict_layer.folded_state_hash() != h_before

    refolded = strict_layer.refold_all()
    assert refolded == 4
    assert strict_layer.n_unfolded == 0
    assert strict_layer.bins[0].mass == 32
    assert strict_layer.folded_state_hash() == h_before

    # 2. Hybrid flat + auto-unfold needle recovery vs pure lossy binary-counter summary
    n_tok = 42
    k_pre = 0.05 * torch.randn(1, 1, n_tok, d_h)
    v_stream = 0.05 * torch.randn(1, 1, n_tok, d_h)

    # Plant a single sharp needle at position 6 (evicted into a mass-32 summary bin -> 32x diluted in floor mode!)
    probe = MonoidFoldLayer(
        layer_idx=0,
        head_dim=d_h,
        config=MonoidFoldConfig(sink_tokens=2, exact_window=8, rung="floor"),
        inv_freq=inv_freq,
    )
    ir_idx = torch.nonzero(probe.ir_mask, as_tuple=False).squeeze(-1)
    needle_k = torch.zeros(d_h)
    needle_k[ir_idx[-2:]] = 6.0
    needle_v = torch.zeros(d_h)
    needle_v[0] = 12.0
    k_pre[0, 0, 6, :] = needle_k
    v_stream[0, 0, 6, :] = needle_v

    layer_flat = MonoidFoldLayer(
        layer_idx=0,
        head_dim=d_h,
        config=MonoidFoldConfig(sink_tokens=2, exact_window=8, rung="floor", retain_evicted=False),
        inv_freq=inv_freq,
    )
    layer_hybrid = MonoidFoldLayer(
        layer_idx=0,
        head_dim=d_h,
        config=MonoidFoldConfig(
            sink_tokens=2,
            exact_window=8,
            rung="floor",
            retain_evicted=True,
            auto_unfold_k=1,
            unfold_span=1,
        ),
        inv_freq=inv_freq,
    )
    layer_flat.append_tokens(k_pre, v_stream)
    layer_hybrid.append_tokens(k_pre, v_stream)

    q_pre = torch.zeros(1, 1, 1, d_h)
    q_pre[0, 0, 0, ir_idx[-2:]] = 6.0
    pos_q = torch.tensor([float(n_tok)])
    cos_q, sin_q = rope_cos_sin(inv_freq, pos_q)
    q_lab = apply_rope(q_pre, cos_q.view(1, 1, 1, d_h), sin_q.view(1, 1, 1, d_h))

    z = torch.zeros(1, 1, 1, d_h)
    out_flat = layer_flat.attend_chunk(q_lab, q_pre, z, z, pos_q, scaling=scaling).reshape(-1)
    out_hybrid = layer_hybrid.attend_chunk(q_lab, q_pre, z, z, pos_q, scaling=scaling).reshape(-1)

    assert layer_hybrid.n_unfolded >= 1
    assert layer_hybrid.conserved_mass == n_tok
    # Hybrid exact monoid-inverse unfold recovers full needle amplitude; pure lossy bin is heavily diluted
    assert float(out_hybrid[0].item()) > 10.0, f"Expected full needle amplitude > 10, got {out_hybrid[0].item()}"
    assert float(out_hybrid[0].item()) > 5.0 * float(out_flat[0].item())
    cos_hybrid = float(F.cosine_similarity(out_hybrid.unsqueeze(0), needle_v.unsqueeze(0)).item())
    assert cos_hybrid > 0.95
