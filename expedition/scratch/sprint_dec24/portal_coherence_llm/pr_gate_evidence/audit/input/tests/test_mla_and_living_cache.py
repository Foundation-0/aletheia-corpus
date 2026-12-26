"""Tests for DeepSeek MLA absorbed-latent virtual memory (MLAFoldLayer) and LivingCache SHA-256 persistence."""

from __future__ import annotations

import math
from pathlib import Path

import pytest
import torch
import torch.nn.functional as F
from transformers import Qwen3Config, Qwen3ForCausalLM

from coherence_llm.memory import (
    FoldKVConfig,
    LivingCache,
    MLAFoldConfig,
    MLAFoldLayer,
    apply_rope,
    attach_fold_memory,
    rope_cos_sin,
)
from coherence_llm.portable import PortableVault


def test_mla_absorbed_exact_parity_against_expanded_dense_attention() -> None:
    """Lossless MLAFoldLayer (cold_bits=None, k_unfold=all) must match dense expanded MLA attention to <1e-4."""
    torch.manual_seed(21)
    B, n_h, L = 1, 4, 28
    kv_lora, d_nope, d_pe, d_v = 16, 12, 8, 12
    scaling = 1.0 / math.sqrt(d_nope + d_pe)

    inv_freq = 1.0 / (10000.0 ** (torch.arange(0, d_pe, 2, dtype=torch.float32) / d_pe))
    pos = torch.arange(0, L, dtype=torch.float32)
    cos, sin = rope_cos_sin(inv_freq, pos)  # [L, d_pe]

    c_kv = torch.randn(B, L, kv_lora)
    k_pe_pre = torch.randn(B, L, d_pe)
    k_pe_lab = apply_rope(k_pe_pre.unsqueeze(1), cos.view(1, 1, L, d_pe), sin.view(1, 1, L, d_pe)).squeeze(1)

    q_nope = torch.randn(B, n_h, L, d_nope)
    q_pe_pre = torch.randn(B, n_h, L, d_pe)
    q_pe_lab = apply_rope(q_pe_pre, cos.view(1, 1, L, d_pe), sin.view(1, 1, L, d_pe))

    W_uk = torch.randn(n_h, d_nope, kv_lora) * 0.2
    W_uv = torch.randn(n_h, d_v, kv_lora) * 0.2

    # Reference: explicitly expand K_nope and V per head, run full causal attention on the last token
    k_nope_exp = torch.einsum("blc,hdc->bhld", c_kv, W_uk)         # [B, n_h, L, d_nope]
    v_exp = torch.einsum("blc,hvc->bhlv", c_kv, W_uv)              # [B, n_h, L, d_v]
    k_pe_exp = k_pe_lab.unsqueeze(1).expand(B, n_h, L, d_pe)
    k_full = torch.cat([k_nope_exp, k_pe_exp], dim=-1)             # [B, n_h, L, d_nope + d_pe]
    q_last = torch.cat([q_nope[:, :, -1:, :], q_pe_lab[:, :, -1:, :]], dim=-1)
    scores_ref = torch.matmul(q_last, k_full.transpose(-2, -1)) * scaling
    out_ref = torch.matmul(F.softmax(scores_ref, dim=-1), v_exp)   # [B, n_h, 1, d_v]

    # MLAFoldLayer with block_size=4, sink=2, window=8 -> archives multiple cold blocks!
    mla = MLAFoldLayer(
        layer_idx=0,
        kv_lora_rank=kv_lora,
        qk_rope_head_dim=d_pe,
        inv_freq=inv_freq,
        config=MLAFoldConfig(block_size=4, sink_tokens=2, window_size=8, k_unfold=99, cold_bits=None),
    )
    # Stream in chunks to exercise archiving across steps
    for s0 in range(0, L, 7):
        s1 = min(L, s0 + 7)
        mla.append_latents(c_kv[:, s0:s1], k_pe_lab[:, s0:s1], k_pe_pre[:, s0:s1], positions=pos[s0:s1])

    assert mla.num_archived_blocks >= 4
    out_mla = mla.absorbed_attention(
        q_nope[:, :, -1:, :],
        q_pe_lab[:, :, -1:, :],
        W_uk,
        W_uv,
        scaling=scaling,
    )
    max_diff = float((out_mla - out_ref).abs().max().item())
    assert max_diff < 1e-4, f"Absorbed MLA parity error {max_diff} >= 1e-4"


def test_mla_3bit_cold_clean_radar_and_vault_export(tmp_path: Path) -> None:
    """3-bit KIVI MLA cold archive enforces zero UV leak on centroids and exports directly to PortableVault."""
    torch.manual_seed(22)
    kv_lora, d_pe = 16, 16
    inv_freq = 1.0 / (10000.0 ** (torch.arange(0, d_pe, 2, dtype=torch.float32) / d_pe))
    mla = MLAFoldLayer(
        layer_idx=0,
        kv_lora_rank=kv_lora,
        qk_rope_head_dim=d_pe,
        inv_freq=inv_freq,
        config=MLAFoldConfig(block_size=8, sink_tokens=2, window_size=8, k_unfold=2, cold_bits=3),
    )
    # Confirm some RoPE dims are UV (masked out) while all kv_lora dims are IR
    assert mla.ir_mask[:kv_lora].all()
    assert (~mla.ir_mask[kv_lora:]).any()

    L = 34
    pos = torch.arange(0, L, dtype=torch.float32)
    cos, sin = rope_cos_sin(inv_freq, pos)
    c_kv = torch.randn(1, L, kv_lora)
    k_pe_pre = torch.randn(1, L, d_pe)
    k_pe_lab = apply_rope(k_pe_pre.unsqueeze(1), cos.view(1, 1, L, d_pe), sin.view(1, 1, L, d_pe)).squeeze(1)
    mla.append_latents(c_kv, k_pe_lab, k_pe_pre, positions=pos)

    assert mla.num_archived_blocks == 3
    uv_mask = ~mla.ir_mask
    for c_lab, c_pre in zip(mla.radar_centroids_lab, mla.radar_centroids_pre):
        assert float(c_lab[..., uv_mask].abs().max().item()) == 0.0
        assert float(c_pre[..., uv_mask].abs().max().item()) == 0.0

    # Export archived latents directly into a fail-closed PortableVault
    latents = mla.export_archived_latents()
    assert latents.shape == (24, kv_lora)
    vault = PortableVault.from_latents({0: latents.numpy()}, metadata={"source": "mla_layer0"})
    vpath = vault.save(tmp_path / "mla.vault")
    reloaded = PortableVault.load(vpath)
    assert reloaded.layer_arrays[0].shape == (24, kv_lora)


def test_living_cache_exact_resume_and_tamper_rejection(tmp_path: Path) -> None:
    """LivingCache persists full FoldKVCache (including 3-bit cold archive) for bit-exact resume & rejects tampering."""
    torch.manual_seed(23)
    cfg = Qwen3Config(
        vocab_size=96,
        hidden_size=48,
        intermediate_size=96,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=12,
        max_position_embeddings=128,
    )
    model = Qwen3ForCausalLM(cfg).eval()
    prompt = torch.randint(0, 96, (1, 30))
    next_tok = torch.randint(0, 96, (1, 1))

    fcfg = FoldKVConfig(block_size=4, sink_tokens=2, window_size=8, k_unfold=2, cold_bits=3)

    # Session 1: prefill prompt -> cold blocks archived -> save LivingCache
    with attach_fold_memory(model, config=fcfg) as cache:
        with torch.inference_mode():
            model(input_ids=prompt, past_key_values=cache, use_cache=True)
        assert cache.get_layer(0).num_archived_blocks >= 4
        saved_path, digest = LivingCache.save(cache, tmp_path / "session1.lcache", metadata={"tag": "test"})
        assert len(digest) == 64

        # Reference continuation in Session 1
        with torch.inference_mode():
            logits_sess1 = model(input_ids=next_tok, past_key_values=cache, use_cache=True).logits

    # Session 2: reload cache from disk (zero re-prefill!) and run the exact same next token
    reloaded = LivingCache.load(saved_path)
    assert reloaded.get_seq_length() == 30
    assert reloaded.get_layer(0).num_archived_blocks >= 4

    with attach_fold_memory(model, cache=reloaded):
        with torch.inference_mode():
            logits_sess2 = model(input_ids=next_tok, past_key_values=reloaded, use_cache=True).logits

    diff = float((logits_sess1 - logits_sess2).abs().max().item())
    assert diff < 1e-5, f"LivingCache resumed logits differed by {diff}"

    # Fail-closed tamper rejection: flip one byte in the persisted blob
    raw = bytearray(saved_path.read_bytes())
    raw[-1] ^= 0xFF
    saved_path.write_bytes(bytes(raw))
    with pytest.raises(ValueError, match="SHA-256"):
        LivingCache.load(saved_path, verify=True)
