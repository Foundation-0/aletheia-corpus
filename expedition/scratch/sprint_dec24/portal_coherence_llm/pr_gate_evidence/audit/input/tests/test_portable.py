"""Tests for Gate 18 Platonic Portable Memory (OutOfSampleCRTChart, CrossModelAligner, PortableVault)."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import pytest
import torch
from transformers import Qwen3Config, Qwen3ForCausalLM

from coherence_llm.memory import FoldKVConfig, attach_fold_memory
from coherence_llm.portable import (
    CrossModelAligner,
    OutOfSampleCRTChart,
    PortableVault,
    eval_retrieval_metrics,
    fit_procrustes_so,
    fit_ridge_affine,
    r2_score_matrix,
)


def test_procrustes_so_and_cross_model_aligner_exact_isometry(tmp_path: Path) -> None:
    rng = np.random.default_rng(123)
    X_src = rng.standard_normal((220, 96))
    # Random orthogonal transform into a different ambient dimension (96 -> 128)
    Q_embed, _ = np.linalg.qr(rng.standard_normal((128, 96)))
    X_dst = X_src @ Q_embed.T + 0.01 * rng.standard_normal((220, 128))

    aligner = CrossModelAligner.fit(
        X_src[:140],
        X_dst[:140],
        dim=48,
        whiten_alpha=0.5,
        src_name="model-A",
        dst_name="model-B",
    )
    # Determinant of SO(D) rotation must be +1
    assert abs(float(np.linalg.det(aligner.rotation_src_to_dst)) - 1.0) < 1e-6
    # Orthogonality R^T R = I
    err_orth = float(np.abs(aligner.rotation_src_to_dst.T @ aligner.rotation_src_to_dst - np.eye(48)).max())
    assert err_orth < 1e-6

    ev = aligner.evaluate(X_src[140:], X_dst[140:])
    assert ev["top1"] == 1.0
    assert ev["top4"] == 1.0
    assert ev["mrr"] == 1.0

    # Round-trip serialization
    p = aligner.save(tmp_path / "aligner.npz")
    reloaded = CrossModelAligner.load(p)
    ev2 = reloaded.evaluate(X_src[140:], X_dst[140:])
    assert ev2["top1"] == 1.0


def test_portable_vault_from_fold_cache_sha256_and_tamper_rejection(tmp_path: Path) -> None:
    torch.manual_seed(30)
    cfg = Qwen3Config(
        vocab_size=128,
        hidden_size=64,
        intermediate_size=128,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=16,
        max_position_embeddings=256,
    )
    model = Qwen3ForCausalLM(cfg).eval()
    prompt = torch.randint(0, 128, (1, 140))

    with attach_fold_memory(model, FoldKVConfig(block_size=8, sink_tokens=4, window_size=24, k_unfold=4)) as cache:
        with torch.inference_mode():
            model(input_ids=prompt, past_key_values=cache, use_cache=True)
        vault = PortableVault.from_cache(cache, source_model="tiny-qwen3")

    assert vault.verify_integrity()
    assert 0 in vault.layer_arrays and 1 in vault.layer_arrays
    N_b, d_feat = vault.layer_arrays[0].shape
    assert N_b >= 12 and d_feat == 32  # n_kv(2) * head_dim(16)

    # Save & reload cleanly
    vp = vault.save(tmp_path / "vault.npz")
    loaded = PortableVault.load(vp, verify=True)
    assert loaded.sha256 == vault.sha256
    assert np.allclose(loaded.layer_arrays[0], vault.layer_arrays[0])

    # Tamper with stored weights on disk -> fail-closed SHA-256 rejection!
    z = dict(np.load(vp, allow_pickle=False))
    tampered_arr = z["layer_0"].copy()
    tampered_arr[0, 0] += 1.0
    z["layer_0"] = tampered_arr
    bad_p = tmp_path / "vault_tampered.npz"
    np.savez(bad_p, **z)
    with pytest.raises(ValueError, match="SHA-256 integrity check FAILED"):
        PortableVault.load(bad_p, verify=True)


def test_portable_vault_cross_model_transport_and_mla_latents() -> None:
    rng = np.random.default_rng(77)
    X_src = rng.standard_normal((120, 48)).astype(np.float32)
    Q, _ = np.linalg.qr(rng.standard_normal((48, 48)))
    if np.linalg.det(Q) < 0:
        Q[:, -1] *= -1
    X_dst = (X_src @ Q).astype(np.float32)

    # Gate 18A: Cross-model IR centroid vault transfer + retrieval
    aligner = CrossModelAligner.fit(X_src[:80], X_dst[:80], dim=32, src_name="A", dst_name="B")
    vault_src = PortableVault.from_latents({0: X_src[80:]}, source_model="A")
    vault_dst = vault_src.transport_with_aligner(aligner, layer_idx=0)
    q_dst = aligner.project_dst(X_dst[80:])
    idx, scores = vault_dst.retrieve(q_dst, layer_idx=0, top_k=4)
    assert idx.shape == (40, 4)
    assert float(np.mean(idx[:, 0] == np.arange(40))) == 1.0

    # Gate 18B: Same-family Base -> Chat MLA latent SO(D) + Ridge transport
    R_so = fit_procrustes_so(X_dst[:80], X_src[:80])
    vault_mla = vault_src.transport_with_matrix({0: R_so}, target_model="B-chat")
    assert r2_score_matrix(X_dst[80:], vault_mla.layer_arrays[0]) > 0.999

    W, b = fit_ridge_affine(X_dst[:80], X_src[:80], alpha=1e-4)
    vault_ridge = vault_src.transport_with_matrix({0: W}, biases_by_layer={0: b}, target_model="B-chat")
    assert r2_score_matrix(X_dst[80:], vault_ridge.layer_arrays[0]) > 0.999
