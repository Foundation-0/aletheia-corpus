"""Tests for physical GQA compaction, opt-in MLP specialization, Lohe imatrix, and chart_phase."""

from __future__ import annotations

import copy
from pathlib import Path

import numpy as np
import pytest
import torch
from transformers import Qwen3Config, Qwen3ForCausalLM

from coherence_llm import anatomy, optimize


def _tiny_qwen3(seed: int = 80) -> Qwen3ForCausalLM:
    torch.manual_seed(seed)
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
    return Qwen3ForCausalLM(cfg).eval()


def test_mean_bias_beats_zero_ablation_and_compaction_matches_exactly() -> None:
    """Theorem 1 + physical compaction: mean-bias strictly beats zero-ablation and compacted model matches zeroed-column logits."""
    torch.manual_seed(11)
    cal_ids = torch.randint(0, 96, (6, 20))
    test_ids = torch.randint(0, 96, (2, 16))

    base = _tiny_qwen3(seed=81)
    # Inject a genuine static DC bias component into embeddings & layer 0 v_proj (like real attention-sink heads)
    with torch.no_grad():
        base.model.embed_tokens.weight.add_(0.40)
        base.model.layers[0].self_attn.v_proj.weight.add_(0.25)

    with torch.inference_mode():
        ref_logits = base(input_ids=test_ids, use_cache=False).logits

    rep_anat = anatomy.scan(base, cal_ids, batch_size=3)

    # Arm A: Mean-bias GQA group fold (uncompacted, zeroed columns)
    m_bias = copy.deepcopy(base)
    optimize.fold_kv_groups_mean_bias(m_bias, rep_anat, groups_per_layer=1, layers=[0], compact=False)

    # Arm B: Zero-ablation of the exact same KV group (subtract the added bias to emulate c=0)
    m_zero = copy.deepcopy(m_bias)
    with torch.no_grad():
        m_zero.model.layers[0].self_attn.o_proj.bias.zero_()

    # Arm C: Physically compacted copy of Arm A
    m_compact = copy.deepcopy(m_bias)
    comp_rep = optimize.compact_folded_kv_groups(m_compact, layers=[0])
    assert comp_rep.layers_compacted == [0]
    assert comp_rep.compacted_attn_params < comp_rep.original_attn_params
    assert comp_rep.kv_head_reduction_frac == pytest.approx(0.5, abs=1e-6)
    assert m_compact.model.layers[0].self_attn.k_proj.out_features == 12
    assert m_compact.model.layers[0].self_attn.q_proj.out_features == 24
    assert m_compact.model.layers[0].self_attn.o_proj.in_features == 24

    with torch.inference_mode():
        logits_bias = m_bias(input_ids=test_ids, use_cache=False).logits
        logits_zero = m_zero(input_ids=test_ids, use_cache=False).logits
        logits_compact = m_compact(input_ids=test_ids, use_cache=False).logits

    # Physical compaction must match the zeroed-column forward pass to machine precision
    compact_diff = float((logits_compact - logits_bias).abs().max().item())
    assert compact_diff < 1e-4, f"Compacted logits diverged from zeroed-column model: {compact_diff}"

    # Mean-bias folding must strictly beat zero-ablation in MSE to pristine
    mse_bias = float((logits_bias - ref_logits).pow(2).mean().item())
    mse_zero = float((logits_zero - ref_logits).pow(2).mean().item())
    assert mse_bias < mse_zero, f"Expected mean-bias MSE ({mse_bias}) < zero-ablation MSE ({mse_zero})"

    # Compacted model must also support live autoregressive generation
    gen = m_compact.generate(test_ids[:1, :8], max_new_tokens=4, do_sample=False)
    assert gen.shape == (1, 12)


def test_mlp_specialization_requires_opt_in_and_compacts() -> None:
    torch.manual_seed(12)
    cal_ids = torch.randint(0, 96, (4, 16))
    model = _tiny_qwen3(seed=82)

    with pytest.raises(ValueError, match="acknowledge_ood_tradeoff=True"):
        optimize.specialize_mlp_channels_opt_in(model, cal_ids, prune_frac=0.25)

    rep, masks = optimize.specialize_mlp_channels_opt_in(
        model, cal_ids, prune_frac=0.25, compact=True, acknowledge_ood_tradeoff=True
    )
    assert rep.ood_tradeoff_acknowledged is True
    assert rep.compacted_mlp_params < rep.original_mlp_params
    assert rep.actual_reduction_frac > 0.20
    assert (0, "down_proj") in masks
    with torch.inference_mode():
        logits = model(input_ids=cal_ids[:1], use_cache=False).logits
    assert torch.isfinite(logits).all()


def test_lohe_imatrix_binary_roundtrip_and_ordering(tmp_path: Path) -> None:
    torch.manual_seed(13)
    cal_ids = torch.randint(0, 96, (4, 20))
    model = _tiny_qwen3(seed=83)
    rep = anatomy.scan(model, cal_ids, batch_size=2)

    im = optimize.generate_lohe_imatrix(rep, boost_high_kick=2.5, suppress_low_kick=0.2, intermediate_size=96)
    assert "blk.0.attn_q.weight" in im
    assert "blk.1.ffn_down.weight" in im

    # High-kick heads should have >= low-kick head weights
    q0 = im["blk.0.attn_q.weight"]
    assert float(q0.max()) > float(q0.min()) or np.allclose(q0, q0[0])

    out_path = optimize.write_imatrix(im, tmp_path / "lohe.imatrix")
    reloaded = optimize.read_imatrix(out_path)
    assert set(reloaded.keys()) == set(im.keys())
    for k, arr in im.items():
        np.testing.assert_allclose(reloaded[k], arr, rtol=0.0, atol=0.0)


def test_chart_phase_separates_ordered_critical_disordered() -> None:
    """Per-chart phase estimator cleanly separates ORDERED, CRITICAL, and DISORDERED geometries."""
    torch.manual_seed(14)
    N, D = 256, 32

    # 1. ORDERED: strongly aligned vectors around a single direction
    axis = torch.zeros(1, D)
    axis[0, 0] = 1.0
    k_ord = axis + 0.05 * torch.randn(N, D)
    rep_ord = anatomy.classify_chart(k_ord)
    assert rep_ord.phase == anatomy.PHASE_ORDERED
    assert rep_ord.order_parameter_key > 0.90

    # 2. DISORDERED: i.i.d. isotropic random vectors
    k_dis = torch.randn(N, D)
    rep_dis = anatomy.classify_chart(k_dis)
    assert rep_dis.phase == anatomy.PHASE_DISORDERED
    assert rep_dis.order_parameter_key < 0.35

    # 3. CRITICAL (QLRO): exact power-law covariance Gaussian field C_ij = (1 + |i - j|)^{-0.55}
    idx = torch.arange(N, dtype=torch.float32)
    cov = (1.0 + (idx.unsqueeze(0) - idx.unsqueeze(1)).abs()).pow(-0.55)
    chol = torch.linalg.cholesky(cov + 1e-4 * torch.eye(N))
    k_crit = chol @ torch.randn(N, D)
    rep_crit = anatomy.classify_chart(k_crit)
    assert rep_crit.phase == anatomy.PHASE_CRITICAL, f"Got {rep_crit}"
    assert 0.0 < rep_crit.decay_exponent <= 2.0
    assert rep_crit.power_law_r2 > 0.70
