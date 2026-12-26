"""Tests for audited zero-training optimizations: SplitUVFactoredLinear, mean-bias head fold, Casimir ASVD, RR-KV."""

from __future__ import annotations

import torch
import torch.nn as nn
from transformers import LlamaConfig, LlamaForCausalLM, Qwen3Config, Qwen3ForCausalLM

from coherence_llm import anatomy, optimize


def _tiny_qwen3() -> Qwen3ForCausalLM:
    torch.manual_seed(40)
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
    return Qwen3ForCausalLM(cfg).eval()


def _tiny_llama() -> LlamaForCausalLM:
    torch.manual_seed(41)
    cfg = LlamaConfig(
        vocab_size=128,
        hidden_size=64,
        intermediate_size=128,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        max_position_embeddings=256,
    )
    return LlamaForCausalLM(cfg).eval()


def test_split_uv_factored_linear_exact_full_rank_and_physical_reduction() -> None:
    torch.manual_seed(0)
    lin = nn.Linear(64, 64, bias=True)
    uv_idx = torch.arange(0, 32)
    ir_idx = torch.arange(32, 64)
    fact_full = optimize.SplitUVFactoredLinear(lin.weight, uv_idx, ir_idx, rank_uv=32, bias=lin.bias)
    x = torch.randn(2, 10, 64)
    err = float((fact_full(x) - lin(x)).abs().max().item())
    assert err < 1e-4

    # Live model conversion physically reduces parameters and keeps forward working
    for model in (_tiny_qwen3(), _tiny_llama()):
        rep = optimize.apply_split_uv_factoring(model, cut_ratio=0.30, block_size=16)
        assert rep.modules_replaced > 0
        assert rep.factored_params < rep.original_params
        assert rep.actual_reduction_frac > 0.15
        with torch.inference_mode():
            logits = model(input_ids=torch.randint(0, 128, (1, 24)), use_cache=False).logits
        assert logits.shape == (1, 24, 128)
        assert torch.isfinite(logits).all()


def test_fold_heads_mean_bias_reduces_damage_and_preserves_mean_write() -> None:
    model = _tiny_qwen3()
    ids = torch.randint(0, 128, (2, 32))
    report = anatomy.scan(model, ids, block_size=16)

    # Verify folding zeroes targeted head columns and installs exact non-zero bias on o_proj
    hf_rep = optimize.fold_heads_mean_bias(model, report, k_per_layer=1, strategy="rel_write_norm")
    assert len(hf_rep.heads_folded) == 2
    for li, hi in hf_rep.heads_folded:
        o_proj = model.model.layers[li].self_attn.o_proj
        w_view = o_proj.weight.view(64, 4, 16)
        assert float(w_view[:, hi, :].abs().max().item()) == 0.0
        assert o_proj.bias is not None
        assert float((o_proj.bias.detach().cpu() - report.mean_head_writes[li][hi]).abs().max().item()) < 1e-5  # type: ignore[index]

    with torch.inference_mode():
        logits = model(input_ids=ids, use_cache=False).logits
    assert torch.isfinite(logits).all()


def test_casimir_asvd_and_rr_kv() -> None:
    # Exactness at full rank
    torch.manual_seed(5)
    lin = nn.Linear(32, 32, bias=True)
    X = torch.randn(200, 32)
    S = (X.T @ X) / X.shape[0]
    fact = optimize.factor_linear_casimir(lin, S, rank=32)
    assert float((fact(X) - lin(X)).abs().max().item()) < 1e-3

    # Live model low-rank physical replacement
    model = _tiny_llama()
    ids = torch.randint(0, 128, (2, 24))
    rep = optimize.apply_casimir_asvd(model, ids, rank_o=16, rank_q=16)
    assert rep.modules_replaced == 4
    assert rep.factored_params < rep.original_params

    # M5 Random-Rotation KV orthogonality & round-trip
    R = optimize.random_orthogonal_matrix(32, seed=99)
    assert float((R.T @ R - torch.eye(32)).abs().max().item()) < 1e-5
    k = torch.randn(1, 2, 32, 32)
    v = torch.randn(1, 2, 32, 32)
    kq, vq = optimize.rotate_quantize_kv(k, v, k_bits=4, v_bits=4, rotation=R)
    assert float(torch.nn.functional.cosine_similarity(k.flatten(), kq.flatten(), dim=0).item()) > 0.98
    assert float(torch.nn.functional.cosine_similarity(v.flatten(), vq.flatten(), dim=0).item()) > 0.98
