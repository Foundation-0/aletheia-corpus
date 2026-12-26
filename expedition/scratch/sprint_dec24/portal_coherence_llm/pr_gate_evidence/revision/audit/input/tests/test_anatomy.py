"""End-to-end tests for Lohe Dynamical Anatomy across Llama, Qwen3 (QK-Norm), and GPT-2."""

from __future__ import annotations

from pathlib import Path
import torch
from transformers import (
    GPT2Config,
    GPT2LMHeadModel,
    LlamaConfig,
    LlamaForCausalLM,
    Qwen3Config,
    Qwen3ForCausalLM,
)

from coherence_llm import anatomy, inspect_config, inspect_model


def _tiny_llama() -> LlamaForCausalLM:
    torch.manual_seed(10)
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


def _tiny_qwen3() -> Qwen3ForCausalLM:
    torch.manual_seed(11)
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


def _tiny_gpt2() -> GPT2LMHeadModel:
    torch.manual_seed(12)
    cfg = GPT2Config(
        vocab_size=128,
        n_embd=64,
        n_inner=128,
        n_layer=2,
        n_head=4,
        n_positions=128,
    )
    return GPT2LMHeadModel(cfg).eval()


def test_model_adapter_detects_architecture_and_radar_policy() -> None:
    llama = _tiny_llama()
    qwen3 = _tiny_qwen3()
    gpt2 = _tiny_gpt2()

    s_llama = inspect_model(llama, block_size=32)
    assert s_llama.has_rope and not s_llama.has_qk_norm
    assert s_llama.recommended_radar == "content_ir_box"
    assert s_llama.ir_dim_count + s_llama.uv_dim_count == s_llama.head_dim

    s_qwen3 = inspect_model(qwen3, block_size=32)
    assert s_qwen3.has_rope and s_qwen3.has_qk_norm
    assert s_qwen3.recommended_radar == "ir_centroid_clean"

    s_gpt2 = inspect_model(gpt2, block_size=32)
    assert not s_gpt2.has_rope
    assert s_gpt2.ir_dim_count == s_gpt2.head_dim

    # Config-only inspection + virtual memory projections
    cfg_spec = inspect_config(qwen3.config, block_size=32)
    proj = cfg_spec.project_virtual_memory_stats(16384, k_unfold=8, cold_bits=3)
    assert proj["hot_vram_compression_ratio"] > 10.0
    assert proj["whole_cache_compression_ratio"] > 3.0


def test_lohe_anatomy_scan_llama_qwen3_gpt2_and_json_roundtrip(tmp_path: Path) -> None:
    ids = torch.randint(0, 128, (2, 32))
    for model in (_tiny_llama(), _tiny_qwen3(), _tiny_gpt2()):
        rep = anatomy.scan(model, ids, block_size=16)
        assert rep.num_tokens == 64
        assert len(rep.heads) == rep.spec.num_layers * rep.spec.num_attention_heads
        assert len(rep.layers) == rep.spec.num_layers
        assert rep.mean_head_writes is not None
        assert rep.mean_head_writes[0].shape == (rep.spec.num_attention_heads, rep.spec.hidden_size)

        # All primary audited metrics must be finite and nonnegative
        for h in rep.heads:
            assert h.rel_write_norm >= 0.0
            assert h.dtheta >= 0.0
            assert 0.0 <= h.radial_energy_frac <= 1.0001
        for l in rep.layers:
            assert l.mean_residual_norm > 0.0
            assert l.residual_pr >= 1.0
            assert abs((l.tangent_energy_share + l.radial_energy_share) - 1.0) < 1e-4

        ranked = rep.rank_heads("rel_write_norm", ascending=True)
        assert ranked[0].rel_write_norm <= ranked[-1].rel_write_norm

        p = rep.to_json(tmp_path / f"{rep.spec.model_type}.json")
        reloaded = anatomy.LoheAnatomyReport.from_json(p)
        assert len(reloaded.heads) == len(rep.heads)
        assert reloaded.summary()["model_type"] == rep.spec.model_type
