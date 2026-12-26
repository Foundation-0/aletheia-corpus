"""Claim-verification tests for coherence_llm.heal (Zero-Backprop Tuning Fork & Top-K Chord-KL Micro-TX)."""

from __future__ import annotations

import torch
from transformers import LlamaConfig, LlamaForCausalLM, Qwen3Config, Qwen3ForCausalLM

from coherence_llm import anatomy, heal, optimize


def _tiny_qwen3(seed: int = 50) -> Qwen3ForCausalLM:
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


def _tiny_llama(seed: int = 51) -> LlamaForCausalLM:
    torch.manual_seed(seed)
    cfg = LlamaConfig(
        vocab_size=96,
        hidden_size=48,
        intermediate_size=96,
        num_hidden_layers=2,
        num_attention_heads=4,
        num_key_value_heads=2,
        max_position_embeddings=128,
    )
    return LlamaForCausalLM(cfg).eval()


def test_tuning_fork_zero_drift_on_pristine_model() -> None:
    """Theorem 3(c): undamaged model (R == 0) must yield strictly zero weight change."""
    torch.manual_seed(1)
    cal_ids = torch.randint(0, 96, (4, 20))
    for model in (_tiny_qwen3(), _tiny_llama()):
        pristine = heal.capture_pristine_targets(model, cal_ids, batch_size=2)
        orig_o = [l.self_attn.o_proj.weight.detach().clone() for l in model.model.layers]
        orig_d = [l.mlp.down_proj.weight.detach().clone() for l in model.model.layers]

        rep = heal.heal_closed_form_tuning_fork(model, cal_ids, pristine, ridge_alpha=0.05, batch_size=2)
        assert len(rep.layers_healed) == 2
        assert rep.mean_o_proj_err_before < 1e-5
        assert rep.mean_o_proj_err_after < 1e-5
        assert rep.mean_down_proj_err_before < 1e-5
        assert rep.mean_down_proj_err_after < 1e-5

        for li, layer in enumerate(model.model.layers):
            assert float((layer.self_attn.o_proj.weight - orig_o[li]).abs().max().item()) == 0.0
            assert float((layer.mlp.down_proj.weight - orig_d[li]).abs().max().item()) == 0.0


def test_tuning_fork_strict_descent_and_mask_preservation_on_live_hf() -> None:
    """Theorem 3(b),(d): Zero-backprop Tuning Fork strictly lowers reconstruction error & KL while keeping pruned cols 0."""
    torch.manual_seed(2)
    cal_ids = torch.randint(0, 96, (6, 24))
    val_ids = torch.randint(0, 96, (4, 24))

    for model in (_tiny_qwen3(seed=60), _tiny_llama(seed=61)):
        # Capture pristine targets & held-out Top-K chord before structural edits
        pristine = heal.capture_pristine_targets(model, cal_ids, batch_size=3)
        val_chord = heal.capture_top_k_chord(model, val_ids, top_k=32, batch_size=2)

        # Scan & structurally damage BOTH attention (head fold) and MLP (zeroed channels)
        anat = anatomy.scan(model, cal_ids, batch_size=3)
        optimize.fold_heads_mean_bias(model, anat, k_per_layer=1)
        _, mlp_masks = optimize.specialize_mlp_channels_opt_in(
            model,
            cal_ids,
            prune_frac=0.25,
            compact=False,
            batch_size=3,
            acknowledge_ood_tradeoff=True,
        )

        # Record strictly zeroed columns in o_proj and down_proj
        o_zero_masks = [l.self_attn.o_proj.weight.detach().abs().sum(dim=0) == 0.0 for l in model.model.layers]
        d_zero_masks = [~mlp_masks[(li, "down_proj")] for li in range(len(model.model.layers))]
        assert all(m.any() for m in o_zero_masks)
        assert all(m.any() for m in d_zero_masks)

        _, kl_damaged = heal.eval_ce_and_chord_kl(model, val_ids, val_chord, batch_size=2)
        assert kl_damaged is not None and kl_damaged > 1e-5

        rep = heal.heal_closed_form_tuning_fork(
            model,
            cal_ids,
            pristine,
            active_masks=mlp_masks,
            ridge_alpha=0.05,
            batch_size=3,
        )
        assert rep.mean_o_proj_err_after < rep.mean_o_proj_err_before
        assert rep.mean_down_proj_err_after < rep.mean_down_proj_err_before

        # Pruned columns must remain strictly zero after repair
        for li, layer in enumerate(model.model.layers):
            assert float(layer.self_attn.o_proj.weight[:, o_zero_masks[li]].abs().max().item()) == 0.0
            assert float(layer.mlp.down_proj.weight[:, d_zero_masks[li]].abs().max().item()) == 0.0

        _, kl_healed = heal.eval_ce_and_chord_kl(model, val_ids, val_chord, batch_size=2)
        assert kl_healed is not None and kl_healed < kl_damaged


def test_chord_kl_zero_drift_monotonic_healing_and_rollback() -> None:
    """Theorem 5 + Gate 4 transactional safety: zero drift on pristine, strict improvement on damaged, rollback on huge LR."""
    torch.manual_seed(3)
    train_ids = torch.randint(0, 96, (6, 20))
    val_ids = torch.randint(0, 96, (4, 20))

    model = _tiny_qwen3(seed=70)
    train_chord = heal.capture_top_k_chord(model, train_ids, top_k=32, batch_size=3)
    val_chord = heal.capture_top_k_chord(model, val_ids, top_k=32, batch_size=2)

    # 1. Exact zero-drift equilibrium on undamaged model
    _, kl_pristine = heal.eval_ce_and_chord_kl(model, val_ids, val_chord, batch_size=2)
    assert kl_pristine is not None and kl_pristine < 1e-6

    # 2. Damage model via head folding, verify pruned columns stay 0 and val KL strictly drops
    anat = anatomy.scan(model, train_ids, batch_size=3)
    optimize.fold_heads_mean_bias(model, anat, k_per_layer=1)
    o_zero_masks = [l.self_attn.o_proj.weight.detach().abs().sum(dim=0) == 0.0 for l in model.model.layers]

    rep_good = heal.heal_chord_kl_microtx(
        model,
        train_ids,
        val_ids,
        train_chord,
        val_chord,
        n_steps=8,
        lr=3e-3,
        batch_size=3,
        val_every=4,
    )
    assert rep_good.final_val_kl < rep_good.initial_val_kl
    for li, layer in enumerate(model.model.layers):
        assert float(layer.self_attn.o_proj.weight[:, o_zero_masks[li]].abs().max().item()) == 0.0

    # 3. Intentionally destabilizing LR must trigger rollback + LR halving without regressing val KL
    rep_bad_lr = heal.heal_chord_kl_microtx(
        model,
        train_ids,
        val_ids,
        train_chord,
        val_chord,
        n_steps=6,
        lr=5.0,
        batch_size=3,
        val_every=1,
    )
    assert rep_bad_lr.rollbacks >= 1
    assert rep_bad_lr.final_lr < 5.0
    assert rep_bad_lr.final_val_kl <= rep_bad_lr.initial_val_kl + 1e-6
