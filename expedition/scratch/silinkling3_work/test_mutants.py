#!/usr/bin/env python3
"""Mutation-kill and invariant tests for SilInkling-3.0 compound pipeline."""
from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

import torch
from safetensors.torch import save_file


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"MUTANT TEST FAILED: {msg}")


def run_all_mutant_tests(src_dir: Path) -> dict[str, str]:
    sys.path.insert(0, str(src_dir))
    import modeling_siliquant_inkling2 as mod
    import run_silinkling3_compound as har

    results: dict[str, str] = {}

    # M1: Hysteresis & dwell theorem mutant kill
    osc_chunks = []
    for i in range(60):
        osc_chunks.append("Wait let me re-check again. " if (i % 2 == 0) else "Step alpha beta gamma delta. ")
    c_hyst = mod.SchmittPACController(
        theta_low=0.20, theta_high=0.35, ema_alpha=0.50, delta_max=0.40,
        r=4, dwell_required=3, min_chunks=500, hysteresis=True,
    )
    c_flat = mod.SchmittPACController(
        theta_low=0.20, theta_high=0.35, ema_alpha=0.50, delta_max=0.40,
        r=4, dwell_required=3, min_chunks=500, hysteresis=False,
    )
    for ch in osc_chunks:
        c_hyst.step(ch)
        c_flat.step(ch)
    _require(c_hyst.summary()["dwell_violations"] == 0, "M1: hysteresis had dwell violation")
    _require(
        c_hyst.summary()["state_flips"] <= c_flat.summary()["state_flips"],
        f"M1: hysteresis flipped more than flat ({c_hyst.summary()['state_flips']} > {c_flat.summary()['state_flips']})",
    )
    results["M1_hysteresis_dwell"] = "KILLED_OK"

    # M2: Clean stream zero false positive kill
    c_clean = mod.SchmittPACController(**mod.DEFAULT_SCHMITT_PAC_CONFIG)
    for i in range(220):
        c_clean.step(f"Step {i} computes distinct value {i * 17 + 3} cleanly. ")
    _require(not c_clean.latched_cutoff, "M2: clean stream triggered false positive cutoff")
    results["M2_clean_zero_fpr"] = "KILLED_OK"

    # M3: REM U_T orthogonality mutant kill (raw random subspace must fail zero-drift check)
    g = torch.Generator(device="cpu")
    g.manual_seed(77)
    x_cal = torch.randn((256, 192), generator=g, dtype=torch.float32)
    x_cal[:, :16] *= 8.0
    h_syn = (x_cal.t() @ x_cal) / 256.0
    u_t, _ = har.compute_fast_protected_subspace(h_syn, rank=32, seed_int=11)
    x_dr = torch.randn((256, 192), generator=g, dtype=torch.float32)
    rem = har.compute_fast_rem_subspace_from_activations(x_dr, u_t, h_syn, max_k=32, null_seed=22)
    w = torch.randn((64, 192), generator=g, dtype=torch.float32)
    w_rem = har.apply_rem_contraction_matrix(w, rem["v_rem"], eps=0.5, k=32)
    w_raw = har.apply_rem_contraction_matrix(w, rem["v_rand_raw"], eps=0.5, k=32)
    drift_rem = float(((w - w_rem) @ u_t).abs().max().item())
    drift_raw = float(((w - w_raw) @ u_t).abs().max().item())
    _require(drift_rem < 1e-4, f"M3: REM drift too high: {drift_rem}")
    _require(drift_raw > 1e-1, f"M3: raw null mutant failed to violate U_T orthogonality: {drift_raw}")
    results["M3_rem_ut_orthogonality"] = "KILLED_OK"

    # M4: Shard splicer shape/dtype mismatch mutant kill
    with tempfile.TemporaryDirectory() as td:
        p_dir = Path(td) / "parent"
        e_dir = Path(td) / "export"
        p_dir.mkdir()
        save_file({"k1": torch.ones((4, 4), dtype=torch.bfloat16)}, str(p_dir / "s1.safetensors"), metadata={"format": "pt"})
        (p_dir / "model.safetensors.index.json").write_text(
            json.dumps({"weight_map": {"k1": "s1.safetensors"}}), encoding="utf-8"
        )
        (p_dir / "config.json").write_text(json.dumps({"model_type": "siliquant_inkling2"}), encoding="utf-8")
        caught = False
        try:
            har.splice_checkpoint_shards(p_dir, e_dir, {"k1": torch.ones((4, 4), dtype=torch.float32)})
        except RuntimeError:
            caught = True
        _require(caught, "M4: dtype mismatch mutant was not rejected by shard splicer")
    results["M4_splicer_dtype_guard"] = "KILLED_OK"

    # M5: Release gate fail-closed mutants (null tie, KLD overshoot, clean FPR, dwell violation, accuracy drop)
    v2_kld = {"wt2_kld": 0.0}
    v2_dr = {"dream_amp_l23_over_l0": 6.20}
    v2_c = {"n_correct": 8}
    v2_t8 = {"n_correct": 1}
    v2_20 = {"n_correct": 18, "clean_correct": 4, "n_stalled": 3, "total_gen_tokens": 12000, "clean_false_cutoffs": 0, "total_dwell_violations": 0}
    spac_20 = {"n_correct": 19, "clean_correct": 4, "n_stalled": 1, "total_gen_tokens": 10000, "clean_false_cutoffs": 0, "total_dwell_violations": 0}

    # M5a: REM tied with null must drop REM
    g_tie = har.evaluate_release_gates(
        v2_kld_ppl=v2_kld, v2_dream=v2_dr, v2_concise=v2_c, v2_trap8=v2_t8, v2_20p=v2_20, v2_spac_20p=spac_20,
        rem_kld_ppl={"wt2_kld": 0.002}, rem_dream={"dream_amp_l23_over_l0": 6.15}, rem_concise=v2_c, rem_trap8={"n_correct": 2},
        rem_20p=v2_20, v3_compound_20p=spac_20,
        null_orth_kld_ppl={"wt2_kld": 0.002}, null_orth_dream={"dream_amp_l23_over_l0": 6.14}, null_orth_concise=v2_c, null_orth_trap8={"n_correct": 2},
        null_orth_20p=v2_20, eps_star=0.5,
    )
    _require(not g_tie["gate_a_keep_loop_rem"], "M5a: REM beating neither null dream nor null trap8 must be dropped")
    _require(g_tie["gate_b_ship_go"] and g_tie["shipped_eps"] == 0.0, "M5a: should fall back cleanly to Schmitt-PAC only")

    # M5b: Dwell violation forces NO-GO
    g_dw = har.evaluate_release_gates(
        v2_kld_ppl=v2_kld, v2_dream=v2_dr, v2_concise=v2_c, v2_trap8=v2_t8, v2_20p=v2_20,
        v2_spac_20p={**spac_20, "total_dwell_violations": 1},
        rem_kld_ppl={"wt2_kld": 0.05}, rem_dream=v2_dr, rem_concise=v2_c, rem_trap8=v2_t8,
        rem_20p=v2_20, v3_compound_20p={**spac_20, "total_dwell_violations": 1},
        null_orth_kld_ppl=v2_kld, null_orth_dream=v2_dr, null_orth_concise=v2_c, null_orth_trap8=v2_t8,
        null_orth_20p=v2_20, eps_star=0.5,
    )
    _require(not g_dw["gate_b_ship_go"], "M5b: dwell violation must trigger NO-GO")

    # M5c: 20p accuracy regression forces NO-GO
    g_reg = har.evaluate_release_gates(
        v2_kld_ppl=v2_kld, v2_dream=v2_dr, v2_concise=v2_c, v2_trap8=v2_t8, v2_20p=v2_20,
        v2_spac_20p={**spac_20, "n_correct": 17},
        rem_kld_ppl={"wt2_kld": 0.05}, rem_dream=v2_dr, rem_concise=v2_c, rem_trap8=v2_t8,
        rem_20p=v2_20, v3_compound_20p={**spac_20, "n_correct": 17},
        null_orth_kld_ppl=v2_kld, null_orth_dream=v2_dr, null_orth_concise=v2_c, null_orth_trap8=v2_t8,
        null_orth_20p=v2_20, eps_star=0.5,
    )
    _require(not g_reg["gate_b_ship_go"], "M5c: accuracy regression must trigger NO-GO")

    # M5d: v2_baseline=20/20, default-ON Schmitt-PAC regresses 18/20, loop-REM holds 20/20 + beats null -> opt-in Schmitt-PAC arm
    v2_20_perf = {**v2_20, "n_correct": 20, "n_stalled": 0}
    spac_reg = {**spac_20, "n_correct": 18, "n_stalled": 0}
    g_optin = har.evaluate_release_gates(
        v2_kld_ppl=v2_kld, v2_dream={"dream_amp_l23_over_l0": 6.2865}, v2_concise={"n_correct": 9}, v2_trap8={"n_correct": 2},
        v2_20p=v2_20_perf, v2_spac_20p=spac_reg,
        rem_kld_ppl={"wt2_kld": 0.00154}, rem_dream={"dream_amp_l23_over_l0": 6.178}, rem_concise={"n_correct": 9}, rem_trap8={"n_correct": 3},
        rem_20p=v2_20_perf, v3_compound_20p=spac_reg,
        null_orth_kld_ppl={"wt2_kld": 0.00137}, null_orth_dream={"dream_amp_l23_over_l0": 6.275}, null_orth_concise={"n_correct": 9}, null_orth_trap8={"n_correct": 3},
        null_orth_20p=None, eps_star=0.75,
    )
    _require(
        g_optin["gate_a_keep_loop_rem"]
        and g_optin["gate_b_ship_go"]
        and not g_optin["schmitt_pac_default_on"]
        and g_optin["selected_arm"] == "v3_loop_rem_with_opt_in_schmitt_pac",
        f"M5d: expected v3_loop_rem_with_opt_in_schmitt_pac GO, got {g_optin}",
    )

    # M5e: v2_baseline=20/20, BOTH loop-REM (19/20) and v2_spac (18/20) regress -> strict NO-GO!
    g_both_reg = har.evaluate_release_gates(
        v2_kld_ppl=v2_kld, v2_dream={"dream_amp_l23_over_l0": 6.2865}, v2_concise={"n_correct": 9}, v2_trap8={"n_correct": 2},
        v2_20p=v2_20_perf, v2_spac_20p=spac_reg,
        rem_kld_ppl={"wt2_kld": 0.00154}, rem_dream={"dream_amp_l23_over_l0": 6.178}, rem_concise={"n_correct": 9}, rem_trap8={"n_correct": 3},
        rem_20p={**v2_20_perf, "n_correct": 19}, v3_compound_20p=spac_reg,
        null_orth_kld_ppl={"wt2_kld": 0.00137}, null_orth_dream={"dream_amp_l23_over_l0": 6.275}, null_orth_concise={"n_correct": 9}, null_orth_trap8={"n_correct": 3},
        null_orth_20p=None, eps_star=0.75,
    )
    _require(not g_both_reg["gate_a_keep_loop_rem"] and not g_both_reg["gate_b_ship_go"], f"M5e: expected NO-GO when REM < 20/20, got {g_both_reg}")
    results["M5_release_gate_mutants"] = "KILLED_OK"

    # M6: Neutral receipt guard mutant kill
    for bad_token in ("/" + "home/" + "alice/file", "SO" + "P-99", "EX" + "P-Z1"):
        caught = False
        try:
            har.verify_neutral_receipt_bytes(json.dumps({"x": bad_token}).encode("utf-8"))
        except RuntimeError:
            caught = True
        _require(caught, f"M6: neutral receipt guard missed forbidden token {bad_token!r}")
    results["M6_neutral_receipt_guard"] = "KILLED_OK"

    return results


if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent
    out = run_all_mutant_tests(base)
    print(json.dumps({"status": "ALL_MUTANTS_KILLED", "tests": out}, indent=2, sort_keys=True))
