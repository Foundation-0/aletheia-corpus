All cross-checks complete. Compiling the final audit report.

---

# Strike E Adversarial Audit Report

## 1. VERDICT: `PASS_WITH_NITS`

All 14 preregistered gate verdicts (7 VERIFIED / 3 PARTIAL / 4 FALSIFIED) are faithfully reproduced in `STUDY.md`, match `receipts/strike_e_summary.json`, and are independently recomputed by the verifier from primary stage receipts. No threshold shifts, sign errors, or misclassifications found. Two minor numeric typos in `STUDY.md` prose/tables (below) do not affect any gate.

## 2. BLOCKERS: `None`

## 3. NITS & OBSERVATIONS

- **minor** — `STUDY.md:127` (Hardware Telemetry table): e012 run `Tokens` listed as `180,031`, but both sealed NVML blocks (`strike_e_summary.json:88`, `stage_e3_schmitt_c3b_run1_partial.json` nvml_final) say `180,029`. The `5.9809 J/tok` figure is consistent with 180,029 (1076743.347/180029 = 5.98094); the token count is a typo.
- **minor** — `STUDY.md:96` (Stage E3 prose): single-threshold corruption of `dense_text_resistor_11px` stated as `472 -> 4.7`; the sealed receipt (`stage_e3_schmitt_c3b.json`, `E3_D9e_x_C3b_single_thresh` clean_ocr row) records output `2.2<|im_end|>` (kl 3.93187). Verdict-relevant facts (11/12 OCR, FPR 1/12, erank 123.119 > 122.2595) are all correct; only the corrupted glyph string differs.
- **info** — `preregistration.json:31` reference `moe_uniform_macro_half_coact_pct = 99.3017` vs exact `1 − 2·C(128,8)/C(256,8) = 99.30201%` (as in `STUDY.md:62` and `stage_e1_usws_moe.json` `99.302`); 4th-decimal rounding variant in a reference field only, within the verifier's 1e-3 tolerance.
- **info** — `receipts/hf_job_e012_stdout.log:139` says "80-site REM extraction" while the receipt (`stage_e0_baseline.json` rem_calibration: 160 attn + 40 MLP sites) and `STUDY.md:71` say 200 sites; log-only wording slip, sealed and non-verdict-bearing.
- **info** — Runner's E3b VERIFIED branch (`run_strike_e_qwen4_35b.py:5694-5698`) omits the `latched_count > 0` conjunct that the verifier (`verify_strike_e_receipts.py` E3b block) applies to the KL≥30% path; outcome-identical here (both yield FALSIFIED: bypass 1/2 = 1/2, KL reduction 4.26%).

## 4. 14-GATE FIDELITY MATRIX

| Gate | Prereg Criterion (abridged) | Receipt Value | STUDY.md Value | Verifier Recomputed? | Status |
|---|---|---|---|---|---|
| E0_load_and_parity | 0 meta/fla, overlap 0, 3/3 PNG, orth_leak ≤1e-4 | all pass, leak 4.0e-8 | match | Yes (E0 invariants) | VERIFIED ✓ |
| E1a_combinatorial_identity | mean pair = 7/8160 ±1e-10, 40 layers | max_err 0.0, Gini 0.9535, 16.92% | match | Yes (Fraction/comb + per-layer re-agg) | VERIFIED ✓ |
| E1b_usws_schur_coupling | Fiedler < rand ≥30/40 + direction class | 40/40; 0.8467→0.7218 vs null 0.6397; SLOWER_THAN_UNIFORM | match | Yes (counts + verdict re-derived) | VERIFIED ✓ |
| E2_bf16_fwht_zero_drift | orth ≤1e-5 & KLD ≤0.001 | orth 1.2e-7 but KLD 0.022557, flip 3.83% | match | Yes | FALSIFIED ✓ |
| E2a_repro_4b_floor | C1e KLD ≤0.10, OCR ≥11/12 | 0.107644, 11/12 | match | Yes | PARTIAL ✓ |
| E2b_fwht_4b_crack_floor | <0.065 & beats both & Haar ≤15% | 0.096349 (−10.49%), 12/12 OCR, Haar 0.094115 (2.37% rel) | match | Yes | PARTIAL ✓ |
| E2b_fwht_3b_transfer | 3b FWHT ≤0.9× unrotated & <0.200 | 0.269188 vs 0.264388 (+1.82%) | match | Yes | FALSIFIED ✓ |
| E2c_rem_transfer_and_nulls | ≤+0.010 KLD & ≥3% amp cut & beat nulls | +0.006153 KLD, DreamAmp −4.18%, AdvAmp −9.89%, but null matches AdvAmp | match | Yes | PARTIAL ✓ |
| E2c_rem_overdose_cliff | ≥3× KLD of 0.30 or PPL ×1.25 | 0.576404 = 12.57× 0.045842, PPL 13.238 | match | Yes | VERIFIED ✓ |
| E2d_3b_rtn_wt_nrem | WT-NREM ≤0.95× min(plain, torpor) | 0.440778 vs 0.299151/0.335337 (+47.3%) | match | Yes | FALSIFIED ✓ |
| E3a_clean_zero_waste_and_static | OCR ≥11/12, FPR ≤1/12, KLD 0, static 0/3 | 12/12, 0/12, 0.0, 0/3 active 3/3 latched | match | Yes | VERIFIED ✓ |
| E3b_adaptive_passband_defense | ≥30% KL cut or fewer bypass, frob ≤1.15 | bypass 1/2 (= D9e), KL −4.26%, latched 0/2, nz_grad 1.00 | match | Yes | FALSIFIED ✓ |
| E3c_chattering_suppression | ≥50% flip reduction | 16→1 = 93.75% | match | Yes (independent Schmitt replay) | VERIFIED ✓ |
| E3_zero_drift | sha after == before | c572649d…59a4 both runs | match | Yes | VERIFIED ✓ |

Tally 7/3/4 confirmed against `strike_e_summary.json:verdict_counts` and the e012 stdout VERDICTS line.

## 5. VERIFIER & MUTANT AUDIT SUMMARY

- **`check.sh`**: 5 phases — AST scan for bare asserts, `sha256sum -c SHA256SUMS`, 3-mode isolated verifier parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with `cmp` byte-equality, 3-mode mutant suite, `__pycache__`/`.pyc` sweep. Sound; matches spec.
- **`SHA256SUMS`**: all 15 package files listed (docs, scripts, all 6 receipts incl. run1-partial and both logs); full coverage of the directory, no missing/extra entries observed.
- **`verify_strike_e_receipts.py`**: genuinely independent — recomputes exact `Fraction`/`math.comb` combinatorics, re-aggregates all 40 E1 per-layer records against the three summary blocks with tight tolerances (1e-5…5e-3), recomputes all 13 derived gate verdicts from `stage_e0..e3` (not from the summary), replays the Schmitt chattering state machine, enforces RFC-8259 strict JSON (NaN/Infinity rejected), NVML conservation (`E ≈ avg_power × wall`, Wh, J/tok), and full-dict equality of all 14 verdicts vs the summary. No tautologies, no bare asserts, no dead branches found.
- **`test_mutants.py`**: 20 mutants (14 receipt-tamper with summary re-signing where semantic, + 6 AST logic mutants) all required killed; covers hash lock, SHA chain, overlap, exact fraction, per-layer drift, direction flip, noop drift, zero-drift, PGD skip, gradient masking, chattering, NVML energy, NaN injection. Non-vacuous.
- **`run_strike_e_qwen4_35b.py`** (slices reviewed: header/constants, E3b/summary tail): formula logic mirrors the verifier; zero bare asserts per check.sh gate; pinned exploit SHA-256s match `stage_e0_baseline.json`.

## 6. HYGIENE & PROSE SUMMARY

- No weight files, no secrets/credentials (only a benign HF_TOKEN warning in logs), no `[REDACTED_SECRET:unix_home_path]` or `[REDACTED_SECRET:macos_users_path]` paths (logs contain only `/opt/conda/...` container paths intrinsic to sealed job evidence), no AI-assistant/tool attribution. HF job IDs are legitimate provenance anchors cross-referenced consistently across STUDY.md, summary, metadata, and logs.
- `STUDY.md` prose is precise, direct, and scrupulously honest: falsified gates (E2, E2b-3b, E2d, E3b) are presented as informative, the E3b 4.26% KL dip is explicitly attributed to PGD run variance, and the NO-GO/conditional-GO release decision follows the numbers. No promotional filler detected.