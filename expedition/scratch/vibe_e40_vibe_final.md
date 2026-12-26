All 16 files have been read (large files via bounded offset/limit batches covering schema, aggregate summaries, key logic, and telemetry sections). Here is the audit report.

---

# Audit Report: PR #182 (`siliquant/`) + PR #16 (`transverse-interp/`)

## 1. Overall Verdict

**PASS_WITH_MINOR.** Every quantitative claim I could check against the raw receipts matches to the quoted precision; verdicts are honest (including the falsified H1 global gate and the capped H3 local gate); the verifier/mutation/benchmark code is sound; no secrets, home paths, or tool references found. One minor labeling defect (H4/H5 hypothesis-number collision inside the theory docs) and three nits.

## 2. Severity Counts

| Severity | Count |
|---|---|
| BLOCKER (B) | 0 |
| MAJOR (M) | 0 |
| MINOR (m) | 1 |
| NIT (N) | 3 |

## 3. Findings

**F1 (MINOR) — Hypothesis labels H4/H5 collide within the theory note.**
`docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md` Part III §2 lists preregistered hypotheses as H4 = upstream-drift head-to-head, H5 = NVFP4/FWHT, H6 = sleep consolidation (identical in `transverse-interp/research_notes/wilkinson_tube_electrical_to_nn.md` Part III §2). But Part V of the same doc, `STUDY.md`, and both PR bodies use H4 = NVFP4 MC-FWHT and H5 = false-safe blindspot. Same file, two meanings. Fix: renumber Part V / STUDY.md to H4=NVFP4, H5=false-safe consistently, or annotate the Part III plan mapping.

**F2 (NIT) — "Zero floating point" overclaim in verifier.** `verify_wilkinson_tubeguard.py` docstring/STUDY.md claim "zero-float exact-Q"; in fact `holm_bonferroni_adjust` (line ~370) and the L=512 exponential-envelope check in `verify_section3_and_5_tubeguard_and_h5` use float64. The envelope check is explicitly labeled a float sanity check and all algebraic witnesses W1–W6 are genuinely exact `Fraction` (I re-derived W1: s₂ = 1.00 − 1/1.01 = 1/101 ✓; W5: s_c = (1/16)/6 = 1/96, DC = 4 ✓; W2 ratios 1313/529 ≈ 2.482, 2260226/13225 ≈ 170.91 ✓). Fix: scope the docstring to "exact-Q for all closed-form algebraic witnesses".

**F3 (NIT) — CPU golden vs CUDA tie-breaking.** `golden_cpu_ref.py:encode_e2m1_nibble` uses threshold boundaries with deterministic ties-to-smaller-magnitude via `min(..., key=(abs(u-lv), abs(lv)))` in the exact-Q verifier, while the CUDA path uses `cvt.rn.satfinite.e2m1x2.f32` (round-to-nearest-even). Values exactly on a rounding boundary can differ by one nibble. Fix: note the tie-break difference in the bench README or align CPU reference to RNE.

**F4 (NIT) — Internal cross-references in public note.** `research_notes/...md` and `docs/...md` cite `Foundation-0/continuum#61` and `studies/binary64-cliff-atlas/` — internal repo/tracking jargon in a file destined for a public repo. Fix: drop or genericize.

**No blockers/majors.** Numeric spot-checks all passed:
- 1A NVML: 155.056 W × 352.89 s / 3600 = 15.199 Wh ✓; 54718.205 J / 3,153,920 tok = 0.017349 J/tok ✓; inverse = 57.6393 tok/J ✓. Disclaimer present ✓.
- 1B NVML: 127.873 W × 617.35 s / 3600 = 21.9285 Wh ✓; 78942.648 / 155,648 = 0.507187 J/tok ✓; 1.9717 tok/J ✓. Disclaimer present ✓.
- H1: receipt `mean_hmse` a*=3.1509e-6 vs a=0.15 3.0545e-6, raw paired p=0.0401 → Holm 0.0802 ✓; a=0.01 = 2.7723e-6 wins 16/16 (`a_star_wins_vs_001_layers: 0`) ✓; Layer 0 κ=8.12e20, chol_fp64/32_a0 both false ✓; a₀*=0.0824, −12.1% vs 0.15 ✓.
- H2: live AUROC margin 0.9214 (entropy 0.859694 ✓), Holm p 1.21e-65 / 4.13e-14 exactly as in receipt ✓; 19.9× = 12.59/0.63 ✓; Tier-1 31.8% (receipt 0.318043) ✓; H5 dense 3/623 = 0.48%, CI [0.16%, 1.41%] ✓.
- H3/H4/H5 (1B): 327,680 events ✓; pooled jumps 1.70–2.07× (int3 1.417× matches docs table) ✓; Holm 0.0025 ✓; router_fp16 54.5–76.9% residual ⇒ 78–81% upstream share ✓; live TG5 69.32% vs Rand 69.57% ✓; MC-FWHT PPL 2.9224→2.8842 vs BF16 2.8809 = 92.0% gap removal ✓; H5 int3 1.296%→"1.30%" ✓.
- Verbatim alignment: `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md` is a strict superset of `research_notes/...md` (Parts I–III identical, docs adds Parts IV–VI) — consistent.
- Hygiene: no secrets/tokens/home paths/AI-tool references in any staged file; workflow uses `persist-credentials: false`, read-only permissions; STUDY.md relative link `../../docs/...` resolves correctly.

## 4. Checklist Verification Summary

1. **Prose-to-Receipt Consistency:** PASS (all sampled figures match receipts exactly; both docs mutually verbatim-consistent).
2. **Hypothesis & Verdict Honesty:** PASS (H1 honestly FALSIFIED globally/SUPPORTED on cliff; H2 inference-observable only — confirmed in `run_tubeguard_1a_siligoedel.py`, `ref_margin_posthoc` used only as a labeled diagnostic; H3 partial with capped 5% gate reported; H5 blindspot reported with counts and CIs).
3. **Verifier / Mutations / Telemetry / CUDA bench:** PASS_WITH_NITS (F2, F3; 10/10 mutants non-vacuous, zero bare `assert`s; NVML fields internally consistent; CUDA kernel and CPU golden implement the same mean-centered FWHT + E4M3/E2M1 math).
4. **Public-Repository Hygiene:** PASS_WITH_NITS (F4 only).

## 5. Files Read

1. `PR_182_BODY.md` 2. `PR_16_BODY.md` 3. `siliquant/.github/workflows/verify-wilkinson-tubeguard.yml` 4. `siliquant/docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md` 5. `siliquant/studies/wilkinson-tubeguard-unification/STUDY.md` 6. `.../SHA256SUMS` 7. `.../verify_wilkinson_tubeguard.py` 8. `.../test_mutations.py` 9. `.../brev_sm120_bench/golden_cpu_ref.py` 10. `.../brev_sm120_bench/nvfp4_mcfwht_sm120.cu` 11. `.../brev_sm120_bench/run_brev_sm120_bench.sh` 12. `.../scripts/run_tubeguard_1a_siligoedel.py` (offsets 0/400/850/1250) 13. `.../scripts/run_tubeguard_1b_qwen4_moe.py` (offsets 0/450/900) 14. `.../receipts/tubeguard_1a_siligoedel_receipt.json` (offsets 0/1290/1420/2620/3560) 15. `.../receipts/tubeguard_1b_qwen4_moe_receipt.json` (offsets 0/5230/5480) 16. `transverse-interp/research_notes/wilkinson_tube_electrical_to_nn.md`