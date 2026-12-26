# RECEIPT — W18-S1S2 QUANT PR (Moissanite-Labs/quant)
PR: https://github.com/Moissanite-Labs/quant/pull/207 (OPEN) — "Add tangential-Kronecker RMSNorm clipping study: full-Sigma_a x tangential-Fisher 2-bit L27 W_down clipping"
Branch: feat/tangential-kronecker-rmsnorm-clipping (pushed to origin)
Commit: 698cb122a8400b47b7defcf0214982a75273b21b (author/committer Ahraz Arifuddin <ahraz.arifuddin@gmail.com>)
Files added (5, all under experiments/tangential-kronecker-l27-clipping-2026-12-20/): README.md, verify_exact_operators.py, probe_radial_kronecker.py, results_summary.json (20,276 B < 40 KB), verify_results.py. Root README.md untouched.
3x R4 (python3 -I -B / -I -O -B / -I -B -W error), byte-identical output both scripts:
  verify_exact_operators.py -> TOTAL_CHECKS 345, VERDICT PASS, output sha256 8aaf96e59350acb9... (identical x3)
  verify_results.py -> ALL CHECKS PASSED (273 checks), VERIFY_SHA256 04bcf3fde1c2f366... / output sha256 ae77badaf4cfbcfe... (identical x3)
Hygiene: 0 internal IDs (W18-*/LPI-*/SOP-*/CS-*/EXP-Q*/KG-*/AUDIT-*), 0 /home/ paths, 0 secrets, WEIGHTS=0, 0 bare asserts (AST scan all 3 .py), 0 stale siliquant/transverse-interp URLs — 0 issues.
Sanitization: internal campaign IDs and harness filenames relabeled (prior_study_*, probe_base_harness.py, probe_arith_panel.py); all measurements/gates unchanged; results verifier re-derives every gate, verdict, null separation and the FP32-arithmetic-preservation chain from results_summary.json.
Headline (verified by verify_results.py): TANG_KRON KL 0.116443 (B, -5.58% vs ACT_DIAG, 5.30x vs RTN_MAX) / 0.118210 (I, -5.71%, 5.38x); PROMOTED_BOTH; beats all 3 shuffled nulls; FP32 arithmetic recovered 140/142 (B), 141/142 (I).
