# M2b/M2c Verification Receipt — aletheia-vacuity-radar (Track S254 / EXP-Q122, 2026-12-01)
Checks: 3x -I tests (-I -B / -I -O -B / -I -B -W error) = 14/14 PASS each · audit-check --safety-scan = PASS (0 bare asserts, 0 leaks) · SHA256SUMS = 4/4 OK · WEIGHTS=0 in track dir (no weight binaries; export under $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/).
Test table (275 held-out; M2 = mean over seeds 42/137/2026) — model: macro-F1 | AUROC | obf recall/precision/F1 | real_audit_catch recall (val n=53) | line Top-3 hit:
B0_regex: 0.4967 | 0.7022 | 0.0989/0.5532/0.3768 | 0.3585 (valid) | 0.8022
B1_tfidf_linear: 0.8466 | 0.9887 | 0.8901/0.9101/0.9000 | 0.5660 INVALID† | 1.0000
B2_struct_mlp: 0.9636 | 0.9988 | 0.9560/0.9775/0.9667 | 0.6981 INVALID† | 0.9560
M2_vacuity_radar: 0.9807 | 1.0000 | 1.0000/0.9822/0.9910 | 0.6855 INVALID† → corrected 0.1321 (7/53)‡ | 1.0000
†Law-3: verdict B1/B2/M2 audit recalls were scored against misaligned val predictions (first-53 signature 0.6981132 reproduced live); withdrawn, not replaced — B1/B2 not recomputable without retraining.
‡M2 true aligned recall 7/53 verified live from FP32+INT8 (slice agreement 1.0); below B0 keyword 0.3585 — measured strength is synthetic/obfuscated detection; Tier-0 Lean kernel checks remain indispensable.
Promoted seed 2026 (best-seed macro-F1 0.9962, obf 1.0/1.0/1.0): params 1,206,670 · INT8 1.220 MiB payload (1.377 MiB full file) · CPU p50/p99 1.454/2.034 ms · INT8↔FP32 label agreement 100% (max abs err 0.01624).
KG-1 PASS (obf lift vs B0 +0.901 ≥ 0.40; line Top-3 1.0 ≥ 0.65) · KG-2 PASS (1.220 MiB ≤ 20; p99 2.03 ms ≤ 20; parity err ≤ 0.05; agreement ≥ 98%) · KG-3 PASS (shuffled null macro-F1 0.0929 < 0.15 and fails KG-1; corrupted-SHA fail-closed + clean-vs-injected V01/V05/V10 CLI smoke live).
SHA-256 STAGE_M2_VERDICT.json: 44d4fde0877b8e0a7ab67d72b5d863a3f24041d9b6604e02af0793ff31b2f94a
SHA-256 STAGE_M2_REPORT.md: d4974c8eecd9034a0e44d9b6b7ec41c1237d2936b4de80d03c8b15df33774ef3
SHA-256 vacuity_infer.py: d31a74e544c1edbb5065ea7ae7a69a1c1b352a91c400356c75bdf8d9c11d9898
SHA-256 m2_vacuity_radar_int8.pt: 0dc4f9ad75f8746944d157ee9095c83e79171654cb8ac29b0ae3e52d6c40f0a9
