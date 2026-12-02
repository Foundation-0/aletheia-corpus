# M1 Council Receipt — EXP-Q122/S254 M1b — 2026-12-01 (CPU-only; no retrain, no M1/OS edits)
t8 AUROC/F1 as-printed: B0 .6590/.4779 · B1 .6133/.3693 · B2 .4769/0⚠ · CX .4674/0⚠ (⚠INVALID: raw-X test path, P0)
t20 as-printed: B0 .7304/.5109 · B1 .6577/.4492 · B2 .5044/0⚠ · CX .5386/0⚠; corrected GRU fixture t8/t20 .7333/.7954 (live test_11 Δ.2564403 corroborates t8=.7333308)
STALL_TIMEOUT n=20 rec@t8/@t20 + stall-vs-rest AUROC@t20: B0 .80/.85/.7789 · B1 .50/.30/.4138 · B2 .50/.50/.6315 · CX .10/.05/.2435
KG-1 PASS: 8382 runs, 1528 train positives ≥30 floor, ts-ordered run_id-disjoint splits (strict ts gaps)
KG-2 FAIL as-recorded: lift t4 −.12320 / t8 −.15194 vs null .60887/.62883 — contaminated (P0 raw-X promoted + P1 test-fit arch-mismatched null); likely PASS post-fix, re-adjudicate
KG-3 FAIL: gate int8≤1MiB ∧ p95<2.0 ∧ p99≤2.0ms; size PASS 88816B=86.734KiB (.0847MiB, total .1657MiB); latency p50/p95/p99 8.198/8.539/9.509ms FAIL
Parity: export max|err| .0065937≤.02 PASS but STALE; live score err .0230142>.02, INT8 ref Δ.0064732>1e-4, prob Δ.0049134; homing_infer.py edited 13:18:53 after verdict 13:10:42
vibe audit: CONDITIONAL — P2 test_13 tautology (test_homing_cx.py:191-197); P2 chrono <= boundary (train:110-111); P2 train-side SO(2) outside audited file set
muse audit: FAIL — P0 horizon_table raw arr[test][X] into standardized nets (train:245,417) ⇒ B2/CX tables+KG2 garbage; P0 suite as-shipped 4/15 FAIL (test:122)
muse P1: KG2 per-feature null fit ON TEST w/ max(a,1−a) (train:448), CX-null vs GRU-promoted; P1 CX forward_cx never exercised (GRU-only artifact, test:79)
muse P2: test_13 tautology + test_10 fixture-only; B0 unbounded score→Brier 508/1800 meaningless (train:231); manifest unverified (infer:275)
Mechanical: test_homing_cx.py exit 1 — 11/15 PASS, FAIL 06/07/08 (parity drift) + 11 (ΔAUROC .2564403), 1.002s; audit-check --safety-scan exit 0 PASS (11 files, 0 leaks/bare-asserts/safety, 1 unseeded-RNG warn)
Law-2: REPAIRABLE_M1_V2 — standardize neural test path (Xs[test]), refit KG2 null val-only+arch-matched, re-export parity vs current infer, hit p95<2/p99≤2ms (CX or shrunk GRU), de-tautologize test_13, regenerate verdict/report
Not obstruction: corrected GRU .7333/.7954 beats B0 by +.074/+.065 AUROC; shuffled-null collapse is a null-model control only; flip to HONEST_FALSIFIED_OBSTRUCTION only if standardized re-eval still chance vs val-fit null
Synthesis SHA-256: 5e7ac370d39e4c630ce9c6586eb0bcc7ff832b632284dd487bf91928512e2e24 (verification/reports/M1_COUNCIL_SYNTHESIS.md)
