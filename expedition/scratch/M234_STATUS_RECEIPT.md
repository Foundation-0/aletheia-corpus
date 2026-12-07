# M2/M3/M4 STATUS RECEIPT — 2026-12-01 (read-only readback; zero code/verdict/test edits)
M2-v2 radar (verdict 20:54Z, seed42, n=639) macro-F1/AUROC: M2 0.9109/0.9928 | B0 0.4610/0.6981 | B1 0.5130/0.9703 | B2 0.4096/0.8442
M2 slices: obf n=182 F1 M2 0.8709 (P 0.8075/R 0.9451) vs B0 0.1538/B1 0.7186/B2 0.3131; catch n=64 F1 M2 0.7425 vs B0 0.4944/B1 0.9403/B2 0.6095; clean-FPR M2 0.1943 (B1 0.0332); Top-3 0.9907
M2 meta: params 667,215; INT8 0.6592 MiB per-channel (agree 1.0, err 0.0062); p50/p99 3.061/7.231 ms; KG-1 FAIL (obf-P 0.8075<0.85; lift 0.830) KG-2 PASS KG-3 PASS; R5 0.0418 collapsed
M2 blinded audit: FAIL — P0 stale-v1 test suite, P0 degenerate B0 null (fixed in current verdict: frozen class-conditional), P0 stale STAGE_M2_REPORT.md; P1 nonstandard slice metrics + no real-catch/FPR gate (M2 catch-F1 0.7425<B1 0.9403), P1 seed-after-init, P1 INT8 scheme (now per-channel), P1 B1/B2 Top-3 tie (now n/a); P2 cal asymmetry/NaN guards/mkdtemp/KG-3 logging (now recorded), P2 infer manifest-only trust/no-forward self-test/mixed-diff
M2 tests NOW: FAIL rc=1 — abort at t_live_metric_reproduction: RuntimeError "input too large" (test_predictions_aligned.jsonl exceeds safe_read_bytes cap); 0 PASS emitted; suite rewritten post-audit
M3 fingerprint (verdict m3b-v2, seed2026, n=464) overall/hard AUROC: M3 0.7649/0.8263 | B0 0.4546/0.3148 | B1 0.9562/0.9619 | B2 0.9120/0.9654 — M3 loses to B1/B2
M3 slices: hard F1@0.5 M3 0.4388 (B0 0.0873/B1 0.8967/B2 0.8918); R@1/R@5/MRR 0.0727/0.2091/0.1587; params M3 1,067,344 (B1 196,672/B2 502,764)
M3 meta: INT8 1.1859 MiB (err 0.0048); p50/p99 0.65/1.599 ms; KG-1 PASS KG-2 FAIL (hard 0.8263 < B2 0.9654) KG-3 PASS (R5 hard 0.4461, |dev| 0.054)
M3 blinded audit: FAIL — P0 verdict≠shipped-trainer schema, P0 tests keyed to absent verdict keys, P0 gate-definition divergence (code ≤4 MiB vs report ≤20 MiB); P1 RAM-claim contradiction, P1 calibration/filename mismatch; P2 R5 non-collapse 0.7873 — schema/tests/R5 reconciled in current verdict post-audit
M3 tests NOW: 15/15 PASS (Ran 15 tests, OK, rc=0, 5.146 s)
M4 steelman (verdict m4b-v1, seed2026) real n=551 macro-F1 L2/L5: M4 0.7658/0.8243 | B0 0.3010/0.3347 | B1 0.7504/0.7863 | B2 0.7570/0.7949
M4 overall n=589: M4 0.7569/0.8355 | B0 0.2985/0.4422 | B1 0.7433/0.8096 | B2 0.7414/0.8177; params M4 599,560 (B1 24,582/B2 196,950); INT8 0.6277 MiB agree 1.0; p50/p99 0.2303/0.315 ms
M4 gates: KG-1 PASS (L2-real target met; L5-overall 0.8355 < 0.8726 target NOT met) KG-2 PASS KG-3 pending_test_run; R5 near-chance 0.313/0.352; real-only L5_SMUGGLING support=1 caveat disclosed
M4 blinded audit: CONDITIONAL — P1 KG-3 unclosed despite test file present, P1 L5-overall target missed; P2 raw home paths in verdict, P2 weights_only=False in steelman_infer, P2 B0 reimpl 0.301 vs reference 0.5838, P2 abstention acc_confident 0.798<0.95 intent; missing STAGE_M4_REPORT.md
M4 tests NOW: 14/14 PASS (Ran 14 tests, OK, rc=0, 5.275 s) — KG-3 still pending in verdict
M4_BLIND_AUDIT_SUMMARY.md SHA-256: 6e33814ed05d53f3af284930ccd6835203261db68d4b6a9a83156ef944776c36
Tests run: timeout 30 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <test_file>; M2/M3 current verdicts postdate their blinded audits (numbers above = current verdicts)
