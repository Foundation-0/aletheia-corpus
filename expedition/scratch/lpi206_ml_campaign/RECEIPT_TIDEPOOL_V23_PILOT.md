# LPI-239 Tidepool v2.3 pilot receipt (seed 23901, 30 s/arm, 4 pinned threads)
Verdict: NO_GO_WITH_NEXT_PEEL. Gates: G1 FAIL 5/6, G2 FAIL 5/10, G3 PASS 25/25, G4 PASS 13/13, G5 FAIL 21/25, G6 PASS 15/15; residual_qualifies=False.
G4 fixed: W4 KL 0.005753 -> 0.001010 (< 0.004727 cutoff); frozen-diagnostics prior_max_w4_logit_delta 0.200870 -> 0.000000; learned gate now logged: 0.563173.
G5: 0 flips, 0 bound violations, scan savings 0.2573 PASS, certified fraction 1.0, but speed ratio 0.9912 < 1.10 (host loadavg 4.3-4.6 from unrelated user processes; latch certificates remain the dominant adaptive-only cost, now logged per round under panel4/latch/).
O_glob: radius-4/8 far taps in the sphere residual mixing, 0 new params (98,688 scalars / 56,832 B unchanged); frozen-decomposition residual drag -0.531303 (v2.2 weights) -> -0.541980 (v2.3 weights), verified net-positive; train-val gap 0.163702 -> 0.024459 BPB.
Val BPB 4.777844 (v2.2: 4.846770, v2.1: 4.751508); AR control 2.455890 trained fresh with the exact v2.1 final settings and matches neither v2.1 AR run (no preliminary-run regression).
Frozen diagnostics ran on v2.2 weights BEFORE edits (missing T4 operator, weight binding verified) and on v2.3 weights after; both embedded in the aggregate diagnostics field.
Self-test 79/79 PASS, W4 parity 16/16; binary 45cc517ca1ffc646a4c94516ebe0c22e9db17b8ead40dbdcbf03ddfb034fd9e4.
Aggregate STAGE3B_TIDEPOOL_RECEIPT_S23901_V23_PILOT.json sha256 c18cfaecf8c5bd519b3dfd74d33fe2906f74253da904557bc1d7fd162d6dffd2, identical under -I -B, -I -O -B, -I -B -W error.
Guard wrapped ONLY the three 30 s arm invocations per task hygiene; WEIGHTS=0 in both project dirs; zero em dashes; definition dirs untouched; one contended shakedown run discarded and retained under preliminary_contended/.
Full report: REPORT_W23_LPI239_TIDEPOOL_V23_PILOT.md. Stage: [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v23_pilot/.
