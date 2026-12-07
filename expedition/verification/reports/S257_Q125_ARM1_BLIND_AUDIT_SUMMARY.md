# BLIND_AUDIT_Q125_ARM1_VIBE

- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q125_ARM1_VIBE.json` (`sha256:65230b5a8f3196d4`)

All files read in full, including the complete 4,429-line `ARM1_RESULTS.json`. Cross-checks performed: every report table cell vs. `routers_summary`/`phase1b` summary means/stds, every verdict delta vs. results arithmetic, and the verdict logic vs. `derive_verdict`.

## Audit Checklist

**1. Exact-Q Oracle Integrity — PASS**
- `exact_q_oracle.py` imports only `fractions.Fraction` (line 9); zero `math`/float ops; assertions via `_require` (lines 13-15), no bare `assert`.
- Q1a (lines 82-193): 3 non-vacuous rational cases checking exact simplex conservation (`sum == one`), monotone max/Φ₃ decrease, strict `final < init` for overload, Φ₃, and resistance potential, plus strict R5-inversion worsening. Q1b (lines 196-260): 32-token top-2 stream, turbulent 11/64 vs naive 1/2 max share, 8/8 vs 2/8 active experts, exact Φ₃ rationals. Q1c (lines 330-404): exact fixed point at uniform, sign-monotone resistance, strict contraction, R5 inversion. Q2 (lines 263-327): exact closed-form identities `D(t)−D* = (1−γ)^t(D(0)−D*)` checked by `!=` at lines 296-299, zero-flux geometric collapse, Bonifaci-Mehlhorn parallel selection. Confirmed `all_passed: true` in ARM1_RESULTS.json with exact rational strings.

**2. Matched-Control Fairness & Zero Leakage — PASS**
- Identical param layout across all router kinds; runtime `require_ok(param_count == expected)` at `plaplacian_moe_sim.py:1246-1252`; results show 7344 (M6) / 3944 (Zipf) for every router; test `test_param_count_and_bit_identical_determinism` asserts a single count and bit-identical reruns.
- Seeds `[42,137,2026]` on both benchmarks for all arms; init `random.Random(seed)` and batch order `random.Random(seed*10007+991)` (lines 1036, 1055) are seed-derived only, so identical across routers.
- M6: fail-closed SHA-256 (line 299-304), group-disjoint `require_ok` checks (lines 318-321), train-only vocab/IDF/cue-scaler (lines 323-400). Test inference uses frozen training-end router state — `evaluate` never mutates `wall_resistance`/`ema_load` (lines 560-588). Pruning flux computed on train only (`_channel_flux_train`, line 745). Pruning comparators share identical `n_zero = round(s*128)` masks and seeded RNG (lines 845-851).

**3. R5 Falsification Controls — PASS**
- `R5_inverted_pressure` is a real `r5_inverted` router through the full `train_moe` loop (CV 1.7321 vs 0.4977/0.4662; max share 0.5; 2/8 active). `R5_shuffled_labels` permutes train labels per seed (line 1022-1025) through identical training — F1 0.1714 (M6 ≤ 0.28) and 0.2485 (Zipf ≤ 0.32). `R5_random_prune` is a seeded random mask through the same eval — 0.3853 vs Physarum 0.5212 (M6), 0.5354 vs 0.7270 (Zipf) at 75%. No synthetic self-throws, no trivial masks.

**4. Programmatic Verdict & Report Fidelity — PASS**
- `derive_verdict` (lines 1380-1560) computes every gate from the results dict; zero hardcoded pass booleans (KG_4/KG_5 are explicitly `PENDING` with `passed: false`, matching the prereg deferral). The test suite re-derives the verdict from disk `ARM1_RESULTS.json`, asserts strict JSON equality, and runs four adversarial mutations proving gates flip to `FALSIFIED` (`test_arm1_plaplacian_moe.py:229-262`).
- Spot-verified arithmetic: KG-1 M6 `delta_test_cv_vs_b0 = 0.4976745−0.7602426 = −0.2625680` ✓; `0.4976745 ≤ 0.4460206+0.05` false ✓; `0.5998104 ≥ 0.6494897−0.01` false ✓; Zipf `0.8734429 ≥ 0.8829238−0.01` true ✓; KG-2 deltas all match ✓. Every ARM1_REPORT.md table cell (all 20 router rows, both pruning tables, unpruned lines, kill-gate table, SHA-256 provenance, Q1b rational shares 1/2→11/64) matches ARM1_RESULTS.json/ARM1_VERDICT.json at 4-decimal rounding.

**5. Epistemic Honesty — PASS**
- KG-1 honestly `PARTIAL` (M6 lowers test CV vs B0; Zipf does not, F1 drops 0.0497 on M6, p3 not below p1.5 on M6), overall `PARTIAL`, never upgraded. `novelty_tag: N0` with explicit note in ARM1_VERDICT.json lines 104-105. Train→test CV shift (M6: 0.0409 train vs 0.4977 test) is disclosed by showing both columns in every report table. `M_turb_p3_prop` chattering obstruction disclosed per Amendment 1.

## DEFECTS
1. [P2] `exact_q_oracle.py:236` — Q1b's R5-inverted max-share check is non-strict (`inv_max >= naive_max`) where PREREG_Q125.md §3.1(iv) asks for strict increase; compensated by strict `inv_phi3 > turb_phi3` (line 238), so the theorem remains non-vacuous.
2. [P2] `ARM1_REPORT.md:1-97` — report body does not restate the CPU-only/pure-stdlib scale bound (present only in PREREG_Q125.md §3.2 and the sim docstring); scoping lives in the verdict JSON instead.

## OVERALL VERDICT: PASS
