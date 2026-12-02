# BLIND_AUDIT_Q126_ARM2_VIBE

- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q126_ARM2_VIBE.json` (`sha256:22975fda62d4b1f2`)

All seven files fully read and cross-checked. Here is the audit.

## Checklist

**1. Exact-Q Pareto-Cliff Oracle — PASS**
- `exact_q_hil_oracle.py` uses only `fractions.Fraction`/`int`; zero bare `assert` (all checks via `require_q`, lines 30-33); the test suite AST-verifies zero float literals (`test_arm2_hil_physarum.py:47-56`).
- Non-vacuous cliff theorem: FLOP-proxy winner `C_flop_proxy_opt` at 114688 B > 49152 B vs true-impedance winner `C_hil_l1d_pareto_opt` at 45056 B, with `hil_more_flops_yet_faster` (262144 > 229376 FLOPs, real_ns 1216 < 1951.68), strict Pareto dominance, and SIMD inversion 135→136 ch (2283/5 → 1972/5 ns) — all exact `Fraction` comparisons (`exact_q_hil_oracle.py:113-215`), confirmed in `ARM2_RESULTS.json` `exact_q_oracle.pareto_cliff_theorem`.
- Trace conservation proven exactly (`sum(out) == d` enforced by `require_q`, line 262); R5 inversion reversal exact (lines 318-330).

**2. Live C11 AVX2 engine & zero hints — PASS**
- Genuine kernels: `_mm256_maddubs_epi16` INT8 (`hil_silicon_engine.c:166`), nibble-unpack INT4 (`:265`), `vpshufb` Q2LUT 32/16/8-row tiers (`:380`), XNOR-popcnt Q1XNOR (`:490`); scalar references for all four; `hil_verify_parity` checks 13 widths incl. 135/136 plus end-to-end logits (`:1157-1230`). Results: `int_diff=0`, `logit_diff=0.0`.
- `M_hil_physarum_es` objective is exactly `nll + lam * real_ns` (`run_arm2_hil_physarum.py:830-833`); `L1D_BYTES` appears only in post-hoc telemetry (`in_l1d()`, summary, cliff profile) — zero hints in the objective.

**3. Matched budget & zero leakage — PASS**
- `BudgetedObjective.__call__` counts every call incl. x0 (lines 480-505); live spy test (`test_arm2_hil_physarum.py:143-168`) asserts `raw_calls == budgeted_sum`; main-run audit: `raw_calls=15000, budgeted_sum=15000, unbudgeted_evals=0` (`ARM2_RESULTS.json:3-7`), and every per-seed record has `evals_used=600` across all 5 seeds × 5 arms. Train/test strictly separated: 512 train batch, `n_test_heldout=3106`, optimizers only ever call `is_test=False`.

**4. R5 falsification controls — PASS**
- Both `R5_inverted_conductance` (same loop, `invert_conductance=True`, line 855) and `R5_shuffled_latency` (theta-independent matched-distribution noise, lines 826-829) run through the real HIL optimizer with real NLL. KG7 holds: R5_inv J 0.9869/1160.6 ns and R5_shuf J 1.1472/2615.9 ns (3.63x slower, 0% L1d) vs M 0.9345/721.0 ns.

**5. Verdict, report fidelity & Law-4 — CONDITIONAL**
- All 7 kill gates derived programmatically in `derive_verdict` (`run_arm2_hil_physarum.py:1000-1110`); zero hardcoded booleans; test re-derives verdict from results and byte-compares the report (`test_arm2_hil_physarum.py:170-186`). I cross-checked every report number (all 6 summary rows, per-seed table, cliff profile, key deltas) against `ARM2_RESULTS.json` — all match to printed precision.
- **Flag:** `novelty_tag: "N1"` (`ARM2_VERDICT.json:37`, hardcoded in `derive_verdict`) with only a 3-entry `prior_art` list and no full-text prior-art verification of the specific HIL-Physarum-on-silicon-cliffs claim. Per Law-4 this should be `N0`.

## DEFECTS:
1. `[P1]` `ARM2_VERDICT.json:37` and `run_arm2_hil_physarum.py` (`derive_verdict`, `"novelty_tag": "N1"`): N1 claimed without full-text prior-art verification; should be N0.
2. `[P2]` `run_arm2_hil_physarum.py:9`: docstring says "Co-evolves 31 joint parameters" but `DIM_THETA = 35` (line 75) and the report correctly states d=35 (8 quadrant + 4 width + 23 continuous).
3. `[P2]` `hil_silicon_engine.c:49` struct comment says INT8 input is `i7_x + 64 in [1..127]`, but the kernel comment (`:139`) and `populate_dataset` actually use `i6 + 32 in [1..63]` — stale comment.

## OVERALL VERDICT: CONDITIONAL

All 7 kill gates pass with exact numerical parity across results/verdict/report, genuine AVX2 kernels with `diff == 0` scalar parity, zero objective leakage of the 48 KiB hint, zero unbudgeted evals, and working R5 causal controls. The sole blocking issue is the unsupported `N1` novelty tag (Law-4 honesty); the two P2 items are stale comments.
