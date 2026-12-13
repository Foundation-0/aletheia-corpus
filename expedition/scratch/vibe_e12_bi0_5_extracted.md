<!-- entry 2 -->
I'll start the audit by reading all 12 files, batching parallel reads. First the small files and the opening chunks of the large ones.

---

<!-- entry 14 -->
Reading the remaining chunks of the three large files.

---

<!-- entry 26 -->
All 12 files read in full. Here is the audit report.

# Audit Report: comparative-sleep-operators

## 1. VERDICT: **PASS_WITH_NITS**

All 12 files were read completely (Lean 4,105 lines; Python 1,270; C 1,814; plus CI, check.sh, README, certificate, manifests). No soundness blockers found: no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`macro`/`elab` in the Lean sources (also enforced by `check.sh:27`), no non-`Init` imports, no floats or bare `assert`s in Python, no `__int128` or compiler extensions in C, Python/C certificate parity holds, 100 mutants in both languages match 1:1 across 20 categories, and attribution/hygiene are clean.

## 2. BLOCKERS

None.

## 3. MAJOR CONCERNS

None. Spot-verified non-vacuity and arithmetic on the load-bearing items: hypotheses are satisfiable (e.g. `wt_witness_2x2_normal_and_excess`, `usws_block_4x4_witness`, `schmitt_witnesses`, `bond_diamond_witness`, `torpor_witness_2d` all provide concrete witnesses); cleared `Int` identities avoid division entirely; `Nat` subtraction is guarded (`two_mul_choose2`, `moe_coactivation_inc_k` use `ncut`/`Nat.le.dest`); C overflow helpers (`i64_mul`/`i64_sub`/`i64_neg`/`i64_gcd`) cover the `INT64_MIN` edge cases; Python `Fraction` division is guarded by `require(det != 0)` / `require(b.num != 0)` in C.

## 4. NITS & OBSERVATIONS

- `lean/ComparativeSleep.lean:3` — `set_option maxHeartbeats 1200000` (6× default). Not a soundness issue; just a scale knob worth knowing.
- `.github/workflows/comparative-sleep-ci.yml:24` — `timeout-minutes: 25` for a 4,105-line pure-`Init` build plus `leanchecker --fresh` replay; plausible but the tightest resource risk in the pipeline.
- `README.md:113-116` — benchmark rates are host-dependent and explicitly excluded from `certificate.json`; disclosed, fine.
- `check.sh:57-58` — three Python modes (`-I -B`, `-I -O -B`, `-W error`) plus ASan/UBSan C build all must byte-match `certificate.json`; the C emitter's hardcoded literals (e.g. `"sleep_ramp_stay_steps":3`) are consistent with the Python dict, so parity is real, not cosmetic.
- Mutant suite is a "survives = matches reference invariant" oracle (killed = mutant violates it); a few mutants (e.g. `permit_p_eq_q`, `eval_against_zero_curv`) are near-trivial guard flips, but each is a genuine single-site operator/guard mutation and the 100 Python names match the 100 C `RECORD` entries in identical order — parity confirmed by inspection.

## 5. FAMILY-BY-FAMILY SUMMARY

- **4b (WT variational, Lean ~lines 870–1130):** `wt_square_completion`, `wt_global_min_ge`, `wt_strict_excess_pos`, `wt_minimizer_unique`, `wt_mode_ceiling_{residual,le,attained,strict_lt,iff}`, `wt_mode_min_objective`, `wt_witness_2x2_normal_and_excess` — all hypothesis-guarded (`0 < a_n`, `0 < a_d`, `0 < g_d`, PSD+symmetric `H`), non-vacuous via the 2×2 witness; certificate values `672/5 → 1437/5`, excess `153`, modes `{0, 1/6, 4/27}` vs ceiling `1/6` all match `certificate.json`.
- **Family 5 (USWS/MoE, ~1130–2000):** general `nA×nB` `usws_block_schur_identity/pos`, scalar `usws_2x2_*` closed forms for arbitrary rational trajectories, `bernoulli_pow_gap`, `usws_geometric_decay_all`, MoE `moe_coactivation_*` + `moe_witness_bounds` (integer cross-multiplied bounds `7·10⁵ < 86·8160` etc. verified by hand); 4×4 witness `J` eigenpairs 1/3, 1/4 match Python/C.
- **Family 6 (cadence/duty/resolvent, ~2000–2800):** square-free AM-GM identities, exact rational excesses, saturated boundary `duty_boundary_strict_opt`, κ-monotonicity trio; `resolvent_gap_identity`, `resolvent_nonzero_off_gap` (two-sided inverses, `d1,d2>0`), `resolvent_commutator_identity`, `resolvent_commute_iff`, 2×2/4×4 witnesses — commutator blocks `[H_blk,H_off]_AB = [[-1,2],[1,2]]`, `[R,S]_AB = [[-65,80],[65,80]]` match certificate.
- **Family 7 (Schmitt/bond, ~2800–3560):** `ceilDivPos_spec/unique`, zero-waste, Lipschitz telescoping, `schmitt_min_sleep_dwell`/`schmitt_sleep_dwell_sharp`/`schmitt_min_awake_dwell`, chatter vs single-flip on `oscVal`, `schmitt_witnesses` (K=3 both for gap 5 and exact-divisibility 6); `bond_foster_trace_general` (`tr(P)=d·r`), `bond_incidence_injective`, `bond_projector_idempotent`, sensitivity Z-matrix + energy identity + PSD, diamond witness `f=(46,60,36,62,60)/88`, row-0 `(1932,-1176,-72,-36,-648)`, bridge control.
- **Family 8 (torpor, ~3560–4105):** `torpor_passive_*`, `torpor_blind_*`, `torpor_active_*` all derived from `WtNormalEq` via `wt_lhs_injective`; barrier theorem assembles all four regimes; witness values (transfer 5/7, distortions 16/9 vs 16/49, gap 640/441 = 2×320/441, null drop 64/9) match certificate exactly.
- **Python/C/mutants:** exact `int`/`Fraction` only, `require()` instead of `assert`, byte-identical JSON emission verified by `check.sh` `cmp`; 100/100 mutants, 20 categories, Python↔C name/category parity confirmed entry-by-entry.
- **Hygiene/attribution/README:** no private paths, credentials, or vendor/AI mentions in any of the 12 files; Elmeligy–Pashine–Schwarz (arXiv:2611.22070) explicitly credited as prior art for the Foster/bond-Laplacian law; Larkin & Heller (1999) caveat preserved alongside Daan et al. (1991), Trachsel et al. (1991), Pimentel et al. (2016), Raccuglia et al. (2019); README explicitly discloses what is outside the formal statements (rational solution existence, uniform-routing probability model, inverse-symmetry derivation) and the WT-class scope boundary of the torpor barrier.