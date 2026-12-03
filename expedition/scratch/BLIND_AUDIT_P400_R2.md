# Independent Adversarial Audit — `EXP-P400-BECKMANN-BBP-EXACT`

**Scope:** All 14 files (5,808 lines) read in full via ≤450-line slices; every theorem, gate, test, and reported number checked line-by-line and by hand arithmetic. Read-only: I could not execute Lean/Python/`aletheia mutate`, so compilation RC=0, the SHA-256 lock, and mutation runs are assessed by cross-artifact consistency and logic, not re-execution (noted where relevant).

## 1. Verdict & Severity Counts

**REVISE** — `P0: 0 | P1: 1 | P2: 3`

The formalization (82/82 theorems), the exact-ℚ Part A/B verifier, the spectral gate, and the recorded numbers are mathematically sound and mutually consistent. One P1 blocks a clean PASS: the headline LoRA-benchmark code path has **zero regression-test coverage**, which contradicts the REPORT's claim of 100% mutation kill "via `test_p400.py`."

## 2. Enumerated Findings

### P0 — None.

### P1
**P1-1 — Benchmark core untested; 100% mutation-kill claim unsubstantiated.**
- **Cite:** `test_p400.py:1139` (`main` runs only the 6 `test_*` functions); `verify_p400.py:921` (`run_part_b_lora_benchmark`), `:800` (`_run_lora_arm`), `:747/:759/:766/:789` (`_ortho_basis`, `_student_t_unit_var`, `_compose_lora_delta`, `_frob_mse`); claim at `REPORT.md:115` ("`aletheia mutate` via `test_p400.py` … `verify_p400.py` 90/90 killed (100.0%)") and `REPORT.md:20`.
- **Mechanism:** Grep confirms `test_p400.py` never calls `run_part_b_lora_benchmark`/`run_verification`/`_run_lora_arm` (the only `overfit_arms`/`null_arms` hits at `:770/:785` are a mock payload for the parity test). These functions are reachable only from `main()`, which no test invokes. A semantic mutant inside the benchmark simulation therefore produces no observable change in the suite and cannot be killed by it.
- **Impact:** The preregistered KG-R5 guarantee ("100.0% mutant kill rate on `verify_p400.py`") is not reproducible from the provided artifacts for ~6 benchmark functions — the very code that produces the headline 45.6×/46.4× results. The primary KG-B result is still supported by the fail-closed `run_verification` that generated `results.json`, but the mutation-kill metric and regression protection are unsupported as stated.
- **Fix:** Add a test invoking `run_part_b_lora_benchmark()` asserting the exact preregistered structure (2 overfit arms seeds 40001/40002; 5 nulls 40101/40102/40103/40201/40301), gate thresholds (`armed/stopped`, `stop_step<120`, ratio `<0.50`, `|peak−best|≤25`, 0 false triggers), and two-run determinism; or disclose the actual mutation oracle and re-run. (Cannot be confirmed either way read-only.)

### P2
**P2-1 — `evaluate_kg_b_arms` not self-defending on arm cardinality/identity.**
- **Cite:** `verify_p400.py:883`.
- **Mechanism:** Unlike `evaluate_kg_a` (which asserts 5 instances / 4 cyclic), this gate iterates whatever lists it is given and returns `kg_b_benchmark_pass=True` even for empty/truncated lists; it checks no seed/name/count. The real caller hardcodes 2+5 arms, so recorded results are unaffected.
- **Fix:** Add `require_ok(len(overfit_arms)==2 …)`, `len(null_arms)==5`, and seed/name checks.

**P2-2 — Subcritical bulk sticking claimed "verified computationally" but not gated.**
- **Cite:** `verify_p400.py:679-682` (subcritical branch only counts steps / records crossing); claim at `Spec.lean:1402` and `REPORT.md` §2.2.
- **Mechanism:** The trajectory never asserts `rec["lambda_bbp"] == rec["lambda_plus"]` on the 69 subcritical steps; only the `theta==s` boundary is unit-tested (`test_p400.py:~905`). The property holds by construction in `bbp_exact_q` but is not gated across the trajectory as the docstring states.
- **Fix:** Add `require_ok(rec["lambda_bbp"] == rec["lambda_plus"], "BBP_SUBCRITICAL_STICKING_FAILED", …)` in the subcritical branch (and a `theta<s` unit test), or soften the docstring.

**P2-3 — Witness docstring advertises a conjunct the theorem does not prove.**
- **Cite:** `Spec.lean:1012` (docstring "… zero gap, `1`-Lipschitz") vs statement `:1013-1017`.
- **Mechanism:** `witness_cycle4_strong_duality` proves cost=4, dual=4, equality, and divergence feasibility — no Lipschitz conjunct. The property is true of `cycle4Phi`/`cycle4OptFlow` and decidable, but is not in the proven statement.
- **Fix:** Add the `1`-Lipschitz conjunct (provable by `decide`) or drop it from the docstring.

## 3. Theorem Verification Matrix (82/82; all names match `VerifyAxioms.lean` 1:1, incl. primes)

**Core sum/order lemmas (31) — all OK, Pure-`Init`:**
| # | Theorem (line) | Note |
|---|---|---|
|1|`sumList_nil` (54)|rfl; nil sum=0 ✓|
|2|`sumList_cons` (56)|rfl; cons unfolding ✓|
|3|`sumList_append` (59)|induction+omega ✓|
|4|`sumList_add` (70)|pointwise add distributes ✓|
|5|`sumList_sub` (80)|pointwise sub distributes ✓|
|6|`sumList_neg` (90)|neg distributes ✓|
|7|`sumList_mul_left` (99)|scalar pulls out ✓|
|8|`sumList_zero` (109)|zero function sums 0 ✓|
|9|`sumList_congr` (117)|pointwise eq on members ✓|
|10|`sumList_map` (128)|map reindex ✓|
|11|`sumList_nonneg` (136)|nonneg terms → nonneg sum ✓|
|12|`sumList_eq_zero_iff_of_nonneg` (148)|nonneg sum=0 ↔ all zero ✓|
|13|`sumList_le_of_le` (177)|pointwise ≤ → sum ≤ ✓|
|14|`sumList_lt_of_le_exists_lt` (189)|≤ everywhere + < somewhere → strict ✓|
|15|`sumList_indicator_not_mem` (221)|absent index → 0 ✓|
|16|`sumList_indicator_nodup` (237)|Nodup + mem → picks g u ✓|
|17|`intAbs_nonneg` (268)|split+omega ✓|
|18|`intAbs_eq_of_nonneg` (272)|✓|
|19|`intAbs_eq_of_neg` (278)|✓|
|20|`intSign_pos` (284)|✓|
|21|`intSign_neg` (290)|✓|
|22|`intSign_zero` (296)|rfl ✓|
|23|`sq_nonneg` (300)|case split, mul_nonneg ✓|
|24|`sq_pos_of_ne_zero` (309)|✓|
|25|`sq_pos_iff` (318)|✓|
|26|`sq_add` (326)|(x+y)² expansion ✓|
|27|`sq_sub` (337)|(x−y)² expansion ✓|
|28|`mul_eq_zero_iff` (348)|Int.mul_eq_zero ✓|
|29|`mul_le_mul_of_nonneg_right'` (350)|primed; monotone ×nonneg ✓|
|30|`mul_lt_mul_of_pos_right'` (356)|primed; strict ×pos ✓|
|31|`mul_lt_mul_of_pos_left'` (362)|primed; strict ×pos left ✓|

**Part A — Beckmann/Hodge/Farkas (30) — all OK:**
| # | Theorem (line) | Note |
|---|---|---|
|32|`edge_adjoint_eq` (429)|indicator sums → grad·flux; Nodup+endpoints ✓|
|33|`beckmann_adjoint_eq` (456)|⟨φ,div F⟩=⟨grad φ,F⟩; induction ✓|
|34|`beckmann_adjoint_fwd` (483)|forward grad sign flip ✓|
|35|`div_sum_zero` (496)|φ=1 → total div 0 ✓|
|36|`beckmann_impossibility_of_mass_mismatch` (515)|mass≠ → no feasible flow ✓|
|37|`hodge_orthogonality_grad_ker_div` (528)|IsCycle → ⟨grad φ,C⟩=0 ✓|
|38|`divAt_append` (538)|div additive over ++ ✓|
|39|`beckmann_flow_add_cycle_feasible` (543)|F++C feasible, pairing unchanged ✓|
|40|`hodge_dirichlet_pythagoras` (575)|ν·r∈ker div → E_tot=E_grad+E_rot; cross term=0 ✓|
|41|`hodge_dirichlet_min_of_nonneg` (604)|ν≥0 → gradient minimal ✓|
|42|`edgeSlack_nonneg` (615)|Lip bounds → slack≥0 ✓|
|43|`edgeSlack_eq_zero_iff` (635)|slack=0 ↔ active saturation (bounds unused, iff unconditional) ✓|
|44|`beckmann_duality_gap_eq_totalSlack` (681)|L·cost−dual=Σ slack ✓|
|45|`beckmann_weak_duality_scaled` (701)|dual ≤ L·cost ✓|
|46|`beckmann_weak_duality_unit` (712)|L=1 specialization ✓|
|47|`beckmann_complementary_slackness_scaled_iff` (721)|gap=0 ↔ all active saturate ✓|
|48|`beckmann_complementary_slackness_unit_iff` (742)|unit version ✓|
|49|`beckmann_hitting_time_saturation_iff` (761)|sign(f)·gradFwd τ=−1 ↔ saturation ✓|
|50|`beckmann_optimal_of_tight_dual` (797)|tight dual → cost F ≤ cost F′ (F′ feasible+Lip) ✓|
|51|`beckmann_optimal_on_graph_of_tight_dual` (808)|SupportedOn E + graph-Lip → global over E; airtight, correctly scoped ✓|
|52|`divAt_subOf` (836)|div(f−c)=div f−div c per paired arc ✓|
|53|`allIn_subOf_of_flowOf` (847)|subtraction preserves endpoints ✓|
|54|`intAbs_sub_lt_of_sign_aligned_lt_twice` (868)|c≠0, sign=, |c|<2|f| → |f−c|<|f|; genuine derivation ✓|
|55|`intAbs_sub_lt_of_bounded_sign_aligned_ne_zero` (905)|bounded sign-aligned ≠0 → strict drop ✓|
|56|`intAbs_sub_le_of_bounded_sign_aligned` (926)|non-strict version ✓|
|57|`beckmann_cycle_subtraction_strict_improvement` (939)|FlowCyclePair pairing + per-arc bound + ∃≠0 → feasible & strict Σ drop ✓|
|58|`cycle4Vertices_nodup` (965)|[0,1,2,3] Nodup ✓|
|59|`witness_cycle4_strong_duality` (1013)|cost=dual=4, div feasible ✓ (docstring Lipschitz conjunct absent → P2-3)|
|60|`witness_cycle4_curl_suboptimal` (1034)|unit cycle div-free, ⟨grad φ,C⟩=0, cost 4<8 ✓|
|61|`witness_bridge_two_cycles_strong_duality` (1066)|cost=dual=6, div feasible ✓|

**Part B — exact-ℚ BBP algebra (21) — all OK:**
| # | Theorem (line) | Note |
|---|---|---|
|62|`bbp_supercritical_gap_identity` (1095)|(1+θ)(θ+s²)−θ(1+s)²=(θ−s)²; all Int ✓|
|63|`bbp_supercritical_gap_nonneg` (1118)|square ≥0 ✓|
|64|`bbp_supercritical_gap_pos_iff` (1124)|>0 ↔ θ≠s ✓|
|65|`bbp_subcritical_sticking_boundary` (1137)|(1+s)(s+s²)=s(1+s)²; continuity at θ=s ✓|
|66|`bbp_monotone_difference_identity` (1146)|cleared λ_out diff=(t2−t1)(t1t2−s²) ✓|
|67|`bbp_monotone_supercritical` (1164)|t2>t1≥s>0 → strict increase ✓|
|68|`bbp_derivative_num_factor` (1174)|θ²−s²=(θ−s)(θ+s) ✓|
|69|`bbp_derivative_num_pos_iff` (1182)|θ,s>0: >0 ↔ s<θ ✓|
|70|`bbp_overlap_pos_iff` (1198)|θ²−γ>0 ↔ γ<θ² ✓|
|71|`bbp_left_overlap_bounds` (1205)|θ>s>0: numerator ∈(0, θ(θ+s²)) → (0,1) ✓|
|72|`bbp_right_overlap_bounds` (1216)|numerator <θ(θ+1) → (0,1) ✓|
|73|`bbp_left_overlap_monotone_identity` (1226)|cross-diff = g(t2−t1)(t1t2+t1+t2+g); verified ✓|
|74|`bbp_left_overlap_monotone` (1246)|t2>t1>0,s>0 → left overlap increasing ✓|
|75|`bbp_inverse_discriminant_factor` (1259)|(ρ−1−s²)²−4s²=(ρ−(1+s)²)(ρ−(1−s)²) ✓|
|76|`bbp_inverse_discriminant_pos_of_supercritical` (1290)|ρ>(1+s)²,s>0 → disc>0 ✓|
|77|`bbp_rat_supercritical_gap_identity` (1306)|(q+p)(pb²+qa²)−pq(b+a)²=(pb−aq)² ✓|
|78|`bbp_rat_supercritical_gap_pos_iff` (1324)|>0 ↔ pb≠aq ✓|
|79|`bbp_rat_overlap_pos_iff` (1337)|p,q,a,b>0: (pb)²−(aq)²>0 ↔ aq<pb ✓|
|80|`bbp_rat_monotone_identity` (1345)|cleared rational diff identity; verified ✓|
|81|`bbp_rat_monotone_supercritical` (1364)|θ2>θ1≥s>0 rational → strict; `_hp1` unused (harmless) ✓|
|82|`bbp_noise_inflation_reabsorption` (1403)|v2>v1>0, A/v2≥s → λ_out decay; supercritical-only, sticking deferred (→ P2-2) ✓|

**Compliance:** zero external packages (`lake-manifest.json` `"packages": []`), zero Mathlib/`Std`/`import` in `Spec.lean`; the sole forbidden-token grep hit is the header docstring comment (`Spec.lean:6`), not code. No `sorry/admit/axiom/opaque/native_decide/implemented_by/unsafe/ofReduceBool/trustCompiler/Classical.choice/Float/noncomputable`. `by_cases` is on decidable `Int` propositions (no Classical). Toolchain `v4.36.0`. `VerifyAxioms.lean` = 82 `#print axioms` lines, exact 1:1 name match (incl. the three primed `mul_*'` lemmas).

## 4. Verifier, Gate & Parity Summary

**`verify_p400.py` — Part A:** All preregistered KG-A clauses fail-closed: mass conservation, `div==mu0−mu1`, 1-Lipschitz, active-edge `b·grad τ=−1`, zero gap, Hodge `<grad φ*,c>=0`, strict cycle cost drop, weighted Dirichlet Pythagoras, length equality, vertex membership, unique IDs, no self-loops, `nu>0`. I recomputed all 5 instances by hand — `path_6` 25/6, `cycle_6` 15/4 (curl 25/4, drop 5/2, E 13+29/10=159/10), `grid_3x3` 32/5 (37/5, drop 1, 12+9/4=57/4), `bridge_two_cycles` 55/6 (23/2, drop 7/3, 21+14/3=77/3), `prism_6` 23/6 (29/6, drop 1, 21/2+50/27=667/54) — all match `results.json`/`REPORT.md`.

**Part B:** Trajectory gap identity uses the raw branch formula (`gap_branch=λ_out_branch−λ_plus`), so it is an algebraic identity valid at all 150 steps incl. subcritical — correct. Hand-verified: θ(9)=θ(10)=300/77 (strict `>` keeps first → peak 9), λ_peak=481429/92400, reabsorption 82 (θ(81)=450/899>½, θ(82)=24600/49961≤½), 81 supercritical / 69 subcritical. Benchmark gate enforces train-loss monotone ≤0.08, `stop_step<120`, ratio `<0.50`, `|peak−best|≤25`, and 0 false arms/stops on nulls; `overall_pass` correctly requires `KG_LEAN_LIVE` when `--live-lean`. (Gaps: P1-1, P2-1, P2-2.)

**JSON/Lean/R5:** Strict JSON rejects dup keys, NaN/±Inf, overflow `1e999`, nonzero-mantissa underflow `1e-999`; `-0.0` accepted (tested). `require_strict_int` uses `type(x) is int` (bool rejected). Lean lexer is length-preserving, handles nested `/- -/`, line comments, std/raw strings, escaped quotes, char literals vs identifier primes, and refuses unclosed comments. Axiom auditor: greedy regex handles primed names, exact 1:1 set + count, forbidden-axiom refusal, duplicate detection. Live runner: temp copy, GIT-sanitized env, timeouts, RC checks, error wrapping. R5: 24/24 domain-valid, non-tautological controls hit exact codes; `_expect_refusal` fail-closed (wrong code / unexpected exception / no refusal). Zero bare `assert`s; output hash-order-independent (`sort_keys`/`sorted`), per-arm seeded RNG; JSON→stdout, wall/RSS→stderr.

**`bbp_early_stop.py`:** Exact-ℚ oracle (Fraction-only, positivity guards), inverse-SNR round-trip, singularity-free MP-median quadrature+bisection, cyclic Jacobi (tau branches, fail-closed convergence), Gram transpose (n=max-dim, tested 9/6) and spectral-scale negative clamp (tested). Symmetry is validated within relative tolerance `1e-9·scale` (not bit-exact) — benign, since Gram inputs are exactly symmetric and the boundary is pinned by a test. Config defaults match the frozen prereg; gate state machine (arm/stop patience, peak tracking, bulk-inflation triple condition) matches prereg and is boundary-tested. `_require_finite_number` rejects bool/non-finite and catches `OverflowError` on `10**400`.

**`test_p400.py`:** Genuine boundary coverage (Lip ±1, slackness both signs, stop 119/120, ratio 0.499/0.50, |peak−best| 25/26, loss 0.08/0.081, symmetry-tol ==, Jacobi convergence ==, config edges, θ==s, inverse-SNR exact edge, odd/even median, zero spectrum, full gate state machine). No tautologies, no bare asserts, strict failure checks. **Exception:** the LoRA benchmark core is never exercised (P1-1).

**`results.json` ↔ `REPORT.md` ↔ `Spec.lean` parity:** All kill-gates true; 82 theorems (31/30/21), 11 zero-axiom; 24/24 R5; trajectory and all 7 benchmark rows match (ratios 0.021949/0.021550, 45.6×/46.4×, peaks 35, stops 40, best 30/29, null best-steps 127/107/57/1/1, max-r 3/3/0/1/0/1/0). Every `verify_report_parity` needle is present in `REPORT.md`. Prereg SHA `3f4f2169…` consistent across lock/REPORT/results (runtime-checked by tests; not recomputed read-only). `AUDIT_LOG.md` row 1 (78/78, 18/18) is the superseded pre-fix history; row 2 (82/82, 24/24) matches current state.

**Not verifiable read-only (disclosed, not findings):** Lean `lake build`/`leanchecker --fresh` RC=0 and the 11/5/66 axiom split (claimed, arithmetically consistent); SHA-256 recomputation; `aletheia mutate` 90/90 & 59/59 runs (the P1-1 concern is their substantiation via the provided suite); exact float `val_err` values (internally consistent, deterministically generated, not hand-recomputed). Clean-room boundary holds: stdlib-only imports, no hard-coded/fabricated outputs.

**Bottom line:** Sound mathematics and a genuinely fail-closed exact-ℚ verifier; resolve P1-1 (benchmark test coverage / mutation-kill substantiation) and the three P2 hardening/docstring items to reach PASS.
