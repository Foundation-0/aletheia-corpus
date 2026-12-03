# `EXP-Q131` Pure-`Init` Lean 4.36.0 Physics Theorem Pack — Stage-1 Verification Report

- **Track / Experiment:** `Track S263` / `EXP-Q131` (`pure_init_physics_theorems`)
- **Status:** `PASS` (`overall_pass = True`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`packages = []`, `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`)
- **Verification Mode:** `live_lean_4_36_0` (`in_script_live_lean`)
- **Payload SHA-256:** `671d0fd0e9db370ac67cb89b566cf9abb36f8cddf0f61ead7f8c1651fcaee513`
- **Verifier Script SHA-256:** `5c4d7ccb86f2b3b45ce4928e1623c07caf9c95b1bab687c73dbf896eff543d97`

## 1. Kill-Gate Summary

| Gate | Result |
|---|---|
| `KG_Q131_1_PURE_INIT_LIVE_BUILD` | `PASS` |
| `KG_Q131_2_AXIOM_LEDGER_CONSTRUCTIVE` | `PASS` |
| `KG_Q131_3_W4_OBS_2_MILESTONES_COMPLETE` | `PASS` |
| `KG_Q131_4_EXACT_FRACTION_ORACLE_PARITY` | `PASS` |
| `KG_Q131_5_R5_CONTROLS_AND_HYGIENE` | `PASS` |

## 2. Live Lean 4.36.0 Declaration & Axiom Ledger

- **Total Public Declarations Audited (1-to-1 `VerifyAxioms.lean`):** `506`
- **Zero-Axiom Public Declarations:** `120`
- **Full-Environment `Lean.collectAxioms` Constants (`PhysicsPack*`):** `1063` total (`736` non-internal, `341` zero-axiom, `0` forbidden, `0` milestone kind mismatches)
- **Live Kernel-Pinned Milestone Signatures:** `22` (`passed = True`)
- **Axioms Observed Across Entire Pack:** `['Quot.sound', 'propext']` (public decl counts: `{'Quot.sound': 382, 'propext': 385}`)
- **Forbidden Axioms (`Classical.choice`, `sorryAx`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`):** `0`

| Module | Public Decls | SHA-256 |
|---|---:|---|
| `PhysicsPack.lean` | `0` | `4a571f4cd71382d52a0753d8305291834415091bbe5b73df9def75a1a5153c4e` |
| `PhysicsPack/RatQ.lean` | `217` | `f9a6d977d21b27d2ab80f44291096f6e48eab397b2dccf678cab861d62e1035f` |
| `PhysicsPack/TangentAlgebra.lean` | `95` | `e8d8136423b262ef9e47ddf9d6ae37c5e23714a0e15ba9fcc3dc1ed85af58acf` |
| `PhysicsPack/Bogomolny.lean` | `62` | `c7ed628136d0baec132b0c6909a8a425f488e9bfa4578cf744a84d575481932d` |
| `PhysicsPack/LogBounds.lean` | `99` | `052611ebf5f080c877558395268fc8937b5bece7bfb358639abd452abc22a562` |
| `PhysicsPack/CycleRate.lean` | `33` | `810f4dd7b22b657f4b20433abf5c0df643fd8b7b26384db87a8da57afdcf75d5` |

## 3. `W4-OBS-2` Formalization Gap Closures

1. **`TangentAlgebra.lean` (`lean-adiabatic-theorem` & `lean-qi-fidelity-v2`):** Exact noncommutative Lie commutator, Jacobi identity, Kato projection tangent algebra (`P D P = 0`, `[[D, P], P] = D`, uniqueness of off-diagonal lift), reduced-resolvent uniqueness & Sylvester adiabatic equation `[H, R D P - P D R] = D`, arbitrary-dimension `Mat n` over `RatQ` with finite-matrix trace cyclic & orthogonal invariance, explicit proof of `n = 1` projection collapse (`proj_n1_trivial`), and concrete non-degenerate `n = 2` Kato & `n = 3` Lie witnesses.
2. **`Bogomolny.lean` (`lean-abelian-higgs-vortices`):** Exact arbitrary-lattice Bogomolny splitting (`E = ||D_±||^2 ± Q >= |Q|`, saturation iff self-dual / anti-self-dual), arbitrary-length discrete 1D chain telescoping boundary charge (`Q = phi_n^2 - phi_0^2`) with exact BPS soliton family `phi_k = 3^k phi_0` (`n = 3 -> E = Q = 728`), and division-free 2D Abelian-Higgs Bogomolny identity over any `CommDerivRing` (zero decay hypotheses), witnessed by the genuine bivariate ring `Poly2D` (`RatQ[[x, y]]`) where `dx (dy phi1) = dy (dx phi1) != 0`, `magField != 0`, all four `covD* != 0`, `1 - |phi|^2 != 0`, `curlCurrent != 0`, and both `.pos`/`.neg` identities hold.
3. **`LogBounds.lean` (`bb84-capacity-threshold-v2` & entropy core):** Formal Pure-`Init` `LogModel` interface (`log_one`, `log_mul`, `log_le_sub_one`, `archimedean_le`) with constructive Bernoulli-limit witness `canonicalLogModel : LogModel` (provable non-vacuity, `0` `Classical.choice`), universal secant bridges, exact weighted Cauchy-Schwarz over `RatQ`, end-to-end `LogModel` Padé `[1,1]` & `atanh` rational enclosures (`log 2 in [842/1215, 23581/34020]`, width `1/6804`; `log 3 in [263/240, 923/840]`; `3 = (3/2)^2 * (4/3)` => `log 9 in [11/6, 8/3]`), unconditional `LogModel` Gibbs & full Pinsker (`(1/2)||p-q||_1^2 <= sum 3(p_i-q_i)^2/(2p_i+4q_i) <= klDiv L p q`, zero free `hy` hypothesis), unconditional Jeffreys-Pinsker, and Bernoulli witness (`1/8 < 9/70 <= klDiv L p q`).
4. **`CycleRate.lean` (`lean-tur-steady-state` + discrete-time obstruction):** Exact continuous-time quadratic & full two-step `LogModel` TUR (`2 <J>^2 <= V_d Sigma_quad <= V_d • Sigma_log` for every `L : LogModel`, zero free `y`), proved stationary distribution uniqueness `pi_i = 1/n` on arbitrary `n >= 2` uniform rings with ZERO baked `pi`, exact TUR saturation on every `n >= 2` ring, forward `kolmogorov_cycle_criterion` for arbitrary positive weights + bidirectional `kolmogorov_cycle_criterion_iff` for strictly positive rate matrices (`w i j > 0`) & telescoping potential invariance, PLUS exact discrete-time corrected identity `(Var_DT + mu^2) Sigma_quad = 2 mu^2` and unconditional strict factor-2 discrete-time obstruction over every `L : LogModel` (zero free `log9` parameter: `p+ = 9/10, p- = 1/10 => 0 < Sigma_DT` and `Var_DT • Sigma_DT <= 96/125 < 32/25 = 2 mu^2`).

## 4. R5 Negative/Tamper Controls & Hygiene

- **R5 Controls Passed:** `22 / 22`
- **Hygiene Source Files Scanned (+ sealed outputs):** `11` (`0` `.lake/`, `0` `__pycache__/`, `0` ELF, `0` symlinks, `0` CRLF, `0` host-path leaks)

| Control | Expected Code | Observed Code | Status |
|---|---|---|---|
| `R5_01_FORBIDDEN_CLASSICAL_CHOICE` | `FORBIDDEN_AXIOM` | `FORBIDDEN_AXIOM` | `PASS` |
| `R5_02_FORBIDDEN_SORRY_AND_REDUCE_BOOL` | `FORBIDDEN_AXIOM` | `FORBIDDEN_AXIOM` | `PASS` |
| `R5_03_MISSING_DECL_IN_VERIFY_AXIOMS` | `DECL_COVERAGE_MISMATCH` | `DECL_COVERAGE_MISMATCH` | `PASS` |
| `R5_04_DUPLICATE_DECL_IN_VERIFY_AXIOMS` | `DECL_COVERAGE_MISMATCH` | `DECL_COVERAGE_MISMATCH` | `PASS` |
| `R5_05_NONEMPTY_LAKE_MANIFEST_PACKAGES` | `NONEMPTY_PACKAGES` | `NONEMPTY_PACKAGES` | `PASS` |
| `R5_06_FORBIDDEN_LAKEFILE_REQUIRE` | `LAKEFILE_SCHEMA_ERROR` | `LAKEFILE_SCHEMA_ERROR` | `PASS` |
| `R5_07_FORBIDDEN_LEAN_SYNTAX_AND_IMPORT` | `FORBIDDEN_LEAN_SYNTAX` | `FORBIDDEN_LEAN_SYNTAX` | `PASS` |
| `R5_07B_FORBIDDEN_NON_INIT_IMPORT` | `FORBIDDEN_IMPORT` | `FORBIDDEN_IMPORT` | `PASS` |
| `R5_08_STRICT_JSON_DUP_KEY` | `STRICT_JSON_ERROR` | `STRICT_JSON_ERROR` | `PASS` |
| `R5_08B_STRICT_JSON_UNDERFLOW_AND_NEG_ZERO` | `STRICT_JSON_ERROR` | `STRICT_JSON_ERROR` | `PASS` |
| `R5_09_SYMLINK_NOFOLLOW_REJECTION` | `SYMLINK_REJECTED` | `SYMLINK_REJECTED` | `PASS` |
| `R5_10_VERDICT_TAMPER_DETECTION` | `VERDICT_DRIFT` | `VERDICT_DRIFT` | `PASS` |
| `R5_11_LIVE_LEAN_REJECTS_FALSE_PROOF` | `LIVE_LEAN_NONZERO_RC` | `RC_1` | `PASS` |
| `R5_12_DISCRETE_TIME_TUR_OBSTRUCTION` | `DISCRETE_TUR_FACTOR2_VIOLATED` | `DISCRETE_TUR_FACTOR2_VIOLATED` | `PASS` |
| `R5_13_NON_STATIONARY_RING_REJECTED` | `RING_NON_STATIONARY` | `RING_NON_STATIONARY` | `PASS` |
| `R5_14_NON_BPS_BOGOMOLNY_EXCESS` | `BOGOMOLNY_NOT_SATURATED` | `BOGOMOLNY_NOT_SATURATED` | `PASS` |
| `R5_15_INDENTED_CLASSICAL_EM_BYPASS` | `FORBIDDEN_LEAN_SYNTAX` | `FORBIDDEN_LEAN_SYNTAX` | `PASS` |
| `R5_16_INTERPOLATED_STRING_SORRY_BYPASS` | `FORBIDDEN_LEAN_SYNTAX` | `FORBIDDEN_LEAN_SYNTAX` | `PASS` |
| `R5_17_VARIABLE_INSTANCE_AND_ROOT_DECL` | `DECL_COVERAGE_MISMATCH` | `DECL_COVERAGE_MISMATCH` | `PASS` |
| `R5_18_MILESTONE_TYPE_TAMPER_REJECTED` | `LIVE_LEAN_TYPE_NONZERO_RC` | `RC_1` | `PASS` |
| `R5_19_MODIFIED_MIDFILE_MULTI_IMPORT` | `FORBIDDEN_IMPORT` | `FORBIDDEN_IMPORT` | `PASS` |
| `R5_20_STANDALONE_WARNING_AND_ENV_FORBIDDEN` | `FORBIDDEN_AXIOM` | `FORBIDDEN_AXIOM` | `PASS` |
