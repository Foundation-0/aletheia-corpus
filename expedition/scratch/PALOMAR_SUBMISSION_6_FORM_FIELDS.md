# Palomar Registry Submission #6 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository (Original Provenance & Full Git History Preserved):** `https://github.com/Foundation-0/math0` *(branch `palomar/strassen-converse` branched directly off `f4331b22e0d04e86fdf0863d43276fcff5f7b0ec` PR `#106` merge commit, preserving original `2026-12-13` discovery commit `3f92aaac0f61d024afe4b95bfe074c9d70dfcb5c` in `git log`)*
**Submission Commit SHA:** `7de84f70e81c5034dd36358c085ca7a14d7758ab`
**Project Directory:** `studies/strassen-positivstellensatz-converse`
**Palomar Preflight CI on `palomar/strassen-converse` (100% GREEN, `status: "pass"`, 0 warnings, 0 errors):** `https://github.com/Foundation-0/math0/actions/runs/49500920723`
**Self-Contained Repo CI on `palomar/strassen-converse` (`scripts/check.sh`, 100% GREEN):** `https://github.com/Foundation-0/math0/actions/runs/49500920171`

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/math0` |
| **Commit** | `7de84f70e81c5034dd36358c085ca7a14d7758ab` |
| **Comparator configuration** | `studies/strassen-positivstellensatz-converse/comparator.json` |
| **Project directory** | `studies/strassen-positivstellensatz-converse` |
| **Formalization metadata** | `studies/strassen-positivstellensatz-converse/formalization.yaml` |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies) formalisation of constructive rational Farkas duality and exact finite-profile, finite-move-cone, and fixed finite-power catalytic Strassen Positivstellensatz converses. Every theorem in Challenge.lean is stated directly over Lean's core Init types (Nat, Int, Rat, Fin, Bool) with no custom number encoding in the public interface; an internal constructive proof core over unreduced rationals (four modules, 260 authored theorems / 1,016 kernel declarations) uses strictly [propext, Quot.sound] with zero Classical.choice, and a verified ordered-field isomorphism bridges it to Init Rat (introducing Classical.choice on 19 of the 20 exported theorems via Lean's core Rat library). The formalisation proves rational spectral soundness for catalytic and asymptotically amortised domination on arbitrary preordered semirings, certified rational Fourier-Motzkin elimination giving strong Farkas dichotomy, conic duality, and cleared-denominator natural-cone duality, and exact spectral classifications and Positivstellensatz converses on N[Z/2Z], N^4, finite catalytic move cones, and arbitrary fixed Kronecker powers r : Nat. It also includes kernel-checked rank-7 (Strassen) and rank-8 (naive) 2 x 2 matrix-multiplication factorisations with strict power separation 7^k < 8^k, exact Boolean Kronecker-identity sum-rank additivity at derange3 = J_3 - I_3, a sharp two-move Pareto boundary, and five obstructions isolating necessity of the catalyst, catalyst positivity, nonnegativity, submultiplicativity, and rational scaling. Every converse here is strictly for finite-dimensional profiles, finite rational move cones, and fixed finite powers; Strassen's infinite-dimensional real asymptotic spectrum theorem for abstract tensor semirings is not proved, and classical Farkas duality and Strassen's rank-7 decomposition carry no claim of priority beyond this formal presentation.
```

*Reference outside the Notes box (do not paste): submitted from `Foundation-0/math0` on branch `palomar/strassen-converse`; 20 audited theorems, Apache-2.0, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]` (`concrete_semirings_valid` uses `[propext, Quot.sound]`; all 1,016 kernel declarations across the 4 constructive core modules use strictly `[propext, Quot.sound]` with zero `Classical.choice`). Scope details are in the project `README.md` and `formalization.yaml`.*
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49500920723
- Self-contained CI: https://github.com/Foundation-0/math0/actions/runs/49500920171

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `Finite-Profile Catalytic Strassen Positivstellensatz Converse and Constructive Rational Farkas Duality`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`, `9` `.lean` `module` files checked, `module_required: true`, package source `465,259` bytes)
- **Classification:** arXiv `["math.AC", "math.CO", "math.OC", "cs.CC"]`; MSC 2020 `["15A39", "15A69", "16Y60", "68Q17", "90C05", "68V20"]`
- **Challenge File:** `studies/strassen-positivstellensatz-converse/Challenge.lean` — `280` lines, `19,663` bytes (strictly under Palomar's `<= 300` lines / `<= 32 KiB` auditability soft cap), SHA-256 `d9f24ff691a23eef66c476591d5b4c607250126f75324f29ef7eecf89b2c8694` (`canonical_olean_sha256: 9e77ba03f33c78b2482d293631fccd5354fd9ac2267dec8283ab5e2d8f47702e`)
- **Solution File:** `studies/strassen-positivstellensatz-converse/Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `d4fccf9462fc6a86ffa9a64066d7b3f2ab63296740655c1bbcfb3ccaf50b6fe0`
- **Comparator Config:** `studies/strassen-positivstellensatz-converse/comparator.json` — SHA-256 `d5273b5950b7ebf1240ed94f81f8a82d70e3485ef7326a01fba1809aca08a2a9`
- **Formalization Metadata:** `studies/strassen-positivstellensatz-converse/formalization.yaml` — SHA-256 `77e9bb44cc8c93a33aa88b60638974bd4326b580a991a10b8cb52f0f94748b3c`
- **Actual Axioms Used:**
  - `StrassenConverse.concrete_semirings_valid`: `[propext, Quot.sound]` (zero `Classical.choice`)
  - Remaining 19 exported theorems in `StrassenConverse.*`: `[propext, Classical.choice, Quot.sound]` (where `Classical.choice` enters solely through Lean's core `Init.Data.Rat` arithmetic in the `RatQ ≃ Rat` bridge)
  - All `1,016` kernel declarations (`260` authored theorems) across the 4 constructive core modules (`RatQ`, `FarkasStrong`, `StrassenConverse`, `SumOrGapStrassenBraid`): strictly `[propext, Quot.sound]` (`0` `Classical.choice`); all `1,410` local kernel declarations (`373` authored theorems) across all 7 modules strictly within `[propext, Classical.choice, Quot.sound]`
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `comparator` + `leanchecker --fresh Solution`), `con-ron --jobs=2 --verified` (`3,355` declarations accepted, `rc=0`), `nanoda_bin` (`accepted`, `rc=0`)
- **Independent Arithmetic, Mutation, C11 & Hygiene Audits:** 3-mode Python R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=0`), `24/24` semantic mutants killed, C11 `-O3` and ASan/UBSan parity byte-identical SHA-256 `9639073025227ef1ad06f8e03d2ba1c3b6070ade9d16d139d858c167342c9281` matching `certificate.json`; `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`25` tracked files, `0` leaks, `0` bare `assert`s, `0` host paths, `0` internal IDs, `0` AI names); `--lean-audit --allow-project-import StrassenPositivstellensatz` = `PASS` (`0` findings); blinded external RO sharpness audit = `PASS_WITH_MINOR_NOTES` (`0` blockers; 1 actionable clarity note resolved prior to commit)

### All 20 Audited Theorems (`comparator.json`, Namespace `StrassenConverse`)

1. `StrassenConverse.concrete_semirings_valid` — verifies preordered commutative semiring axioms for both `Z2Semiring.ops` (`N[Z/2Z]`) and `TensorProfile.ops` (`N^4`)
2. `StrassenConverse.catalytic_obstruction_sound` — general catalytic soundness: `x · z ≤ y · z` and `0 < φ(z)` imply `φ(x) ≤ φ(y)` for every rational spectral point `φ`
3. `StrassenConverse.single_power_catalyst_sound` — single-power catalytic soundness: `x^n · z ≤ y^n · z` (`n ≥ 1`, `0 < φ(z)`) implies `φ(x) ≤ φ(y)`
4. `StrassenConverse.asymptotic_amortization_sound` — asymptotic amortisation soundness: `∀ n ≥ 1, x^n · z ≤ y^n · w` (`0 < φ(z)`) implies `φ(x) ≤ φ(y)` via rational Bernoulli scaling
5. `StrassenConverse.farkas_strong_dichotomy` — strong rational Farkas dichotomy: `(FarkasPrimal A b ∨ FarkasDual A b) ∧ ¬ (FarkasPrimal A b ∧ FarkasDual A b)` via certified Fourier-Motzkin elimination
6. `StrassenConverse.farkas_iff_not_dual` — exact equivalence `FarkasPrimal A b ↔ ¬ FarkasDual A b`
7. `StrassenConverse.conic_farkas_duality` — nonnegative rational conic Farkas equivalence and dichotomy `ConicCertificate M c ↔ ¬ ConicSeparator M c`
8. `StrassenConverse.nat_cone_farkas_duality` — denominator-cleared natural-cone catalytic duality `NatCatalyticCert u v x y ↔ ¬ NatConeSeparator u v x y`
9. `StrassenConverse.z2_spectral_classification` — uniqueness of the rational spectral point on `N[Z/2Z]`: `φ(a, b) = a + b`
10. `StrassenConverse.z2_catalytic_positivstellensatz_converse` — exact catalytic and all-power Positivstellensatz converse on `N[Z/2Z]` with uniform catalyst `(1, 1)`
11. `StrassenConverse.tensor_spectral_classification` — complete rational spectral classification on `N^4`: every rational spectral point is one of the 4 coordinate projections `j : Fin 4`
12. `StrassenConverse.tensor_positivstellensatz_converse` — exact Positivstellensatz converse on `N^4` linking spectral domination, direct domination, and asymptotically amortised domination
13. `StrassenConverse.catalytic_cone_positivstellensatz` — exact finite-move-cone catalytic Positivstellensatz equivalence and dichotomy on `TensorProfile`
14. `StrassenConverse.finite_power_catalytic_positivstellensatz` — fixed finite-power (`r : Nat`) catalytic move-cone Positivstellensatz converse on `TensorProfile`
15. `StrassenConverse.mm222_rank_certificates_and_powers` — kernel-checked rank-7 (Strassen) and rank-8 (naive) 2 x 2 matrix-multiplication factorisations with universal bilinear identity, spectral bound `φ(mm222) ≤ 7`, and strict power separation `7^k < 8^k` (`k = 3, 4, 5` evaluated explicitly)
16. `StrassenConverse.boolean_kron_id_rank_additive_and_derange3` — exact Boolean rectangle-partition sum-rank additivity under `I_N ⊗ B`, instantiated at `derange3 = J_3 - I_3` (`weight = 6N`, `rank = 3N`, exact linearity of `φ`)
17. `StrassenConverse.two_move_pareto_boundary` — exact two-move catalytic Pareto threshold `CatalyticConeDom ↔ 19 ≤ a ∧ 19 ≤ b`, with explicit feasible `(19, 19)` certificate and infeasible `(18, 18)` spectral separator
18. `StrassenConverse.z2_parity_and_zero_catalyst_obstructions` — sharpness obstructions showing (i) `N[Z/2Z]` odd powers fail without catalyst `(1, 1)` and (ii) a zero-coordinate catalyst `(1, 1, 1, 0)` collapses strict spectral separation
19. `StrassenConverse.signed_and_nonsubmult_obstructions` — sharpness obstructions showing (i) the signed ring homomorphism `a - b` violates monotonicity and squaring and (ii) the non-submultiplicative coordinate average reverses order between `r = 3` and `r = 4`
20. `StrassenConverse.farkas_scaling_necessity_and_boundary_obstruction` — sharpness obstructions showing (i) unit-scale (`d = 1`) integer combinations fail while scaled catalytic domination holds (`d = 2`) and (ii) the boundary pair `(0, 0, 0, 2)` vs `(1, 1, 1, 0)` admits an explicit spectral separator
