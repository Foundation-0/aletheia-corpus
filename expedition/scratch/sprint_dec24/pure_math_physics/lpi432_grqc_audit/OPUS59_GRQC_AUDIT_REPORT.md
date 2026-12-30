# OPUS59: clean-room audit of `lukehutch/gr-qc` (Papers I–VI, 40 Lean files) and `lukehutch/matmul-9-ov-4`

ALETHEIA-SCOPE: pure-lean · 2026-12-30 · working dir `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi432_grqc_audit/`

- **Upstream:** `lukehutch/gr-qc` at `main@c49d9242af046267a0103ba405f46582332a1f7e`. The baseline was `886c8872a49253cd9d1da36baed13f50fabeaf40` (Dec 5).
- **License:** `null`, so all rights are reserved. Upstream text is cited by declaration name and equation label only. Every claim is paraphrased.
- **Clean-room code:** all scripts in this directory are our own and were written from first principles (see §3.5 for the overlap scan).

Classification legend, used throughout for Lean declarations:

| Class | Meaning |
|---|---|
| **G** | Genuine, nontrivial mathematics proved from Mathlib or core |
| **A** | True arithmetic or algebra; the physics exists only in the name or docstring |
| **C** | Conditional: the substantive claim enters as a hypothesis or structure field |
| **T** | Tautological, definitional or near-vacuous |

---

## 1. Executive verdict

1. **No axioms, `sorry`s or opaque postulates.** All 40 `.lean` files (29,607 lines) are free of them.
   - A code-only token scan found zero occurrences of each of the following: `axiom`, `sorry`, `admit`, `opaque`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` and `ofReduceBool`.
   - We built the six packages with Lean 4.36.0 and Mathlib `fc4f59e5`. Our own `collectAxioms` metaprogram then checked all **892 public theorems in 33 modules**.
   - Every footprint is a subset of {`propext`, `Classical.choice`, `Quot.sound`}. No theorem depends on `sorryAx`, `ofReduceBool` or any nonstandard axiom.
   - **The Lean is kernel-sound. The problem is what the Lean statements say, not whether they are proved.**
2. **The headline physics in gr-qc is not machine-proved.** It sits in hypotheses, definitions and docstrings.
   - In Paper VI outside the Glennie file, there are 101 declarations: **G 40 / A 15 / C 7 / T 39**. For the 42 `theorem`s alone: G 19 / A 13 / C 7 / T 3.
   - The genuine content is real octonion, Jordan and Clifford algebra, plus elementary analysis and Kraft/Gibbs inequalities.
   - The foundational claims have no real formal content behind them:
     - "Uncomputability of intelligence" is a propositional tautology over bare `Prop`s, with one assumed structure field.
     - There is no Gödel or Tarski content and no Martin-Löf randomness.
     - The Born rule appears only as a 4-cell table with marginal ½ and a functional-equation lemma.
     - "No 3+1D hypercomputation" is real inequalities plus first-order logic.
     - CTD and Stone's theorem appear only in docstrings.
   - For Papers I–V, the Dec 5 → Dec 30 delta adds genuine `HasDerivAt` and algebra proofs, but **moves no headline to "proved"**. H₀* = 68.7505 still appears nowhere in the Lean.
3. **Glennie G₈ in J₃(𝕆): the mathematics is correct, and the 4/27 bound is exact on the paper's family.** Our clean-room verifier uses only `int` and `Fraction`. It proves the bound exactly: **68/68 checks pass**.
   - G₈ vanishes identically on special Jordan algebras (H₃ over ℝ, ℂ, ℍ; H₄ over ℝ and ℍ; H₂(𝕆) = JSpin₉).
   - G₈ is nonzero on J₃(𝕆).
   - The rational witness gives exactly Q = 1408/15625.
   - On the 7-parameter family, the stated polynomial identity holds exactly (proved by a 160-point multihomogeneous interpolation).
   - |Q| ≤ 4/27 has an exact SOS-plus-Lagrange certificate, and the value 4/27 is attained exactly in J₃(𝕆) over ℚ(√2, √3).
   - The 64-setting protocol numbers (V₆₄, M₆₄ = 157746, Neyman total 7585912, V₆₄max = 36466/729, M₆₄max = 56979, probability range) all match exactly.
   - **No normalization bug and no counterexample.**
   - **One formalization gap:** the Lean theorem `glennie_global_family_maximum` is a pure real-polynomial inequality and never mentions J₃(𝕆). The Lean never proves that this polynomial *is* the J₃(𝕆) witness on the family; our c3 check closes that link. Likewise, `glennie_gradient_and_gl3_closure` *assumes* shift invariance as a hypothesis (classed G+C).
4. **Is 4/27 the global supremum? Unknown, but plausible. This is non-certifying exploration only.** We ran 12 float hill-climbing runs over all zero-diagonal octonionic spin-1 triples (72 or 81 parameters).
   - None exceeded 4/27.
   - Runs started near the family converge to 4/27 from below, within 2.7×10⁻⁷.
   - Random starts plateau at 0.1463–0.1480.
   - We therefore record it as an **N2 conjecture (unproved): the supremum of |Q_GL^op| over all spin-1 triples in J₃(𝕆) equals 4/27.** The proved bound is **family-specific**.
5. **No new standalone N1 theorem for our repositories.** What we have:
   - **(a) An independent exact re-certification of a third-party claim.** This is the family bound 4/27, with a certificate: polynomial identity + SOS (t − ⅓)²(4/3 − t) + Lagrange/Cauchy–Schwarz + AM–GM + exact attainment. It could go to math0 as a clean-room certificate with attribution, not as a new result.
   - **(b) One exact pure-math convergence.** The J₄(𝕆) Jordan-identity failure matches math0 `F4OctonionCert.lean::j4_jordanator_24` (same sparse e₁/e₂/e₄ witness, values agreeing up to the factor 4 from normalization).
   - **(c) The N2 conjecture above.**
   - There is **no physics convergence** with continuum, physics0 or gravity.
6. **`matmul-9-ov-4` has no verified fast-matmul identity in Lean.** Its Lean is clean (0 axiom, 0 `sorry`, 0 `native_decide`, 715 theorems, no Mathlib), but it consists of ℕ-inequalities about author-defined surrogate formulas. The only explicit decomposition is textbook Strassen 2×2/7. The repo checks only C₁₁; we checked the full identity exactly over ℤ. **Known result, no improvement, nothing new for math0.**

---

## 2. Dec 5 (`886c8872`) → Dec 30 (`c49d9242`) delta and the 40-file Lean audit

Sources: `LEAN_AUDIT_TABLE.json`, `meta/lean_delta_886c_to_c49d.json`, `lean_build/BUILD_RECEIPT.json`, `agent_reports/old_files_delta_audit.md`, `agent_reports/paper6_nonglennie_lean_audit.md` and `meta/glennie_lean_classification.json`.

### 2.1 Inventory and delta

- **Files:** 34 → **40** `.lean` files. All 40 git-blob SHA-1s match the tree, 7 are umbrella import files, and there are 29,607 lines in total.
- **Per-file delta:**

| Delta status | Files |
|---|---|
| unchanged | 3 |
| renamed only (namespace `SGM.*` → per-paper) | 6 |
| renamed and modified | 18 |
| content modified | 7 |
| **added (Paper VI)** | **6** |

- **The six Paper VI files:**

| File | Lines |
|---|---|
| umbrella | 5 |
| `AlgebrasAndTime` | 874 |
| `GlennieQutritProtocol` | 1631 |
| `IntelligenceAndMind` | 347 |
| `ThermodynamicsAndFoundations` | 1637 |
| `ThreeBodyAndAperture` | 1332 |

- **Declaration totals (all files):**

| Kind | Count |
|---|---|
| theorem | 440 |
| lemma | 442 |
| def | 390 |
| instance | 16 |
| structure | 9 |
| abbrev | 7 |
| inductive | 2 |

- **Changed declarations in pre-existing files** (namespace-normalized): 22 added, 20 modified, **0 removed**. Classes: G 7 / A 18 / C 8 / T 9.
  - Proofs became more genuine. The Schwarzschild lapse, log-lapse and chiral ODE now have real `HasDerivAt` proofs, and Hessian symmetry is now discharged by Mathlib's Schwarz theorem.
  - Three docstrings were honestly weakened, and no conclusion was weakened.
  - Hypotheses were added in two places, each needed for a new converse direction.

### 2.2 Trust-boundary breakdown

| Check | Result |
|---|---|
| `axiom` / `sorry` / `admit` / `opaque` / `native_decide` / `unsafe` / `implemented_by` / `extern` / `partial` / `ofReduceBool` (code only) | **0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0** |
| `decide` / `noncomputable` | 66 / 174 (benign) |
| Builds (Lean 4.36.0, Mathlib `fc4f59e5`) | 06, common, 01, 02, 04, 05 all build; 0 errors, 0 `sorry` warnings. 03 builds as a dependency of 04; its modules appear in the axiom audit |
| Kernel axiom footprints, 892 public theorems | {choice, Quot.sound, propext}: 853; ∅: 23; {Quot.sound, propext}: 11; {propext}: 4; {choice}: 1 |
| `sorryAx` / `ofReduceBool` / nonstandard axiom | none / none / none |

### 2.3 Paper VI classification

**`GlennieQutritProtocol`** (11 theorems; lead auditor's direct reading): G 7, A 1, G+C 1, C+G 1, G-corollary 1.

- **Genuine (G):**
  - The universal trace identity ⅓⟨G₈(A,B,C), C⟩ = Q(A,B,C), with A↔B antisymmetry, for all of J₃(𝕆).
  - The associative null in any ring with a cyclic trace.
  - The Lüders/Peirce dictionary.
  - The exact φ-family mixing law (1408/15625)·sin²φ.
  - The Cl(9,0) embedding of J₂(𝕆).
  - Peirce rank-1 renewal (for two specific idempotents).
  - The ℤ₂ Cayley–Dickson parity automorphism.
- **A:** `glennie_global_family_maximum`. This is a true inequality on products of unit spheres, but it is not linked to J₃(𝕆) in Lean.
- **G+C:** `glennie_gradient_and_gl3_closure`. The docstring says it derives tr G₈ = 0, shift invariance and S₃-antisymmetry. In Lean these enter as hypotheses. Our c9 check confirms they are *true*, exactly, on random rational triples.
- **C+G:** `glennie_vandermonde_and_binary_null`. The triple-Vandermonde factorization is not formalized.

**The other four Paper VI files** (101 declarations; G 40 / A 15 / C 7 / T 39):

| File | Decls | G | A | C | T |
|---|---|---|---|---|---|
| AlgebrasAndTime | 63 | 23 | 3 | 1 | 36 (rfl `@[simp]` projections) |
| ThermodynamicsAndFoundations | 22 | 12 | 7 | 2 | 1 |
| ThreeBodyAndAperture | 9 | 2 | 3 | 3 | 1 |
| IntelligenceAndMind | 7 | 3 | 2 | 1 | 1 |

- **Strongest genuine results:**
  - The Freudenthal adjoint X∘X# = det(X)·I on J₃(𝕆).
  - An explicit g₂ derivation.
  - Cayley-triple rigidity.
  - ℂ⊗ℍ ≅ M₂(ℂ).
  - The Beta(2, 3/2) CDF calculus.
  - The Bell associator norm identity.
  - The Hall CHSH bound ≤ 2 + 6D.
  - Gibbs inequality and KL ≥ 0.
  - Kraft bounds.
  - Kepler bracket algebra.
- **Worst overclaims:**
  - `intelligence_uncomputable_and_7d_origin` is a propositional tautology. Its `IsClosedSector` clause is degenerate.
  - `godel_tarski_chaitin_completeness_and_censorship` contains no theory and no provability predicate.
  - "Hypercomputation": the Margolus–Levitin step count is *defined*, not derived.
  - `aut_cross3_and_bryant_7form_force_so` assumes the very relation MᵀM = det·I it claims to force.
  - Group orders and "kernel dimensions" are `decide`-checked integers.
  - Two theorem names cited in the IntelligenceAndMind header do not exist.

### 2.4 Paper I–V headlines after the delta

| Headline | Lean status at `c49d9242` |
|---|---|
| I: F = −ħ∇ω | (ii) trivially conditional: it is substitution into Hamilton's equation |
| I: m_g = m_i | (iii) m_g is *defined* through assumed PPN exponents; the virial cancellation is assumed |
| II: quaternionic Dirac / Eriksen decoupling | (ii) algebra in any star ring, given a Riccati solution; the PDE/spectral equivalence is (iv) |
| III: √2 ℓ_P floor | (iii) M_min is *defined* as m_P/√2; there is no floor argument |
| III: bandwidth → Einstein | (ii) genuine pointwise lemma (a symmetric tensor null on all null vectors is ∝ η); Bianchi and conservation are assumed; no manifold |
| IV: H₀* = 68.7505 | (iv) the number appears in no Lean file; only symbolic definitions exist |
| IV: "seven laws" | (iv) not formalized as a set |
| V: N_g = 3 | (ii) genuine: J_n(𝕆) is Jordan iff n ≤ 3, and the CP-phase count is > 0 iff n ≥ 3; the identification of generations with J_n(𝕆) is a premise |

Status codes: (i) proved; (ii) proved conditional on stated hypotheses; (iii) only the arithmetic consequence is checked; (iv) not formalized.

---

## 3. Independent zero-float verification of Glennie G₈ in J₃(𝕆)

Files: `verify_glennie_j3o.py` (the verifier), `mutate_glennie_j3o.py` (the mutation tester), `run_r4_parity.py` (the parity harness), `glennie_report_mode{0,1,2}.json`, `mutation_report_mode{0,1,2}.json` and `R4_GLENNIE.json`.

### 3.1 Construction (from first principles)

- **Octonions:** Cayley–Dickson doubling ℝ → ℂ → ℍ → 𝕆 over ℚ, built from signed basis tables. Check A0 confirms the table reproduces Paper VI's seven oriented Fano lines.
- **The Jordan algebra:** J₃(𝕆) consists of Hermitian 3×3 octonion matrices with X∘Y = ½(XY + YX). We define U_X Y = 2X∘(X∘Y) − X²∘Y, the Jordan triple product, and McCrimmon's H₈, with G₈(X,Y,Z) = H₈(X,Y,Z) − H₈(Y,X,Z).
- **Surd arithmetic:** exact ℚ(√2, √3) arithmetic uses a generic multiquadratic structure-constant rule (basis index bitmask; the product of basis elements is the squarefree scale times basis(m XOR n)).
- **Exactness:** there are no floats. A static hygiene check rejects `float`, float literals, `math`/`random`/`decimal`/`numpy`/`cmath` imports, and bare `assert`. All randomness comes from a seeded integer linear congruential generator.

### 3.2 Results (68/68 PASS; `glennie_report_mode0.json`)

| Block | Checks | Outcome |
|---|---|---|
| A0–A1 algebra sanity | 12 | 𝕆 is alternative, has a multiplicative norm and is nonassociative ((e₁e₂)e₄ − e₁(e₂e₄) = 2e₇); ℍ is associative. J₃(𝕆) satisfies the Jordan identity, has an associative trace form, a self-adjoint U operator and the Cayley–Hamilton cubic |
| (a) G₈ ≡ 0 on special algebras | 7 | H₃(ℝ), H₃(ℂ), H₃(ℍ), H₄(ℝ), H₄(ℍ), H₂(𝕆) = JSpin₉: G₈ = 0. Control: H₈ alone is nonzero on H₃(ℍ) |
| (b) G₈ ≠ 0 on J₃(𝕆) | 2 | 3 of 3 random triples are nonzero. At the paper's rational witness: G₁₂ = (576, 0, 0, 0, 0, 832, 0, 0)/15625, G₂₃ = 2112/15625 e₄, G₃₁ = 768/15625 (e₂ + e₇), with zero diagonal |
| c1–c2 trace identity, associative null | 3 | ⅓⟨G₈, C⟩ = Q on random J₃(𝕆). Q vanishes on Hₙ(ℝ, ℂ, ℍ), but only when B is the same in both slots (control nonzero) |
| c3 family polynomial identity | 2 | The stated identity for the 7-parameter family is proved exactly by 160-point multihomogeneous interpolation; the spin-1 spectra are correct |
| c4 witness value | 2 | **Q = 1408/15625 exactly**; A↔B antisymmetry |
| c5 4/27 certificate | 7 | 4/27 − t(1 − t)² = (t − ⅓)²(4/3 − t) ≥ 0 on [0,1]; the Lagrange identity; 2\|b₁b₂\| ≤ 1; the Q² factorization; **the maximum 4/27 is attained exactly in J₃(𝕆) over ℚ(√2, √3)**, and its observables are spin-1 |
| c6 mixing law | 4 | Q(φ) = (1408/15625) sin²φ at 7 exact points; even in φ; zero at the associative control φ = 0 |
| c7–c8 Peirce/Lüders | 5 | The spin-1 projectors are idempotent and orthogonal; the U_X and L_X dictionaries hold; an octonionic rank-1 idempotent satisfies Peirce renewal |
| c9 structural properties | 6 | Shift invariance in each slot, total S₃ antisymmetry, degree-3 homogeneity, vanishing for rank-1 projector C and for C in the subalgebra generated by A and B (Shirshov–Cohn); a random general Q is nonzero |
| c11 64-setting protocol | 18 | Proved fast-path shortcuts; 864 terms over 64 settings; Σwᵢpᵢ = 1408/15625; every setting is normalized with p ≥ 0; Σ\|w\| = 2000, Σw² = 5832; each setting's weights sum to 0; exact probability range [478594882757/142382812500000, 461719181927/5932617187500], which sits tightly inside the paper's [0.003361, 0.077828]; V₆₄ = 75992271569998/1483154296875; M₆₄ = 157746; V_indep ≈ 50.4725; Neyman total 7585912 (certified bracket). At the irrational maximum: reconstruction gives 4/27, every v_s is rational, V₆₄max = 36466/729, M₆₄max = 56979 |

**Verdict:** each numerical and algebraic claim of Paper VI about G₈, Q and the 64-setting protocol that we tested holds **exactly**. We found no normalization bug, missing hypothesis or counterexample. The physics reading (a "qutrit test of octonionic reality", conditional Born/MLR) is not a mathematical claim and is not certified by any of this.

### 3.3 Mutation testing and 3× R4 parity

Results are in `R4_GLENNIE.json` (Python 3, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). All six jobs ran concurrently: the verifier and the mutation tester, each under `-I -B`, `-I -O -B` and `-I -B -W error`.

| Script | Mode | Exit | stderr | stdout SHA-256 (prefix) | Result |
|---|---|---|---|---|---|
| verifier | `-I -B` | 0 | empty | `954697600029e848` | 68/68; JSON `a544d65323376fe4` |
| verifier | `-I -O -B` | 0 | empty | `954697600029e848` | 68/68; JSON `a544d65323376fe4` |
| verifier | `-I -B -W error` | 0 | empty | `954697600029e848` | 68/68; JSON `a544d65323376fe4` |
| mutation tester | all 3 modes | 0 | empty | identical across modes | **43/43 killed, 0 survivors, 0 invalid, 0 timeouts**; static hygiene clean; baseline exit 0 |

- **Parity:** stdout is byte-identical across modes for both scripts, and the JSON report is byte-identical across modes. `verify_parity_pass`, `mutation_parity_pass` and `R4_PASS` are all `true`.
- **Mutant coverage:** the 43 mutants are single-site substitutions in the mathematical core:
  - the Cayley–Dickson signs and conjugation;
  - the Jordan product, the U operator, the triple product, and H₈/G₈;
  - the trace and the characteristic polynomial;
  - ℚ(√2, √3) arithmetic;
  - the polynomial right-hand side;
  - every claimed constant (1408/15625, 4/27, V₆₄, M₆₄, Neyman total, V₆₄max, M₆₄max, probability range);
  - the SOS/Lagrange certificate and the maximum point;
  - the protocol weights and signs.
- **How the mutants died:**
  - 41 of 43 were killed by an explicit `FAIL` check line.
  - 2 (`cd_last_sign_flipped`, `conj_no_negation`) were killed because the *mutated* verifier raised an exception and exited non-zero. Breaking the octonion product corrupts later exact computations. These count as kills.
  - **The harness itself had 0 crashes** in every mode.
  - Each mutant child process always runs with `-I -B`; the outer mode applies to the mutation harness process.
- **Bare `assert`:** **zero bare `assert` statements** (tokenize scan) in all 11 audit-authored `.py` files (top level, `scripts/`, `agent_scripts/`).
- **Sealed hashes:** verifier SHA-256 `769d2dec…2c69`; mutation tester `67073902…0ad5` (full values in `R4_GLENNIE.json` and `SHA256SUMS`).

### 3.4 Exploration of the global maximum (float, non-certifying)

`EXPLORE_GLOBAL_MAX_SUMMARY.json`, `explore_out/`, `scripts/explore_global_max.py`.

- **Search space:**
  - zero-diagonal octonionic spin-1 elements with N = 0 (72 parameters);
  - optionally, each element conjugated by an independent real SO(3) rotation, which is an F₄ automorphism (+9 parameters).
- **Objective:** Qn = Q/(λ_A λ_B λ_C)³.
- **Runs:** 12 runs from family, paper-rotated, random and random-rotated starts. The best value was **0.14814788** against 4/27 = 0.14814815, a gap of 2.7×10⁻⁷ *below*. **No run exceeded 4/27.**
- **Interpretation:** the evidence is consistent with 4/27 being the global supremum, but this is float hill-climbing, a restricted (zero-diagonal) parametrization, and not a proof. **Status: N2 conjecture, unproved.**

### 3.5 Clean-room hygiene

- **Method:** `scripts/cleanroom_overlap_check.py`, with results in `meta/cleanroom_overlap_scan.json`. It compares every deliverable with all 223 text blobs of the upstream harvest in two ways:
  - whitespace-normalized lines of 40 characters or more;
  - word 12-gram shingles.
- **First pass, finding:** it found 85 shared 12-grams in `verify_glennie_j3o.py` and `mutate_glennie_j3o.py`. They come from three places:
  - the hand-expanded ℚ(√2, √3) product, whose structure closely paralleled an upstream helper class in the Paper VI verification script;
  - the Fano-line list literal;
  - one weight-product line.

  **Shared normalized lines: 0.**
- **Remediation:**
  - **ℚ(√2, √3):** reimplemented independently as a generic bitmask structure-constant product.
  - **Fano lines:** re-encoded as a digit string. They are mathematical data that the verifier must compare against.
  - **Weight-product line:** reordered.
  - **Mutants:** the three mutants that targeted the old text were retargeted to the new code.
  - **Check:** the rewritten verifier's stdout is **byte-identical** to the pre-rewrite run (68/68).
- **Second pass, result:** **0 shared lines and 0 shared 12-grams** in every listed deliverable (`verify_glennie_j3o.py`, `mutate_glennie_j3o.py`, `run_r4_parity.py`, `LEAN_AUDIT_TABLE.json`, `EXPLORE_GLOBAL_MAX_SUMMARY.json`, `meta/glennie_lean_classification.json`, `agent_reports/*`, `agent_scripts/*`). Only one 12-gram remains, in the exploration script `scripts/explore_global_max.py` (not a sealed deliverable): a generic 3×3 matrix-product list comprehension. It was left as is so the exploration outputs keep their provenance.
- **This report:** prose is original. Upstream material appears only as declaration names, equation labels and numbers.

---

## 4. Exact-operator convergence and obstruction matrix vs `Foundation-0/{continuum, physics0, math0}` (+ gravity)

Source: `agent_reports/papers_I_V_assumption_audit.md`.

Repository state at audit time:
- **continuum:** the local checkout is README-only. Its `origin/main` has the thesis plus pure-`Init` Lean algebra. The clock-wall gravity work exists only in unmerged PRs #101–#106 and scratch reports.
- **physics0:** a hub with no gravity content.
- **math0:** `f4-octonion-cert-lean` (168 theorems, axioms `[]`).
- **gravity:** arithmetic-only Lean, MOND/SFDM audits.

The matrix compares exact mathematical assumptions only; matching words do not count.

| gr-qc object (exact statement) | Our object (exact statement) | Shared assumptions | Divergent assumptions | Verdict |
|---|---|---|---|---|
| J₄(𝕆) violates the Jordan identity (sparse e₁/e₂/e₄ witness; paper value −½e₆) | math0 `F4OctonionCert.lean::j4_jordanator_24` (value −2e₆ with unnormalized AB + BA); `j3_diag_offdiag_jordan_zero` on the J₃ side | Same octonion algebra and the same witness | Jordan-product normalization (factor 4); sign convention not cross-checked | **Exact pure-math convergence** (lemma only; N_g = 3 is not in our repos) |
| Octonion composition and non-associativity (Paper II/V obstructions) | math0 `oct_nonassoc_witness`, `oct_norm_mul` (axioms `[]`) | Fano-table octonions over a field | gr-qc assumes all 7 imaginary units are spatial (a physics premise) | Mathematical agreement only |
| Glennie G₈ ≠ 0 on J₃(𝕆), with the family bound 4/27 | math0 has no G₈ or s-identity certificate | — | — | **Gap**; candidate clean-room certificate (§1.5a) |
| Paper III: symmetric T with T(k,k) = 0 for all null k implies T ∝ η; plus assumed Bianchi identity and conservation ⇒ Einstein equations (Jacobson 1995) | continuum h4-600cell "finite Jacobson stationarity": δ(S + K)[eᵢ − eⱼ] = (Cᵢ − Cⱼ) ln 5 ≠ 0 | A Clausius-type entropy balance | gr-qc: smooth Lorentzian C³ manifold, area law (B1), Unruh vacuum, equilibrium. Ours: a discrete screen | **Partial obstruction (scope):** the discrete witness fails exact stationarity; this is not a refutation of the continuum Jacobson argument |
| Paper III B1 area-capacity law reproduces *exact* GR at all curvatures | continuum clock-wall: E = E_c sin²(wφ), K² = (3/2)E(1 − E/E_c) ≤ 3E_c/8, departing from GR at high curvature | A finite-capacity idea | Exact GR vs a modified action with a free cap E_c | **Obstruction:** they cannot both be the full high-curvature theory |
| √2 ℓ_P floor = (reduced Compton wavelength = Schwarzschild radius) | Clock floor r_min² = (√(1 + 2E_cQ²) − 1)/E_c → 0 as Q → 0; density bounce H² ∝ ρ(1 − ρ/ρ_c) | — | Theirs is a kinematic O(1) convention involving ħ and G. Ours is charge-dependent or density-based, with no ħ, ℓ_P or √2 | **No convergence** |
| Paper I: F = −ħ∇ω (Hamilton's equation with H = ħω), ħ cancels | gravity `Wave6Convergence.lean::c18_hbar_cancels_identically` (ring identity, labelled ARITHMETIC-LEMMA) | Both are ring identities | — | **Methodological match** (we label it honestly) |
| Paper I: m_g = m_i via LPI | gravity C-14 (mass-ratio arithmetic; explicitly not a WEP measurement) | — | gr-qc's universal coupling is the equivalence principle assumed | Consistent refusal, not convergence |
| Paper II: Riccati/Eriksen gap contraction | scratch `meta05/EquilibriumResolutionObstructions.lean::gap_inverse, contraction_unique` | Scalar inequalities of the form "γ‖x‖ ≤ residual" | Ours is unmerged scratch with no physics link | Generic proof skeleton only |
| Paper IV: H₀* = 2Gm_e³c/(πα³ħ²) = 68.75049 (our CODATA-2022 recomputation agrees) | gravity uses H₀ only as an input (67.4 / 0.6736 / 73.0) | — | k³ = π/2 is a chosen O(1) factor; alternatives under the same logic span 34–1728 km/s/Mpc | **Numerology** (Weinberg-type coincidence); no convergence |
| Landauer / radiative caps | math0 `Nat` inequality with "Landauer" in its name; Silq ancilla bounds | — | — | Word overlap only |

**Bottom line:** one exact pure-math convergence (J₄(𝕆) non-Jordan), one gap worth filling (a G₈ certificate), two scope or physics obstructions (discrete Jacobson; exact GR vs the clock-wall cap) and **zero physics convergences**. Import nothing from gr-qc into the clock-wall programme. Cite gr-qc only for the J₃/J₄ lemma and the Glennie family bound, as independently re-derived.

---

## 5. SOP-10 sibling audit: `lukehutch/matmul-9-ov-4`

Sources: `agent_reports/matmul_9_ov_4_sop10.md`, `agent_reports/matmul_9_ov_4_decomp_check.json` and `scripts/verify_matmul9_decomp.py`.

- **Repository:** `main@3ab70665c47d`, license `null`, 21 commits, Lean 4.36.0, **no Mathlib**.
- **What it is:** a paper estimating the *hidden constants* of a cited ω ≤ 9/4 algorithm (attributed to Pass, arXiv:2610.28627; not independently confirmed). It is not a decomposition repository.
- **Lean scan:** 7 files, 7,623 lines, 715 theorems, with 0 `axiom`, 0 `sorry`/`admit`, 0 `opaque`/`unsafe`, 0 `native_decide`. Proofs use kernel `decide` (3,777), `omega` (887) and `simp` (89).
- **No matrix, tensor or bilinear map is defined anywhere.** The theorems are exact ℕ-inequalities about author-chosen surrogate predicates (`ValidPassTriple`, floor-division `w_pass`). The "Strassen 1969" and "Pan 1978" counterexamples are just the integer facts 7¹⁰⁰⁰ < 2²⁸⁰⁸ and 143640⁵ < 70¹⁴. Nothing machine-checks the link to Pass's theorem.
- **The only explicit decomposition** is Strassen's 2×2 rank-7, in a Python checker that verifies only C₁₁.
  - Our checker parses the 7 products as data (no `eval`).
  - It recovers the unique {−1, 0, 1} decoders: C₁₂ = m₃ + m₅, C₂₁ = m₂ + m₄, C₂₂ = m₁ − m₂ + m₃ + m₆.
  - It confirms **the full ⟨2,2,2⟩ rank-7 identity exactly over ℤ**, hence over any ring.
  - Controls: 20 of 20 sign-flip mutants killed; no 6-product subset decodes; a corrupted input fails; 7 Lean integer facts re-checked plus one false control.
- **Verdict:** this is classical Strassen (1969): **known, not flawed, not an improvement.** It has no new rank bound. math0's `strassen-spectrum-dsi` (`MatMul22RankCert`) is already stronger.
  - Two transferable *ideas*, to be re-derived from scratch and not vendored: a generic supermultiplicative Φ(V) ≤ V^{9/4} lemma, and pure-ℕ log₂ bracketing for `decide`-checking huge powers.
  - **Hygiene flag for math0:** the `.lean` sources of `strassen-spectrum-dsi` are missing from the math0 working tree at `bb2f250e`. They exist on a separate local branch (`feat/strassen-positivstellensatz-converse`).

---

## 6. Provenance and reproduction

```
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_glennie_j3o.py --json glennie_report_mode0.json   # 68/68
python3 -I -B run_r4_parity.py --json R4_GLENNIE.json                  # 3 modes x (verify + mutate) + assert scan
python3 -I -B scripts/cleanroom_overlap_check.py <gr-qc blob dir> meta/cleanroom_overlap_scan.json <files...>
sha256sum -c SHA256SUMS
```

- Sub-reports `agent_reports/*.md` are sealed as written by their agents. One of them (`matmul_9_ov_4_sop10.md`) contains an absolute local path in its math0 hygiene note.
- Lean results come from our build receipt (`lean_build/BUILD_RECEIPT.json`, `lean_build/AXIOMS_PER_THEOREM.tsv`). They were not re-run in this wrap-up.
