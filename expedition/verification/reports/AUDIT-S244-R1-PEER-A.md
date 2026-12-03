# Round-1 Blinded Audit: Lean 4.36.0 + Python Verification Bundle

## VERDICT: `CONDITIONAL_PASS`

The mathematics checks out. I recomputed the key numbers by hand and none of them was wrong. The Lean code statically contains no forbidden constructs. The Lean core holds up: the ordered-ring laws, both irrationality obstructions, the Gauss-lemma result, the 2I transitivity argument and the cone certificate.

The receipt (`STRIKE1_RECEIPT.md`) is the problem. In three places it claims more than the Lean code or the Python script actually does. It also lacks licensing files, and it is full of internal tracking IDs. I could not run `lake build`, `#print axioms` or the Python script (shell was disallowed), so every claimed build or run result here is unconfirmed.

## SEVERITY_COUNTS (C/H/M/L): **0 / 3 / 7 / 7**

---

## Criterion 1: Lean integrity and non-vacuity

**Static token sweep (passes):**
- Not found anywhere in the Lean sources: `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`, `set_option`, Mathlib imports.
- `lake-manifest.json:4` has `"packages": []`.
- "Classical" appears only inside comments.
- Every `by_cases` and `if` I found branches on a decidable proposition (Int/Nat equality, `∣` on Nat, derived `DecidableEq`).

**What I checked and found sound:**
- **Mod-2 obstruction** (`ChebyshevObstruction.lean:776-867`): proves that (2) is a prime ideal in Z[φ] using a 16-case parity analysis.
- **Gauss-lemma descent** (`:445-690`): not vacuous; it needs `1 < a` and primitivity.
- **ψ₁₅₁ ring homomorphism** (`:907-956`, `:990-1030`):
  - 28² ≡ 29 (mod 151) and 105² ≡ 2 (mod 151);
  - ψ(numerator) = 262007 mod 151 = 22;
  - 22·103 = 2266 ≡ 1 (mod 151), so 22 is a unit.
- **`v720_global_covering_bound_exact`** (`V720Covering.lean:511-572`): the hypotheses are genuinely used, and the degenerate case x = 0 is handled explicitly.
- **Nearest-neighbour bound and kissing degree** (`V120Geometry.lean:599-699`): transported to every vertex through the proved isometric bijections, not just checked at one point.

### Findings

**F1 (Medium): Axiom coverage is partial, and the "744 / 744" sweep cannot be checked.**
- `VerifyAxioms.lean:10-130` prints exactly 113 declarations. That matches the receipt's count.
- Many public theorems are never printed, for example `ZPhi.le_trans`, `ZPhi.sq_lt_sq_of_nonneg`, `ZPhiSqrt2.nonneg_add`, `ZPhiSqrt2.nonneg_mul` and `ZPhiSqrt2.mul_eq_zero`. Most are covered indirectly because printed theorems depend on them, but not all.
- The receipt's claim of 744 declarations swept with `Lean.collectAxioms` (`STRIKE1_RECEIPT.md:14`) has no script in the bundle, so nobody can reproduce it.
- `#print axioms` only prints. It never fails the build if a bad axiom shows up.

**F2 (Medium): The Part B "all-n" theorems are bare arithmetic, not statements about any actual set of vectors.**
- `HyperoctahedralShell4` (`FourDesignIsotropy.lean:38-39`) is just a numeric equation, n·α + n(n−1)·β = |S|·R⁴. It is not connected to any shell.
- So `zener_isotropy_iff_four_design` (`:43-72`) is an identity about natural numbers. It neither defines nor proves the 4-design property: odd-moment vanishing and invariance are absent.
- `elasticQuartic` (`:182-183`) is *defined* by the closed-form coefficients α·Σuᵢ⁴ + 3β·Σ_{i≠j}uᵢ²uⱼ². The docstring describes it as Σ_v⟨v,u⟩⁴, which it never computes.
- The flagship `partB_all_n_four_design_zener_isotropy` (`:1588-1597`) is literal arithmetic. Examples: `HyperoctahedralShell4 24 196560 32 967680 322560`, `967680 = 3*322560`.
- On the positive side, the V120, E₈ and Dₙ moment theorems (`:318`, `:385`, `:654`, `:769`, `:816`) do compute real sums over real vectors.

**F3 (Low): Some conjuncts are tautologies.**
- `2 * 4 = 4 * 2` at `FourDesignIsotropy.lean:457`.
- `dn_all_n_zener_and_uniqueness_d4` passes α = 4(n−1) in as a literal instead of tying it to `dnMoment4`. The ratio A = 2/(n−2) is never stated as a ratio.
- `cauchy_born_zener_eq_one_iff` (`:76-78`) is a single `omega` call.

---

## Criterion 2: Mathematical exactness

**F4 (High): The receipt falsely says Lean proves V120 is closed under the H₄ reflections.**
- `STRIKE1_RECEIPT.md:57` says: "*V₁₂₀ invariance + involutivity also proved inside Lean*".
- The actual theorem `h4_reflections_involution_on_v120` (`V720Covering.lean:87-94`) checks only three things: the even-division condition, s∘s = id, and that the reflected vector has squared norm 4.
- It never checks that the reflected vector is a member of `v120Cleared`. So closure under reflection is **not** proved for V120 either; only the Python script checks it (`verify_strike1.py:757-764`).

**F5 (High): "Globally optimal across all of S³" is a chamber-local result plus steps that only exist on paper.**
- The receipt claims this at `STRIKE1_RECEIPT.md:48` and `:70`.
- Lean proves only this: for every x in Δ, P₀ or P₃ lies within angle θ (`V720Covering.lean:511`).
- Getting from there to the covering radius of V720 needs three more steps, none in Lean:
  1. The H₄ images of Δ cover S³ (the fundamental-domain property).
  2. V120 and V600 are both H₄-invariant (see F4; V600 is Python-only).
  3. The **lower bound** at W₁: no point of V720 is closer to W₁ than P₀ and P₃. This needs the per-ray Voronoi lemmas (`:197`, `:235`, stated over `Vec4ZPhi`) combined with linearity and the scaling into `Vec4S2` (`ray0 = 2·h4Ray0`, `ray3 = √2·h4Ray3`). No Lean theorem does that combination.
- The receipt's §3 scope note (`:57`) mentions only real coefficients and V600 invariance. It leaves out steps 1 and 3.
- The underlying mathematics does hold up numerically. cos²θ ≈ 0.94236 gives θ ≈ 13.8923°, and the Python certificates agree.

**F6 (Medium): For V120, Lean proves the covering-radius value only as a lower bound.**
- `v120_tetrahedron_covering_cosSq_exact` and `v120_circumcenter_global_optimality` (`V120Geometry.lean:741-761`) evaluate a single Voronoi vertex. That shows the covering radius is *at least* the stated angle.
- The matching upper bound would need two facts that are not in Lean:
  - every Voronoi vertex is a cell circumcenter;
  - all 600 cells are equivalent.
- Python checks that all 600 cells give the same value (`verify_strike1.py:385-392`), but that is still not a proof.

**F7 (Medium): The π/6 duality theorem proves algebraic identities, not the angle sum.**
- `v120_v600_complementary_pi_over_6_duality` (`V120Geometry.lean:771-777`) proves five ring identities, such as φ³ − φ⁻³ = 4.
- I checked them: they are the correct certificate for cos(A+B) = √3/2.
- But the steps that turn them into an angle sum (taking square roots, choosing signs) are informal. The theorem's name claims more than its statement.

**F8 (Medium): Lean never proves the 600 points of V600 are distinct.**
- `v600_orbit_sizes_and_card_600` (`V720Covering.lean:147-162`) proves only that the list has length 600. There is no `Nodup` proof, unlike `v120_nodup` (`V120Geometry.lean:83`).
- Lean also never identifies this list as the 120-cell. Python builds V600 independently as the cell duals, but never compares its set with Lean's list.

**F9 (Low): The Lean ray vectors and the Lean cone vectors are never formally linked.**
- No theorem connects `h4Ray0..3` (`Vec4ZPhi`) to `ray0..ray3` (`Vec4S2`) (`V720Covering.lean:61-64` vs `:255-258`).
- I checked by hand that ray1 = (2+φ, 1, φ⁻¹, 0) and ray2 = (2+2φ, 1, φ, φ⁻¹) match.

**F10 (Low): Extending the bound from Z[φ,√2] coefficients to all real cone coefficients is argued informally (`STRIKE1_RECEIPT.md:57`).**
- The argument is correct: the certificate entries are nonnegative and the form is bilinear. But it is not formalized.

**Spot checks that passed:**
- T₅(φ/2) = −1 and T₅(cos π/10) = 0 are kept separate (`V120Geometry.lean:707-713`).
- The minimal polynomials 4y² ± 2y − 11 are correct.
- The Leech parameters are correct:
  - α = 23552 + 518144 + 425984 = 967680;
  - β = 1024 + 157696 + 163840 = 322560;
  - 24α + 552β = 196560 · 1024.
- Golay: the count `w0 = 1` from the 4096-leaf tree proves the 12 rows are independent. The shift by 11 permutes the rows, which validly transports the λ₁ and λ₂ counts.

---

## Criterion 3: The Python verifier

**F11 (High): The receipt falsely says Python enumerates all 196,560 Leech vectors.**
- The claim is "*enumerates all 196,560 minimal vectors directly*" (`STRIKE1_RECEIPT.md:42`).
- In reality (`verify_strike1.py:640-717`):
  - **Shape 2:** α and β are added in by formula (`128*16`, `:664-671`). No vector is ever built, except inside the odd-moment sample.
  - **Shape 3:** α is added per (codeword, i) pair as `81 if k==i else 1`. β is a flat `+= 40` per codeword (`:693-709`).
  - Squared norm 32, the sum ≡ 4 (mod 8) condition, and lattice membership are **never checked**. The comments at `:690-691` say they are, but they aren't.
  - Odd moments are checked on only **5 sampled index tuples** (`:636`), not all of them.
- In Lean, `leechAlpha` and `leechBeta` are hand-written formulas (`FourDesignIsotropy.lean:1552-1560`). The shape decomposition of Λ₂₄ and the vanishing of its odd moments are not proved.
- It runs fast: roughly 4–5 million basic operations.

**F12 (Medium): Only 3 of the 6 must-fail controls actually exercise the real checking code.**
- **R5_1, R5_2, R5_6** feed genuine inputs into the real validators (`:894-901`, `:930-933`). Good.
- **R5_3** (`:904`) calls `is_algebraic_integer_quadratic`, a 3-line gcd test. That test is wrong in general: for a reducible quadratic such as 2y² − 3y + 1, one root (y = 1) is an integer even though a > 1. The control checks this toy function, not the actual obstruction logic.
- **R5_4** (`:911-920`) recomputes the bound inline. Its "exterior point" refl_{n₃}(P₃) is itself a vertex of V600, so V720 covers it exactly. Rejecting it only shows the bound is chamber-local, which is trivially expected.
- **R5_5** (`:924-926`) re-implements the certificate formula inline instead of calling `cert_entry`.

**F13 (Low): One check is a literal tautology and one uses floating point.**
- `require("B_leech_zener_1", 967680 == 3 * 322560)` at `:716` compares two literals.
- `:833-834` uses `math.acos` and `math.sqrt` inside a `require`. The receipt admits this is for display only.
- Apart from that, all arithmetic uses `int`, `Fraction`, `QPhi` or `QPhiS2`, and there are no bare `assert`s.

**F14 (Low): One check is weak, and scratch comments were left in.**
- The denominator test at `:428` uses `or`, so it passes if either component has the right denominator.
- Leftover "Wait:" working notes appear at Python lines `:394`, `:432`, `:441`, `:450-453`, `:680`, `:696` and in `FourDesignIsotropy.lean:824`.
- `verify_strike1.py` does no Lean checking of any kind, static or live.

---

## Criterion 4: Prior art, hygiene and licensing

**F15 (Medium): Licensing files are missing and internal tracking IDs are everywhere.**
- There is no `LICENSE` file, no `ATTRIBUTION.md`, and no SPDX header in any file. The file list confirms only 12 files exist.
- Internal IDs found:
  - `track-s244-lattice-isotropy-v120-pi-defect/` (`STRIKE1_RECEIPT.md:5`);
  - `track-s224-silistack-600cell-lean` and "Foundation-0" (`:69-70`);
  - `Strike1` / `STRIKE-1`, used as the package name, the namespace in every file (e.g. `ZPhi.lean:14`), and in `lakefile.toml:1` and `verify_strike1.py:945`;
  - "R5" and "Law-4".
- The references `0thernes/octonionica` and `incentre-lattices` (`:68`) cannot be traced to anything.
- No raw `[REDACTED_SECRET:unix_home_path]` or `$HOME` paths were found.

**F16 (Low): The N2-candidate novelty claim has no documented prior-art search.**
- The tag is at `STRIKE1_RECEIPT.md:70`. The covering radius of the union of the 600-cell and 120-cell vertex sets may already be tabulated in the spherical-covering literature.
- The other citations (Coxeter 1948, Conway–Sloane, Lehmer 1933, Niven 1956, Conway–Jones 1976, Zener 1948, Delsarte–Goethals–Seidel 1977, Venkov, Bannai–Bannai 2009) are appropriate.
- The N0 and N1 tags are honest. The Niven scope boundary (§3.1) is stated correctly.

**F17 (Low): None of the build or run claims could be reproduced in this audit.**
- These include `RC=0`, the 14/14 jobs, the axiom histogram (26/11/1/75), the 3× `-I` Python runs, and the SHA-256 table (`STRIKE1_RECEIPT.md:7-16`, `:106-120`).
- The reason is that shell execution was disallowed. They need a live re-run.

---

## Required fixes before promotion

1. Correct the false statements in the receipt (F4, F5, F11). Alternatively, prove V120 closure under reflection in Lean and actually build and check the 196,560 vectors in Python.
2. Add the missing facts to the receipt's §3 scope section: the fundamental-domain covering, V600 H₄-invariance, and the W₁ lower-bound combination.
3. Either tie `HyperoctahedralShell4` and `elasticQuartic` to real sums over shells, or rename them to describe what they actually are.
4. Prove V600 has no duplicates (`Nodup`). Add a script that reproduces the 744-declaration axiom sweep and fails on any violation.
5. Add LICENSE, ATTRIBUTION.md and SPDX headers. Remove the internal IDs (`track-s*`, `Strike1`, Foundation-0, R5, Law-4).

**PROMOTE_TO_F0_AND_UPSTREAM: NO**
