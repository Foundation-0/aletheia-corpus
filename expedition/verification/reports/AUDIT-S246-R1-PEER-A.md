I've finished reading all 13 files and am writing up the report now.

# Round-1 Blinded Audit — Lean 4.36.0 + Exact-ℚ Bundle

**Scope note:** I did a static read only, as instructed: no shell, no `lake build`, no `python3`. I have not independently confirmed the receipt's build results, the `#print axioms` output, the Python RC=0 runs or the SHA-256 values. Everything below comes from reading the source.

## VERDICT: `CONDITIONAL_PASS`

The kernel-level mathematics I read through appears sound. The proofs are constructive and only `Init` is imported. However, several receipt claims overstate what the Lean statements prove. Some of the R5 controls are not what the receipt says they are. Licensing and public hygiene would block an upstream release.

## SEVERITY_COUNTS (C/H/M/L): **0 / 3 / 5 / 4**

---

## Criterion 1 — Constructive Integrity & Non-Vacuity

**Clean items**
- **Banned tokens:** a grep over all `.lean` files finds `sorry`, `Classical`, `native_decide` and similar only inside comments or docstrings. There are no `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque` declarations and no Mathlib import.
  - `lake-manifest.json:3` has `packages: []`.
  - `lean-toolchain:1` is `v4.36.0`.
- **Constructive decidability:** decidability is built constructively through Bool lifts over `Quot` (`RatQ.lean:357-443`). `by_cases` is only used on decidable props (`BernsteinBregman.lean:544` uses `DecidableEq RatQ`).
- **`#print axioms` coverage:** `VerifyAxioms.lean` has 126 + 23 + 24 + 29 + 36 + 3 = **241** lines. I enumerated every non-`private` `theorem` in all six modules and each one is printed, with none missing and none extra. Instances and `def`s are not printed, but the printed theorems depend on them, so they are covered transitively.
- **Headline signatures carry real guards:**
  - positivity: `hw : ∀ k, 0 < w k`, `0 < rho`, `2 ≤ p`
  - denominators: `ha0 : a 0 ≠ 0`, `hpu ≠ 0`
  - Box (b) has `c < 1`, which excludes the spurious `c ≥ 2+√2` branch of `(2-c)² ≥ 2`.

**Vacuity and tautology problems** (see M3 and M5).

## Criterion 2 — Mathematical Exactness

**Part A.**
- These identities are correct and proved: `star_schur_elim_exact`, the geometric-sum, semigroup and cleared forms, the subcritical gap/bound/Cauchy results, `R_L(p,p)=L`, and `R_L ≥ L` for ρ ≥ p.
- In the dichotomy, `phiInf = C/R_∞ = 4(p-1)(p-ρ)/p²`. The rate bound `|Φ_L − Φ_∞| ≤ C(ρ/p)^L` follows from `R_L ≥ 1` (`BruhatTitsRG.lean:456-542`).
- The ρ ≥ p branch is a genuine ε–L₀ statement.

**Part B.**
- These are all proved: `jmul_comm`, `jmul_assoc`, `jmul_jinv`, `jinv_unique`, Leibniz and the power rule.
- E1 Cauchy–Schwarz is proved through the Lagrange identity.
- The E2 `R_nt` identities hold, and E3 `Form1 = Form2` holds under `hgK`.
- I hand-checked the E5 Hessian `2|ξ|²I − 3ξξᵀ`: it is the cleared Hessian of `|ξ|^{1/2}`.
- E6 `Δs = 1/4 − 1/p_u` holds.
- The scope statement is honest (`STRIKE3_RECEIPT.md:38`).

**Part C.** I hand-checked the identity `20(1−t²)³ + 15(2t)³ − 12(1+t²)³ = (1−2t)²·B₄[8,16,24,30,24](t)` at t = 0, ½ and 1:
- t = 0 gives 8 = 8.
- t = ½ gives 0 = 0.
- t = 1 gives 24 = 24.

The other Part C pieces check out:
- **Linear coefficients:** −1, −¾ and ⅗ become 20/20, 15/20 and −12/20, and the constant term is 0.
- **Lower bound:** `1/20 · 8 = 2/5` is correct.
- **Patch guard:** `u ≤ 49/16 < 62/16 ≤ 2v` keeps the patch off the ray u = 2v.
- **Dikin coefficients:** `[1/2, 5/6, 11/6]` is correct.
- **F₃ e-flatness:** `p_flat − q* = (1,1,−1)` is the cone normal in the dual coordinates.

---

## Findings

### HIGH

**H1. 5 of the 9 "domain-valid" R5 controls are early guards or straw men** (`verify_strike3.py`)
- **R5-A1 and R5-A1b** (`:724-737`) are stopped by the `if rho >= Fraction(p): raise` check at `:136`, before any resistance is computed. That is exactly a synthetic early range rejection.
- **R5-B2** (`:764-770`) is the `a[0] == 0` input guard at `:290`.
- **R5-B3** (`:773-779`) trips the precondition guard at `:316`. The "LvsM" check after that guard can never fail (see M4).
- **R5-B1** (`:755-761`) calls `check_box_a_constant_one`, a helper written only to encode the refuted claim. It also uses `max(r1, r2, r3)`, which is a different inequality from the Lean statement (see H2).
- **Genuine controls:** only A2, C1, C2 and C3 exercise real computational paths. A2 is a self-throw probe, but it compares two independent real computations.
- **Receipt mismatch:** `STRIKE3_RECEIPT.md:6,66` claims "9/9 domain-valid … named codes" but lists only 8 distinct codes.

**H2. The `lem_hw_quadratic_resonance_counterexample` refutation is overclaimed and formalized inconsistently**
- **Lean:** `WaterWaveJets.lean:325-344` proves `∀ r3>0, 1<r3² → ¬(1 ≤ 2 − r3)`. That is elementary.
- **Mismatch with the cited lemma:** the external lemma's hypotheses are not formalized anywhere. The bundle's own `threeWave_box_a_sharp` (`:199`) proves constant 1 under `r3 ≤ min(r1,r2)`, and the counterexample (r3 = √2 > 1) lies outside that regime.
- **Python disagrees with Lean:** it tests `r1+r2−r3 ≥ max(r1,r2,r3)` (`verify_strike3.py:300-307`).
- **Unverifiable sources:** the claim cites `arXiv:2611.36584v1` and "`3D-global.tex` L2855" (`WaterWaveJets.lean:571,579,586`; `STRIKE3_RECEIPT.md:32,34`), and neither can be checked from this bundle.
- **Required fix:** before calling this a refutation of a published lemma, formalize the lemma's exact statement and hypotheses.

**H3. Public hygiene and licensing block upstreaming**
- **Missing files:** there is no `LICENSE`, no `ATTRIBUTION.md` and no SPDX header in any of the 13 files (confirmed by Glob and Grep).
- **Internal tracking IDs:**
  - `STRIKE3_RECEIPT.md:3` contains `track-s246-bruhat-tits-kjet-bregman`.
  - "STRIKE-3" appears at `STRIKE3_RECEIPT.md:1`, `VerifyAxioms.lean:2` and `verify_strike3.py:2,890,903,916`.
  - Internal labels ("R5", "Law-4", "E1–E6") appear throughout.
- **Repo references with no URL or licence:** `ultrametrica`, `atlas-lean` and `teorth/sendov` (`STRIKE3_RECEIPT.md:16,42`; `BernsteinBregman.lean:5`).
- **Clean:** there are no `/home/…` or `$HOME` paths.

### MEDIUM

**M1. The Lean monopole formula is not connected to any graph Laplacian**
- `monopoleEnergy` and `extUpConductance` (`BruhatTitsRG.lean:268-283`) are definitions, and nothing in Lean ties them to the twisted Laplacian Schur complement.
- That connection is checked only in Python, on 16 cases, all with power-law weights `w_k = ρ^{-k}` (`verify_strike3.py:213-221`).
- `monopoleEnergy_depth_sandwich` (`BruhatTitsRG.lean:349`) is stated for **arbitrary** `w`, and the formula is untested for non-power-law weights.
- There is also no `d < L` hypothesis; for `d ≥ L`, `subtreeEffRes` silently becomes 0 because of `Nat` subtraction.

**M2. `verify_lean_hygiene` is not tamper-resistant** (`verify_strike3.py:830-886`)
- **Coverage gate:** `len(lines) >= 200` (`:883`), not an exact 241 with theorem-name matching. Up to 41 headline theorems could be dropped from `VerifyAxioms.lean` without failing.
- **Skip mode:** `--skip-live-lean` still prints `VERIFY PASS` and `overall_status: "PASS"` (`:904, 916`).
- **Incomplete banned list:** it omits `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`, `ofReduceBool`, `trustCompiler` and `debug.skipKernelTC`.
- **Comment stripping:** a regex (`:854`) is used, and it does not handle nested comments.

**M3. Several Lean results are tautological or degenerate**
- **`craig_sulem_const_shift_exact`** (`TaylorJets.lean:366-385`): the model sets `R := d·U` and then computes `R·U⁻¹ = d`, which is true by construction. Nothing about Craig–Sulem is derived.
- **`curved_LvsM_and_l_modulus`** (`WaterWaveJets.lean:533`): the real part restates the hypothesis `hg`, and the imaginary part is `x − x` (`:548`).
- **`n2_simple_null_vanishing`** (`:554`): the first conjunct uses K = 0, gK = 0, which is degenerate. The second conjunct duplicates the previous theorem.
- **`g1Sym_self_adjoint` and `g2SymClosed_self_adjoint_and_gauge`** (`:670, 744`): the norms are unconstrained free parameters, so the theorems amount to commutativity. `g2SymRec` is asserted as "derived" (`:683`), but nothing derives it.
- **`fourWave_three_coincident_obstruction`** (`:426`) proves `3 ≠ 9` and `r ≠ −r`.

**M4. The Python oracle contains tautologies, contrary to the "zero tautologies" claim**
- `:321-323`: `re_part` is the negation of the guard that was just passed, and `im_part = g·p·ξ − g·p·ξ ≡ 0`.
- `:480-490`: `h_rad = 2n² − 3n²` is compared with `−n²`, and `h_tan` and `h_cross` hard-code `ξ·v = 0` as the literals `3*0*0`. No Hessian matrix is ever built.
- `:687-697`: the comment claims trivariate positivity, but the code only checks partition of unity.
- **What is clean:** there are no floats and no bare `assert`s. `math` is used only for `comb` and `factorial`.

**M5. Names and docstrings claim more than the statements prove**
- **`dispersion_hessian_signature`** (`WaterWaveJets.lean:875`): it never constructs d−1 independent orthogonal directions, so the inertia `(d−1, 0, 1)` is not actually proved.
- **`jevalPoly_coeff0`** (`TaylorJets.lean:274`) covers coefficient 0 only, while the receipt says "arbitrary-order polynomial jet composition".
- **`bivariate_dikin_product_bernstein_cert`** (`BernsteinBregman.lean:988-994`): the docstring says the value lies in `[1/4, 121/36]`, but only the lower bound is proved. The link between `bernEval2` and the product of two `bernEval1` values is also unproved.
- **`bregman_F4_cone_global_bernstein_pos`** (`:749`) calls q* the "m-projection", which is not proved.
- **`bregman_F4_cone_exterior_sign_reversal`** is a "phase boundary" only in the sense that `p_ext = 2q* − p_int`, a reflection where linearity forces the sign flip.
- **`BruhatTitsRG.lean:3` and `STRIKE3_RECEIPT.md:21`:** the "ℵ₀ → 𝔠" dichotomy label has no cardinality content.
- **Box (b) "sharp" constant:** no tightness witness is proved.

### LOW

- **L1.** I could not run the build, the axiom sweep or the Python verifier. The receipt's results (`STRIKE3_RECEIPT.md:60-66`) and its SHA-256 values are not independently confirmed. That includes `min_b66 = 3036929493/2097152`; the denominator 2²¹ is at least consistent with the patch's 1/16 grid.
- **L2.** Line counts in `STRIKE3_RECEIPT.md:79-84` are off by one against the reader for RatQ (1199), WaterWaveJets (985) and BernsteinBregman (1011). The receipt also lists 8 codes while claiming "9/9".
- **L3.** The novelty tags (`N1`, `N1+`, `N2 candidate`) are honestly marked "pending", but the citations have no years, DOIs or arXiv IDs. The exceptions are Zakharov (1968), Craig–Sulem (1993), Bernstein (1912), Amari–Nagaoka (2000) and Nesterov–Nemirovski (1994). Kozyrev, Bendikov et al. and Gubser et al. have no year or ID. Part A works for any `p ≥ 2`, not only primes, so the "p-adic" framing is broader than the proofs need.
- **L4.** In `NonVacuity.lean:51`, the witness `r3 = 7/5` is a rational lower bracket for √2, not the actual `r3`. The substantive content is in `lem_hw…` (`WaterWaveJets.lean:325`).

---

## Required before promotion

1. Add `LICENSE`, `ATTRIBUTION.md` and SPDX headers, and remove the track and STRIKE IDs (H3).
2. Rewrite the R5 controls so that each failure is caught inside the real verifier computation rather than by an input guard, and align Python B1 with the Lean statement (H1).
3. Formalize the exact statement of the external lemma, or downgrade the claim to "counterexample to the constant-1 inequality `1 ≤ r1+r2−r3`" (H2).
4. Require exactly 241 audited lines with theorem-name matching, make `--skip-live-lean` return non-PASS, and extend the banned-token list (M2).
5. Fix or relabel the tautological and overclaimed items (M3–M5), and either restrict the Part A sandwich to power-law weights or validate it for arbitrary `w` (M1).

**PROMOTE_TO_F0_AND_UPSTREAM: NO**
