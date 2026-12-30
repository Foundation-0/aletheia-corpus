# Ext visibility in the rank-two and rank-three apartment models

The standalone library contains **131 named theorems** in the namespace
`ShtukaExtVisibility`. It uses Lean 4.37.1, commit
`6be762c4573d467cf3159beda61a8e74cc269a36`. The only external Lean import is
`Init`. The Lake manifest has no package dependencies.

## Scope of the statements

The proofs distinguish two hypotheses that matter for the proposed dichotomy.

* **Image algebra.** The diagonal action and the extension lift are both generators.
  Over the rationals, a single upper-triangular matrix with distinct diagonal
  entries satisfies a linear relation on its generated algebra. It cannot
  generate the full Borel. This obstruction is proved in
  [single_misses_unit](ShtukaExtVisibility/ParabolicOneBit.lean#L85).
* **Apex.** The integer apartment has a unique least fixed level for a nonzero
  class. In the full tree coordinate model, a nontrivial torus can still fix
  several vertices at that level. For a unit character value χ different from
  one, uniqueness holds exactly when vₚ(χ − 1) = 0. The ball for the
  horoball count is centered at the axial boundary vertex.

The mathematical inputs were the sections on fixed sets, scaling, image algebras
and stability in the supplied extension report, together with the sector,
product formula and model tests in the supplied biextension report. The
uncompiled sketch supplies no proof terms or dependencies.

## Results by module

### Trace and image algebra

[ParabolicOneBit.lean](ShtukaExtVisibility/ParabolicOneBit.lean) proves the
determinant identity for the characteristic polynomial over a commutative
ring. Both the coefficients and all word traces are unchanged by erasing
strict entries. For rational generators diag(a,d) and [[a,c],[0,d]] with
a ≠ d, `Generated` is the inductive closure under the unit, addition,
subtraction, scalar multiplication and multiplication. The proof constructs
both diagonal matrix units. It obtains the strict entry by subtraction.

* `one_bit` identifies equality of the generated algebras with equivalence
  of the two zero tests. `dimension_two` and `dimension_three` give injective
  linear coordinate maps from functions on Fin 2 and Fin 3 onto the images.
* `nonzero_conjugation` and `conjugate_image` transport the generators and
  the whole image by diag(c₁/c₂,1).
* `ring_trace_radical` tests both diagonal blocks with transposed matrix
  units for arbitrary block sizes. The radical consists exactly of the
  strict block. `nonzero_radical` exhibits an element for positive block
  sizes, and `trace_dual_blind` proves equality of the trace functionals.

### Fixed sets and arithmetic

[BruhatTitsApex.lean](ShtukaExtVisibility/BruhatTitsApex.lean) works in
discrete valuation coordinates. `homothety_iff` identifies simultaneous
shifts of the two lattice exponents. The difference k labels the apartment.
The transverse coordinate encodes the negative digits of the offset y in
the normalized basis (e₁, ℓᵏe₂ + y e₁). The integrality and ball predicates
are the coordinate model for stability and elementary divisors. The proof
does not construct the field of ℓ-adic numbers or a general building.

* `half_ray` and `unique_apex` derive k ≥ −v and its least element from
  integrality for every translation of order at least v. Infinite valuation
  gives a line unbounded below. `torus_rigidity` gives the exact uniqueness
  condition in the tree. For example, at 2 the unit 3 gives depth one.
* For χ = 1, `horoball` imposes no transverse restriction. The boundary is
  an unbounded family of vertices. At the boundary, the radius constraint
  reduces to 2r ≤ R for a denominator depth r. `horoball_apex_count`
  gives a bijection with Fin (ℓ^(R / 2)), using natural number division.
* `valuation_mul` proves additivity of the prime order computed from a
  rational numerator and denominator. `apex_shift` gives
  k₀(λc,p) = k₀(c,p) − vₚ(λ) for every prime. `complete_exists`,
  `outside_support` and `reconstruct` justify the finite product over any
  duplicate-free list covering the prime divisors.
* With k₀ = −v, the scale is ∏ p^(−k₀) = |c|. For n a positive integer,
  `ratio` proves scale(nc)² / scale(c)² = n². The separate
  `height_ratio` theorem uses the rank-one law h(nP₀) = n² h(P₀) and
  h(P₀) ≠ 0 as explicit hypotheses. Absolute height normalization and the
  arithmetic identification with a Selmer group are outside this model.
* `product_formula` proves ∏ p^k₀ · |c| = 1 for every nonzero rational.
  `artin_whaples` derives ∑ k₀(p) log p + log |c| = 0 for any logarithm
  into a commutative ring satisfying log 1 = 0 and the positive product law.
  This includes the signed integer power law, proved in `log_power`.

### Three-step sector

[BiextensionSector.lean](ShtukaExtVisibility/BiextensionSector.lean) derives
the inequalities x ≥ −α, y ≥ −β, x+y ≥ −min(ν,α+β) from the three generator
tests. Minimality quantifies over the coordinatewise partial order.
For ν ≥ α+β the sole minimum is (−α,−β). For ν < α+β the tips are
(−α+t,−ν+α−t) with 0 ≤ t ≤ τ = α+β−ν. The uniform width is
max(0,α+β−ν). `tip_cardinality` proves the bijection with Fin (width+1)
and `distinct_tips` exhibits two vertices when the cut is genuine.
The doubled-coordinate midpoint equations have a solution exactly for even
width, and every integral midpoint is itself a tip.

### Attainment and inversion

[KempfNessInversion.lean](ShtukaExtVisibility/KempfNessInversion.lean) computes
the squared Frobenius norm on the specified rational diagonal conjugation
path. For c = 0 every positive parameter attains a²+d². For c ≠ 0 every
positive parameter has strictly larger norm. For 0 < t ≤ ε/(|c|+1), the
excess is strictly less than ε². This implies the linear tolerance for
0 < ε ≤ 1. Larger tolerances use the bound at one. `escape_limit` proves
the right-hand limit and `infimum` proves the greatest-lower-bound property
over the positive rationals. `inversion` pairs this with unique endpoint
attainment for precisely the nonzero classes on the apartment.

### Independence in finite matrix models

[DerivedShtukaModels.lean](ShtukaExtVisibility/DerivedShtukaModels.lean)
uses rank-two data at 5, with standard rigidified graded lattices. The
five predicates test residual rigidity, integral filtered realization,
existence of a twisted perfect pairing, splitting and metric compatibility,
and multiplicative readout invariance. The test scalars are 2, 3, 5/7,
12 and −1/10. The weight-one proof covers every nonzero rational.

| Witness | DS1 | DS2 | DS3 | DS4 | DS5 |
|---|---|---|---|---|---|
| Reducible plane with diag(2,1) | Fail | Pass | Pass | Pass | Pass |
| Extension entry 1/5 | Pass | Fail | Pass | Pass | Pass |
| Two lines with diag(4,1) and twist 2 | Pass | Pass | Fail | Pass | Pass |
| Metric diag(1,−1) | Pass | Pass | Pass | Fail | Pass |
| Archimedean weight zero | Pass | Pass | Pass | Pass | Fail |
| Kummer pair with entry 5 | Pass | Pass | Pass | Pass | Pass |

The witnesses use actual matrix and arithmetic predicates. They specialize
the finite tests to rank two. In particular, the third witness rules out
every compatible nondegenerate form by the equivariance equations.
`independence` proves the full truth table for the five negative witnesses.
`pairwise_independence` extracts both directions for distinct tests.
`kummer_obstruction` constructs E₁₂ = (U₅ − I)/5 and proves the failure of
the nondegeneracy condition required by trace rigidity. These are model-level
statements about the five tests and the trace obstruction. They do not
construct a derived category or a global arithmetic shtuka.

## Verification receipts

A clean build on the pinned toolchain completed all 15 Lake jobs with exit
code **0** and zero warnings. The setup JSON for each library module
confirmed `warningAsError = true`. The audit command used
`-DwarningAsError=true` and returned **0**. All seven Lean files passed the
import and source scans. They contain no proof holes, custom axioms, native
decision procedures, unsafe declarations, internal identifiers or host paths.

The count includes explicit `theorem` declarations only. The audit also
covers 90 definitions, 5 abbreviations, 7 structures and 3 inductive
declarations. The library root only imports modules. The audit module
contains commands and declares no new theorems.

| Dependencies reported by Lean | Theorems | All explicit declarations |
|---|---:|---:|
| None | 4 | 46 |
| `propext` | 10 | 16 |
| `propext`, `Classical.choice` | 0 | 3 |
| `propext`, `Classical.choice`, `Quot.sound` | 117 | 171 |
| **Total** | **131** | **236** |

The verifier matches each name in [AxiomAudit.lean](AxiomAudit.lean)
against the source inventory and checks its reported dependencies against
the three-name allowlist. The raw [axiom output](receipts/axioms.txt),
[inventory](receipts/inventory.txt), [toolchain](receipts/toolchain.txt) and
[build output](receipts/build.txt) are included.

### Fresh kernel replay

Each invocation checks exactly one module together with its imports, using
`lake env "$HOME/.local/bin/leanchecker" --fresh MODULE`. The
[exit-code file](receipts/leanchecker.tsv) lists the full module names.

| Module | Theorems | Explicit declarations | Fresh RC |
|---|---:|---:|---:|
| `ShtukaExtVisibility.BiextensionSector` | 10 | 17 | 0 |
| `ShtukaExtVisibility.BruhatTitsApex` | 51 | 72 | 0 |
| `ShtukaExtVisibility.DerivedShtukaModels` | 23 | 66 | 0 |
| `ShtukaExtVisibility.KempfNessInversion` | 16 | 24 | 0 |
| `ShtukaExtVisibility.ParabolicOneBit` | 31 | 57 | 0 |
| `ShtukaExtVisibility` | 0 | 0 | 0 |
| `AxiomAudit` | 0 | 0 | 0 |
| **Total** | **131** | **236** | **7 of 7 passed** |

Each of the six library sources also passed a separate
`lake env lean -DwarningAsError=true` invocation. A second audit produced
byte-identical output.

## Reproduction

Run the commands below from the directory containing `lakefile.toml`.
The checksum command checks the supplied snapshot. Rebuilding can change
the timing lines in the build receipt.

```sh
sha256sum -c SHA256SUMS
lake clean
python3 verify.py
```

The [verification script](verify.py) uses the Python standard library to
orchestrate Lake, check the audit inventory, and collect the individual
kernel exit codes. The Lean library itself uses only the pinned toolchain.
The checksum manifest covers the configuration, sources, script, receipts
and report. Build products and the pre-existing session log are excluded.
