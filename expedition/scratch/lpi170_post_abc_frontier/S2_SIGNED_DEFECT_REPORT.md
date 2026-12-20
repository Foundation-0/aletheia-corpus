# LPI-170 Strike S2 — Signed-Defect Curvature–Rigidity Calculus

Artifact: `SignedDefectCalculus.lean` (this directory), 37 theorems, Lean core only (no Mathlib).
sha256 `bb9eb4ebc182a4e5eeab7fd6a42c32c8b972f0afd59872069c92e56a8c8f7c72`

## 1. Symbolic framework

Model space: the integer lattice `V = ℤ × ℤ` with the one-parameter family of signed forms

    Q_σ(u) = u₁² + σ·u₂²        σ > 0 Hilbert,  σ = 0 degenerate,  σ < 0 Krein.

| Leg | Object | Lean name |
|---|---|---|
| (a) CAT(0) | comparison defect `Φ(a,b,c,m₄) = m₄ − 2a − 2b + c`, with `a=d²(x,y)`, `b=d²(x,z)`, `c=d²(y,z)`, `m₄=4d²(x,mid(y,z))`; CAT(0) ⇔ `Φ ≤ 0` | `cmpDefect`, `midDefect` |
| (b) signed current | ledger `l : List ℤ` of signed defects, flux `Σ l`, Jordan split `Δ = Δ⁺ − Δ⁻`, telescoping current `chain f a l` of a readout `f` along a path | `posPart`, `negPart`, `chain`, `endpt` |
| (c) isometric readout | `FullNorm σ f : ∀ u, Q_σ(f u) = Q_σ(u)`; dilation `smul c`; Pell boost `boost D a b` with norm `nrm D a b = a² − D b²` | `FullNorm`, `smul`, `boost`, `nrm` |

Calculus in one line: **curvature sign (a) + conservation (b) ⇒ rigidity; readouts (c) transport the current exactly; none of it uses positivity of `Q`.**

1. Flatness is signature-free: `Φ_σ(x,y,z) = 0` for every `σ` (T1).
2. One-signed + conserved ⇒ zero: `Φᵢ ≤ 0`, `ΣΦᵢ = 0` ⇒ all `Φᵢ = 0` (T2, T3).
3. Exact balance: `ΣΔ = 0` ⇒ `ΣΔ⁺ = ΣΔ⁻` and each `Δ⁻(a) ≤ ΣΔ⁺` (T4).
4. Closed loop: `Σ chain f = f(end) − f(start)`; closed + monotone ⇒ every increment is `0` (T5).
5. Scale: `Q(cu)·Q(v) = Q(u)·Q(cv)`; `Φ(k·data) ≤ 0 ⇔ Φ(data) ≤ 0` for `k > 0` (T6).
6. Composition: `FullNorm` closed under `∘`; boosts compose by Brahmagupta, commute, norms multiply; conserved CAT(0) ledgers glue and stay flat (T7, T9, T10).
7. Transport: `chain Q_σ (f a) (l.map f) = chain Q_σ a l` for any full-norm `f` (T8).

## 2. Classical assumptions dropped

| Classical (Hilbert) assumption | Status here | Witness |
|---|---|---|
| `Q(u) ≥ 0` | dropped | `Q₋₁(0,1) < 0` (T11) |
| `Q(u) = 0 ⇒ u = 0` | dropped | `Q₋₁(1,1) = 0`, `(1,1) ≠ 0` (T11) |
| Gram kernel PSD (Schoenberg) | dropped | tripod energy `−6` at `(1,1,1)`, `+8` at `(1,−1,0)` (`tripod_data`) |
| Isometry orbits bounded in the Hilbert norm | dropped | Pell orbit: `Q₋₂ = 1` forever, `Q₁ ≥ n+1` (T14) |
| Division / inverses for scale invariance | dropped | T6 is stated cross-multiplied over ℤ |

Kept: commutative-ring identities and the order on ℤ.

## 3. Verbatim Lean signatures (headline theorems)

```lean
theorem flat_rigidity (σ : Int) (x y z : V) : midDefect σ x y z = 0                      -- T1
theorem confinement (l : List Int) (hs : ∀ a ∈ l, 0 ≤ a) (h : l.sum = 0) : ∀ a ∈ l, a = 0 -- T2
theorem cat0_conserved_flat (cells : List Int) (hcat : ∀ Φ ∈ cells, Φ ≤ 0)
    (hcons : cells.sum = 0) : ∀ Φ ∈ cells, Φ = 0                                         -- T3
theorem defect_balanced_by_opposing_flux (l : List Int) (hcons : l.sum = 0) :
    (l.map posPart).sum = (l.map negPart).sum ∧
    ∀ a ∈ l, negPart a ≤ (l.map posPart).sum                                             -- T4
theorem closed_monotone_loop_rigid (f : V → Int) (a : V) (l : List V)
    (hclosed : endpt a l = a) (hmono : ∀ d ∈ chain f a l, 0 ≤ d) :
    (chain f a l).sum = 0 ∧ ∀ d ∈ chain f a l, d = 0                                     -- T5
theorem ratio_scale_invariant (σ c : Int) (u v : V) :
    Q σ (smul c u) * Q σ v = Q σ u * Q σ (smul c v)                                      -- T6
theorem cat0_sign_scale_invariant (k a b c m4 : Int) (hk : 0 < k) :
    cmpDefect (k * a) (k * b) (k * c) (k * m4) ≤ 0 ↔ cmpDefect a b c m4 ≤ 0
theorem FullNorm.comp {σ : Int} {f g : V → V} (hf : FullNorm σ f) (hg : FullNorm σ g) :
    FullNorm σ (fun u => f (g u))                                                        -- T7
theorem FullNorm.chain_eq {σ : Int} {f : V → V} (hf : FullNorm σ f) (l : List V) :
    ∀ a, chain (Q σ) (f a) (l.map f) = chain (Q σ) a l                                   -- T8
theorem boost_comp_braid (D a b c d : Int) (u : V) :
    boost D a b (boost D c d u) = boost D (a * c + D * b * d) (a * d + b * c) u ∧
    boost D a b (boost D c d u) = boost D c d (boost D a b u) ∧
    nrm D (a * c + D * b * d) (a * d + b * c) = nrm D a b * nrm D c d                    -- T9
theorem glue_stable (l₁ l₂ : List Int) (h₁ : l₁.sum = 0) (h₂ : l₂.sum = 0)
    (c₁ : ∀ Φ ∈ l₁, Φ ≤ 0) (c₂ : ∀ Φ ∈ l₂, Φ ≤ 0) :
    (l₁ ++ l₂).sum = 0 ∧ (l₁ ++ l₂).sum = (l₂ ++ l₁).sum ∧ ∀ Φ ∈ l₁ ++ l₂, Φ = 0          -- T10
theorem krein_positivity_fails_rigidity_holds :
    Q (-1) (1, 1) = 0 ∧ ((1, 1) : V) ≠ (0, 0) ∧ Q (-1) (0, 1) < 0 ∧
    (∀ x y z : V, midDefect (-1) x y z = 0)                                              -- T11
theorem tripod_data :
    cmpDefect 4 4 4 4 = -8 ∧ gramE 1 1 1 4 4 4 1 1 1 = -6 ∧ gramE 1 1 1 4 4 4 1 (-1) 0 = 8
theorem tripod_not_hilbert {σ : Int} (hσ : 0 ≤ σ) (o p1 p2 p3 : V) :
    ¬ (Q σ (sub p1 o) = 1 ∧ Q σ (sub p2 o) = 1 ∧ Q σ (sub p3 o) = 1 ∧
       Q σ (sub p1 p2) = 4 ∧ Q σ (sub p1 p3) = 4 ∧ Q σ (sub p2 p3) = 4)                  -- T12
theorem tripod_not_flat (σ : Int) (x y z : V) :
    ¬ (Q σ (sub x y) = 4 ∧ Q σ (sub x z) = 4 ∧ Q σ (sub y z) = 4 ∧ Q σ (dbl x y z) = 4)
theorem tripod_forces_positive_flux (l : List Int) (hcons : l.sum = 0) (h : (-8 : Int) ∈ l) :
    8 ≤ (l.map posPart).sum ∧ ∃ b, b ∈ l ∧ 0 < b                                         -- T13
theorem orbit_signed_conserved_euclid_unbounded (n : Nat) :
    0 ≤ (orbit n).1 ∧ 0 ≤ (orbit n).2 ∧ (n : Int) + 1 ≤ Q 1 (orbit n) ∧
    Q (-2) (orbit n) = 1                                                                 -- T14
```

Supporting: `gram_flat`, `gram_nonneg`, `Q_smul`, `cmpDefect_scale`, `boost_norm`, `boost_fullNorm`,
`pell_fullNorm`, `euclid_inflation`, `flux_split`, `telescope`, `offline_forces_opposing`, etc.

Requirement map: exact cancellation/rigidity = T3 (+T2, T5); exact counterexample (Hilbert
positivity fails, signed rigidity holds) = T11, T12, T14; composition/braid stability = T7, T9, T10.

## 4. Verification transcript

```
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ lean -o SignedDefectCalculus.olean SignedDefectCalculus.lean     # 0 errors, 0 warnings, ~1.1 s
'SignedDefect.flat_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.gram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.cat0_conserved_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.defect_balanced_by_opposing_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.closed_monotone_loop_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.ratio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.cat0_sign_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.FullNorm.comp' does not depend on any axioms
'SignedDefect.FullNorm.chain_eq' depends on axioms: [propext]
'SignedDefect.boost_comp_braid' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.glue_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.krein_positivity_fails_rigidity_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.tripod_not_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.tripod_not_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.tripod_forces_positive_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedDefect.orbit_signed_conserved_euclid_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
$ LEAN_PATH=/tmp/lpi170_s2 leanchecker -v SignedDefectCalculus
replaying SignedDefectCalculus
leanchecker exit=0
$ grep -cwE 'sorry|admit|axiom|native_decide|unsafe' SignedDefectCalculus.lean
0
```

Every listed theorem's axiom set is a subset of `[propext, Classical.choice, Quot.sound]`
(equal for 15 of 17, empty for `FullNorm.comp`, `[propext]` for `FullNorm.chain_eq`).
The "strictly subset" wording of the brief is therefore met only for those two; the rest use
exactly the three standard axioms (via `omega`/`grind`/`simp`), nothing else.

## 5. Bridge to existing artifacts

Identifiers seen this run (signature grep only, bodies not read):

| Existing | This file | Relation |
|---|---|---|
| `DazeConservedCurrent.conserved_current_confinement` (finite `ι`, isometry hypothesis `hW_iso : Σ normSq (W x i) = Σ normSq (x i)`) | `confinement`, `cat0_conserved_flat`, `FullNorm` | same shape: isometric readout ⇒ conserved current ⇒ one-signed defects vanish. Integer skeleton only. |
| `summable_current_balance_confinement` (weights `(1 − p^{1−2 Re s})·normSq (η i)`) | `defect_balanced_by_opposing_flux`, `offline_forces_opposing` | the sign of each weight is the sign of the defect; T4 is the finite exact balance. Summable case not covered. |
| `DazeContinuumSeam.starKernel_not_posSemidef`, `star_no_embedding`, `prime_log_star_no_embedding` | `tripod_data`, `tripod_not_hilbert`, `tripod_not_flat` | unit-leg star: same non-PSD kernel; here additionally its CAT(0) defect `−8` and indefiniteness. |
| `DazeContinuumSeam.cayley_julia_dilation`, `integral_cell_iff` | `boost_norm`, `boost_comp_braid`, `ratio_scale_invariant` | dilation/boost covariance; not machine-linked. |
| `Lib/CatZero/Basic.inner_def : ⟪x,y⟫ = (‖x‖² + ‖y‖² − dist x y²)/2` | entries `d0i + d0j − dij` of `gramE` (= 2⟪·,·⟫) | identical polarization convention, doubled to stay in ℤ. |
| `CatZeroCone` inequalities (`two_mul_inner_le`, `dist_coneAdd_coneAdd_sq_le_add`) | `cmpDefect ≤ 0` | same curvature sign; no instance constructed. |

Not found: the brief's identifier `signedDefect` does not occur in `DazeConservedCurrent.lean`,
and a 10 s tree search for a `HasFullNorm` definition timed out without a hit. `FullNorm` here
is my stand-in for it; the correspondence with `Foundation-0/continuum`'s `HasFullNorm` and with
`Foundation-0/math0` is by statement shape and is **unchecked** against those sources.
Porting path: the file is Mathlib-free, so it imports unchanged into either repo; replacing
`Int` by a `CommRing`/`LinearOrderedCommRing` and `List` by `Finset` sums is the next step.

## 6. Honest scope (my usage of the levels)

- **N0 — machine-checked here.** All 37 theorems, in the model `(ℤ², Q_σ)` and finite integer
  ledgers. Exact, no approximations.
- **N1 — structural bridge, not machine-linked.** The correspondences in §5. No theorem here
  imports or is imported by the DAZE, continuum or CatZero files.
- **N2 — not claimed.**
  - Nothing about ζ, RH, abc, or any analytic statement; no infinite sums, no `dμ/μ` integral
    (T6 is the algebraic shadow of scale invariance only).
  - No general CAT(0) space or Krein space: dimension 2, integer coefficients, diagonal forms.
    `tripod_not_hilbert` excludes planes `(ℤ², Q_σ≥0)`, not all Hilbert spaces (the Mathlib
    `star_no_embedding` covers that).
  - "Braid" is the exchange law only: boosts commute, so no Yang–Baxter relation is proved or
    meaningful here.
  - `flat_rigidity` makes `midDefect` identically zero, so strict curvature enters only through
    abstract data (`cmpDefect`), not through a constructed non-flat space.
  - `orbit_euclid_ne` is a weak corollary (trivial disjunct at `n = 0`); the content is T14.
