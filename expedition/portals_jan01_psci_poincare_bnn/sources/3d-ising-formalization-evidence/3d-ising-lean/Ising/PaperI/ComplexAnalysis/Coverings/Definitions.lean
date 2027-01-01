import Ising.Shared.Foundations.CollectedResults

/-!
# Finite-covering realization and Green functions: definitions

All definitions for the formalisation of Lemma `lem:cover` (finite-covering realization,
`manuscript/ising_obstructions_combined.tex` l.2401-2430) and Lemma `lem:green` (a Green-function
estimate, l.2432-2487), collected in one file so that the locked statements of the stage files
`CombRS*.lean` cannot drift.

* Function theory on a complex curve `S` (a `ChartedSpace ℂ S`), read in the preferred chart
  `chartAt ℂ q` as Mathlib does for `MDifferentiableAt`: `combRS_MMeromorphicAt`,
  `combRS_MHarmonicAt`; the sublevel set `S_R = π⁻¹(|z| < R)` (`combRS_sublevel`), regular values,
  the Green-function predicate `combRS_IsGreenFn`, the hypothesis bundle `combRS_CoverData`
  ("`π`, `p` as in Lemma `lem:cover`"), fibre sums.
* Potential theory used for the existence of the Green function (Perron's method): the plane
  Poisson integral `combRS_poisson`, continuous subharmonic functions in the comparison sense
  `combRS_SubharmonicOn`, the Poisson modification on a coordinate disc `combRS_poissonMod`, the
  Perron family of the Green function `combRS_greenFamily` and its upper envelope
  `combRS_greenPerron`.
* The concrete Riemann surface of Lemma `lem:cover`: the Puiseux data `combRS_PuiseuxData a` of a
  monic polynomial `P_z(Y) = Yⁿ + Σ a_j(z) Yʲ` near its bad set (`artAlgBad a`), the point type
  `combRS_Pt D = S° ⊕ (branch points)` with `S° = combRS_Good a ⊆ ℂ × ℂ`, the projection
  `combRS_proj` (`π`), the function `combRS_val` (`υ`), the branch parametrisations
  `combRS_branchMap` (`t ↦ (c + tᵉ, φ(t))`) and the final topology `combRS_topology`.
  Charts and the manifold structure are built in `CombRSSpaceTop.lean` / `CombRSSpaceMfd.lean`.

No statement is proved here; there is nothing to prove.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-! ## Function theory on a complex curve -/

section Curve

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- `υ : S → ℂ` is meromorphic at `q` (l.2402, "a meromorphic function `υ` on `S`"): in the
preferred chart at `q` it is meromorphic at the image of `q`. The value at a pole is junk. -/
def combRS_MMeromorphicAt (υ : S → ℂ) (q : S) : Prop :=
  MeromorphicAt (υ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)

/-- `u : S → ℝ` is harmonic at `q` (l.2433, l.2451): in the preferred chart at `q` it is
harmonic on a neighbourhood of the image of `q`. -/
def combRS_MHarmonicAt (u : S → ℝ) (q : S) : Prop :=
  InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)

/-- The sublevel set `S_R = π⁻¹(|z| < R)` (l.2433). -/
def combRS_sublevel (π : S → ℂ) (R : ℝ) : Set S :=
  π ⁻¹' ball (0 : ℂ) R

/-- `z` is a regular value of `π`: the derivative of `π` vanishes at no point of the fibre
`π⁻¹(z)` (so `π` is unramified over `z`; l.2445, "outside the moduli of the critical values"). -/
def combRS_RegularValue (π : S → ℂ) (z : ℂ) : Prop :=
  ∀ q, π q = z → mfderiv 𝓘(ℂ) 𝓘(ℂ) π q ≠ 0

/-- `g` is the positive Dirichlet Green function of `S_R` with pole `p` and regular part `r` in
the coordinate `z = π` (l.2433-2436): `g` is harmonic and positive on `S_R \ {p}`, tends to `0`
at every frontier point of `S_R`, and near `p` agrees with `-log |π| + u` for a function `u`
harmonic at `p` with `u(p) = r`, so that `g = -log |π| + r + o(1)`. -/
def combRS_IsGreenFn (π : S → ℂ) (p : S) (R : ℝ) (g : S → ℝ) (r : ℝ) : Prop :=
  (∀ q ∈ combRS_sublevel π R, q ≠ p → combRS_MHarmonicAt g q) ∧
  (∀ q ∈ combRS_sublevel π R, q ≠ p → 0 < g q) ∧
  (∀ q₀ ∈ frontier (combRS_sublevel π R),
    Tendsto g (𝓝[combRS_sublevel π R] q₀) (𝓝 0)) ∧
  ∃ u : S → ℝ, combRS_MHarmonicAt u p ∧ u p = r ∧
    ∀ᶠ q in 𝓝[≠] p, g q = -Real.log ‖π q‖ + u q

/-- The hypotheses "`π : S → ℂ` and `p` as in Lemma `lem:cover`" of Lemma `lem:green`
(l.2402, l.2433): `π` is holomorphic and proper with fibres of bounded cardinality,
`π(p) = 0`, and `p` is unramified (`dπ_p ≠ 0`, so `z = π` is a local coordinate at `p`). The
space `S` itself carries the instances `T2Space`, `ConnectedSpace` and
`IsManifold 𝓘(ℂ) ω S` in the statements that use this bundle. -/
structure combRS_CoverData (π : S → ℂ) (p : S) : Prop where
  /-- `π` is holomorphic. -/
  holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π
  /-- `π` is proper. -/
  proper : IsProperMap π
  /-- `π` has finite degree: the fibres have at most `d` points. -/
  finDeg : ∃ d : ℕ, ∀ z : ℂ, (π ⁻¹' {z}).encard ≤ d
  /-- `p` lies over `0`. -/
  over0 : π p = 0
  /-- `p` is unramified. -/
  unram : mfderiv 𝓘(ℂ) 𝓘(ℂ) π p ≠ 0

/-- The fibre sum `N_g(z) = Σ_{q ∈ π⁻¹(z)} g(q)` (finite for a map of finite degree). It is the
push-forward used to replace the Green-function symmetry in the proof of `lem:green`
(repair of l.2447-2459: `N_g(z) = log (R/|z|)` for the Green function `g` with pole `p`). -/
def combRS_fiberSum (π : S → ℂ) (g : S → ℝ) (z : ℂ) : ℝ :=
  ∑ᶠ q ∈ π ⁻¹' {z}, g q

end Curve

/-! ## Potential theory for Perron's method -/

/-- The Poisson integral of `φ` over the circle `|ζ - c| = r`, evaluated at `w`:
`P[φ](w) = avg_{|ζ - c| = r} P_c(w, ζ) φ(ζ)` with Mathlib's `poissonKernel c w ζ`. -/
def combRS_poisson (φ : ℂ → ℝ) (c : ℂ) (r : ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel c w • φ) c r

section Perron

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- `v` is a continuous subharmonic function on `U` in the comparison sense (used by Perron's
method behind "the positive Dirichlet Green function", l.2433, l.2445): `v` is continuous on `U`
and for every open `W` with compact closure inside `U` and every `h` continuous on `closure W`
and harmonic on `W`, `v ≤ h` on the frontier of `W` implies `v ≤ h` on `W`. This definition is
chart-free, hence invariant under holomorphic changes of coordinates. -/
def combRS_SubharmonicOn (v : S → ℝ) (U : Set S) : Prop :=
  ContinuousOn v U ∧
    ∀ W : Set S, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∀ h : S → ℝ, ContinuousOn h (closure W) → (∀ q ∈ W, combRS_MHarmonicAt h q) →
        (∀ q ∈ frontier W, v q ≤ h q) → ∀ q ∈ W, v q ≤ h q

open scoped Classical in
/-- The Poisson modification of `v` on the disc of radius `r` about `q` in the preferred chart at
`q`: inside the disc `v` is replaced by the Poisson integral of its values on the circle, outside
it is unchanged (the basic operation of Perron's method). -/
def combRS_poissonMod (v : S → ℝ) (q : S) (r : ℝ) : S → ℝ := fun x ↦
  if x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r then
    combRS_poisson (v ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) r (chartAt ℂ q x)
  else v x

/-- An admissible disc for the Poisson modification on `U`: `q ∈ U`, `r > 0`, and the closed
disc of radius `r` about `q` in the preferred chart at `q` lies in the chart target and is mapped
into `U` by the inverse chart. -/
def combRS_AdmDisc (U : Set S) (q : S) (r : ℝ) : Prop :=
  q ∈ U ∧ 0 < r ∧ closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
    (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r ⊆ U

/-- The Perron family of the Green function of `S_R` with pole `p` (l.2433): continuous
subharmonic functions on `S_R \ {p}` that are `≤ 0` outside a compact subset of `S_R` and satisfy
`v + log |π| ≤ C` near `p`. -/
def combRS_greenFamily (π : S → ℂ) (p : S) (R : ℝ) : Set (S → ℝ) :=
  {v | combRS_SubharmonicOn v (combRS_sublevel π R \ {p}) ∧
    (∃ K : Set S, IsCompact K ∧ K ⊆ combRS_sublevel π R ∧
      ∀ q ∈ combRS_sublevel π R \ K, v q ≤ 0) ∧
    ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] p, v q + Real.log ‖π q‖ ≤ C}

/-- The upper envelope `q ↦ sup_{v ∈ 𝓕} v(q)` of a family of functions (Perron's method). -/
def combRS_perronSup (𝓕 : Set (S → ℝ)) (q : S) : ℝ :=
  sSup ((fun v ↦ v q) '' 𝓕)

/-- The Perron solution `g_R = sup combRS_greenFamily`: the Green function of `S_R` with pole `p`
once `R` is large (`CombRSGreenExist.lean`). -/
def combRS_greenPerron (π : S → ℂ) (p : S) (R : ℝ) : S → ℝ :=
  combRS_perronSup (combRS_greenFamily π p R)

end Perron

/-! ## The concrete Riemann surface of Lemma `lem:cover` -/

section Space

variable {n : ℕ} (a : Fin n → ℂ → ℂ)

/-- Puiseux data of `P_z(Y) = Yⁿ + Σ a_j(z) Yʲ` at its bad points (l.2416-2422): for every bad
point `c` a radius `rad c` (the discs `|z - c| < rad c` about distinct bad points are disjoint),
the cycles `i < m c` of the local monodromy with lengths `e c i ≥ 1` and single-valued branches
`φ c i`, meromorphic at `t = 0` and analytic on `0 < |t|ᵉ < rad c`, such that on the punctured
disc the roots of `P_z` are exactly the values `φ c i (t)`, `tᵉ = z - c`, counted once each. The
field `mem_good` is the consequence of `roots` used to define the branch parametrisations. -/
structure combRS_PuiseuxData where
  /-- The radius of the punctured disc about a bad point. -/
  rad : ℂ → ℝ
  /-- The number of cycles of the local monodromy at a bad point. -/
  m : ℂ → ℕ
  /-- The length of a cycle. -/
  e : (c : ℂ) → Fin (m c) → ℕ
  /-- The single-valued branch of a cycle in the coordinate `t`, `z = c + tᵉ`. -/
  φ : (c : ℂ) → Fin (m c) → ℂ → ℂ
  /-- The radii are positive. -/
  rad_pos : ∀ c, 0 < rad c
  /-- The discs about distinct bad points are disjoint. -/
  rad_disj : ∀ c ∈ artAlgBad a, ∀ c' ∈ artAlgBad a, c ≠ c' → rad c + rad c' ≤ ‖c - c'‖
  /-- Cycle lengths are positive. -/
  e_pos : ∀ c i, 1 ≤ e c i
  /-- The branches are meromorphic at `t = 0`. -/
  mero : ∀ c ∈ artAlgBad a, ∀ i, MeromorphicAt (φ c i) 0
  /-- The branches are analytic on the punctured parameter disc. -/
  analytic : ∀ c ∈ artAlgBad a, ∀ i t, t ≠ 0 → ‖t‖ ^ e c i < rad c → AnalyticAt ℂ (φ c i) t
  /-- On the punctured disc the roots of `P_z` are the values `φ c i t`, `tᵉ = z - c`. -/
  roots : ∀ c ∈ artAlgBad a, ∀ z : ℂ, 0 < ‖z - c‖ → ‖z - c‖ < rad c →
    z ∉ artAlgBad a ∧
      (artAlgPoly a z).roots = ∑ i, (Polynomial.nthRoots (e c i) (z - c)).map (φ c i)
  /-- Each value `φ c i t`, `0 < |t|ᵉ < rad c`, is a root over the good point `c + tᵉ`. -/
  mem_good : ∀ c ∈ artAlgBad a, ∀ i t, t ≠ 0 → ‖t‖ ^ e c i < rad c →
    c + t ^ e c i ∉ artAlgBad a ∧ (artAlgPoly a (c + t ^ e c i)).IsRoot (φ c i t)

/-- The unramified part `S° = {(z, w) : z good, P_z(w) = 0} ⊆ ℂ × ℂ` (l.2412), with the
subspace topology of `ℂ × ℂ`. -/
abbrev combRS_Good : Type :=
  {x : ℂ × ℂ // x.1 ∉ artAlgBad a ∧ (artAlgPoly a x.1).IsRoot x.2}

variable {a}

/-- The branch points (l.2422): a bad point `c` and a cycle `i < m c` of the local monodromy. -/
abbrev combRS_BranchIdx (D : combRS_PuiseuxData a) : Type :=
  Σ c : {c : ℂ // c ∈ artAlgBad a}, Fin (D.m c)

/-- The parameter disc `|t|ᵉ < rad c` of the branch point `b = (c, i)` (`z = c + tᵉ`). -/
abbrev combRS_BranchDom (D : combRS_PuiseuxData a) (b : combRS_BranchIdx D) : Type :=
  {t : ℂ // ‖t‖ ^ D.e b.1 b.2 < D.rad b.1}

/-- The points of the Riemann surface `S` of Lemma `lem:cover` (l.2414-2422): the unramified
points `S°` and one point for every cycle of the local monodromy at every bad point. -/
def combRS_Pt (D : combRS_PuiseuxData a) : Type :=
  combRS_Good a ⊕ combRS_BranchIdx D

/-- The inclusion `S° → S`. -/
def combRS_ptGood (D : combRS_PuiseuxData a) : combRS_Good a → combRS_Pt D :=
  Sum.inl

/-- The branch point `b` as a point of `S`. -/
def combRS_ptBranch (D : combRS_PuiseuxData a) : combRS_BranchIdx D → combRS_Pt D :=
  Sum.inr

/-- The parametrisation `t ↦ (c + tᵉ, φ(t))` of a neighbourhood of the branch point `b = (c, i)`,
`t = 0 ↦ b` (l.2416-2422). -/
def combRS_branchMap (D : combRS_PuiseuxData a) (b : combRS_BranchIdx D) :
    combRS_BranchDom D b → combRS_Pt D := fun t ↦
  if ht : t.1 = 0 then combRS_ptBranch D b
  else combRS_ptGood D ⟨((b.1 : ℂ) + t.1 ^ D.e b.1 b.2, D.φ b.1 b.2 t.1),
    D.mem_good b.1 b.1.2 b.2 t.1 ht t.2⟩

/-- The projection `π : S → ℂ` (l.2402): `(z, w) ↦ z`, `(c, i) ↦ c`. -/
def combRS_proj (D : combRS_PuiseuxData a) : combRS_Pt D → ℂ :=
  Sum.elim (fun x ↦ x.1.1) (fun b ↦ (b.1 : ℂ))

/-- The meromorphic function `υ : S → ℂ` (l.2402): `(z, w) ↦ w`; the junk value `0` at branch
points (which may be poles). -/
def combRS_val (D : combRS_PuiseuxData a) : combRS_Pt D → ℂ :=
  Sum.elim (fun x ↦ x.1.2) (fun _ ↦ 0)

/-- The topology of `S`: the final topology of the inclusion of `S°` (subspace of `ℂ × ℂ`) and
of all branch parametrisations (parameter discs with the subspace topology of `ℂ`). -/
instance combRS_topology (D : combRS_PuiseuxData a) : TopologicalSpace (combRS_Pt D) :=
  TopologicalSpace.coinduced (combRS_ptGood D) inferInstance ⊔
    ⨆ b : combRS_BranchIdx D, TopologicalSpace.coinduced (combRS_branchMap D b) inferInstance

end Space

end

end Ising3D
