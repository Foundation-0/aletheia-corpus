/- Reading edition
Defines tangent directions to algebraic sets via vanishing derivatives, bounds
transcendence degree by tangent rank, and places such tangents inside compatibility loci
and slice tangent spaces.
-/

import P.Shimura.A.AdmissibleVectorChartConditions
import P.MixedShimura.B.BlockSumCurvesAndTranscendenceBounds
import P.PureShimura.P.PolynomialCoordinatesOfPeriodPerturbation
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.N
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura2 PureShimura2.N PureShimura2.N.ComplexStructureProjections PureShimura2.LinearGroup.isChartPlace MixedDatum
open Siegel2 (CoordinateFamily HasTranscendenceDegreeAtMost IsHolomorphicAtIdentity)
open PureShimura2.N.HeightCounting (polynomialFunctions2 point2 hyPos)
open PureShimura2.N.HolomorphicSliceChart (logHeight2 mul_adjoint_eq_one)
open PureShimura2.negStep (liftToGenericFiber)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def IsTangent (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ polynomialFunctions2 (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem transcendence_add_tangent_rank (ta : Siegel2.TranscendenceBoundFromTangentKernel) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : IsHolomorphicAtIdentity w) (h2 : IsHolomorphicAtIdentity s) (h3 : HasTranscendenceDegreeAtMost a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, IsTangent S (w 0) (s 0) Δ → Δ ∈ U) :
    HasTranscendenceDegreeAtMost (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem joinedRays (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem tangent_of_hasDerivAt {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : IsTangent S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (MixedShimura2.N.has_deriv_at_mv_polynomial_eval_zero (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (joinedRays _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem coords_placeCoefficient : HasPolynomialCoordinates (polynomialFunctions2 (ι ⊕ σ)) fun x j => x (.inr j) := fun j => coord_mem_polynomialFunctions (Sum.inr j)
theorem placeCoeff_sub_const {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : HasPolynomialCoordinates 𝓡 f) (a : κ → ℂ) : HasPolynomialCoordinates 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (HasPolynomialCoordinates.const a j)
omit [Fintype ι] in
theorem linear_vanish_on_tangent {κ : Type} (h : IsTangent S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (linearMap_comp_mem coords_placeCoefficient L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem finrank_le_add {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : Datum2} {y y' : Vec2 D.n ℝ} {c : SquareMatrix D.n ℂ} {ξ : Vec2 D.n ℂ}
def hOrderAux (y : Vec2 D.n ℝ) (c : SquareMatrix D.n ℂ) (ξ w : Vec2 D.n ℂ) : Vec2 D.n ℂ := D.pm y *ᵥ (logHeight2 (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem placeCoeff_twisted {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → SquareMatrix D.n ℂ} {ξ w : X → Vec2 D.n ℂ} (h1 : BoundedEntries 𝓡 c) (h2 : HasPolynomialCoordinates 𝓡 ξ)
    (h3 : HasPolynomialCoordinates 𝓡 w) : HasPolynomialCoordinates 𝓡 fun x => hOrderAux y (c x) (ξ x) (w x) := (BoundedEntries.const _).modularAction ((inverse_entries_mem h2.e2).modularAction (h1.modularAction h3))
theorem productCorr_lift {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → SquareMatrix D.n ℂ} (h : BoundedEntries 𝓡 c) (N : ℕ) : BoundedEntries 𝓡 fun x => liftToGenericFiber N (c x) :=
  fun i j => sub_mem (BoundedEntries.const ((N : ℂ) • (1 : SquareMatrix D.n ℂ)) i j) (h i j)
theorem vanishes (idealUnit : N.domainAutomorphismProperties) (z : y ∈ D.X) (u : isAutomorphismMatrix D (D.e2 ξ)) (t : movesTo D (D.e2 ξ) y y') (k : D.PreservesPeriodFlag c y') (N : ℕ) :
    hOrderAux y (liftToGenericFiber N c) ξ (D.e2 ξ *ᵥ permutationTags y) = 0 := by
  have hYRelation := (negStep.eigen_zero_self y).pm (by ring)
  have hMulVecEq := congrArg (· *ᵥ permutationTags y) ((((((idealUnit D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, hYRelation, sub_zero, zero_mulVec, inv_eq_right_inv (mul_adjoint_eq_one u)] at hMulVecEq
  rw [hOrderAux, liftToGenericFiber, sub_mulVec, mulVec_sub, mulVec_sub, hMulVecEq, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (permutationTags _),
    mul_eq_one_comm.1 (mul_adjoint_eq_one u), one_mulVec, mulVec_smul, hYRelation, smul_zero]
theorem mulVec_eq_zero (z : y ∈ D.X) (h1 : c * D.complexAdjoint y = D.complexAdjoint y * c) (h2 : c *ᵥ permutationTags y = 0)
    (e : ∀ i, deriv (fun e : ℂ => hOrderAux y c (e • ξ) (D.e2 (e • ξ) *ᵥ permutationTags y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : Vec2 D.n ℂ, HasPolynomialCoordinates (analyticAtSubalgebra (0 : ℂ)) fun e => a + e • b := fun a b => vector_mem_analyticAt_iff.2 (by fun_prop)
  have hAnalytic2 := placeCoeff_twisted (y := y) (BoundedEntries.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ permutationTags y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ permutationTags y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ permutationTags y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (hAnalytic2 i)).hasDerivAt).deriv
    simp only [hOrderAux, zero_smul, NilpotentOrbitSlice.e2_zero2, HolomorphicSliceChart.killingAdjoint_one, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [hOrderAux, negStep.exp_mulVec_expand, negStep.ad_smul, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [negStep.ad_mulVec_antisymm2, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← Datum2.complexAdjoint,
    (negStep.adjoint_mul_projections z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : MixedDatum g}
abbrev TangentSpace (B : MixedDatum g) (r : ℕ) := MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ
def firstComponent : TangentSpace B r →ₗ[ℂ] CoordinateFamily (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def secondComponent : TangentSpace B r →ₗ[ℂ] Vec2 B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def combinedMap (n : CoordinateFamily g →ₗ[ℂ] Vec2 B.IsDirectSumDecomposition.n ℂ) : TangentSpace B r →ₗ[ℂ] Vec2 B.E.n ℂ := concatLinear ℂ B.e ∘ₗ (n ∘ₗ truncationLinear ∘ₗ firstComponent).prod secondComponent
def PrimeFieldClosure2 (B : MixedDatum g) (r : ℕ) : Set (LayeredIndex B r ⊕ (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.PreservesPeriodFlag (lowerBlock d) (B.flipFirstBlock x) ∧ u = Sum.elim d (lexKey x)}
def tangentSubmodule (n : CoordinateFamily g →ₗ[ℂ] Vec2 B.IsDirectSumDecomposition.n ℂ) (c : SquareMatrix B.E.n ℂ) (p : B.P r) : Submodule ℂ (TangentSpace B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ firstComponent) firstComponent ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ secondComponent) secondComponent ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.flipFirstBlock p)).mulVecLin ∘ₗ combinedMap n)
theorem mem_compatLocus_iff {n : CoordinateFamily g →ₗ[ℂ] Vec2 B.IsDirectSumDecomposition.n ℂ} {c : SquareMatrix B.E.n ℂ} {p : B.P r} (Δ : TangentSpace B r) : Δ ∈ tangentSubmodule n c p ↔ (firstComponent Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ secondComponent Δ = secondComponent Δ ∧ c *ᵥ (B.E.pm (B.flipFirstBlock p) *ᵥ combinedMap n Δ) = 0 := and_assoc
variable (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) {n : CoordinateFamily g →ₗ[ℂ] Vec2 B.IsDirectSumDecomposition.n ℂ} (ν : hDivMul2 B.IsDirectSumDecomposition B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : TangentSpace B r}
include b hp
section
include ν
theorem change_support_weight_bound (hx : x ∈ B.X r) :
    isAutomorphismMatrix B.E (B.E.e2 (combinedMap n (lexKey x - lexKey p))) ∧ movesTo B.E (B.E.e2 (combinedMap n (lexKey x - lexKey p))) (B.flipFirstBlock p) (B.flipFirstBlock x) := by
  obtain ⟨k1_2, k2, hLower8⟩ := negStep.chart2 b.ch b.aut hyPos hp.2
  obtain ⟨l1, -, hLinearCond⟩ := negStep.chart2 b.ch b.aut hyPos hx.2
  have w : negStep.LaurentPoly B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [negStep.LaurentPoly, mulVec_sub, k1_2, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (negStep.degree_blockSum_ge hyPos w w w))
  rw [show combinedMap n (lexKey x - lexKey p) = hJT B.e (n (MixedShimura2.tau2 x.1 - MixedShimura2.tau2 p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, e2_concat B.levelPowerOperator_prod]
  refine ⟨blockProduct_isAutomorphism B.levelPowerOperator_prod ((b.aut _).1 _ (ν.nil _)) u, blockProduct_movesTo B.levelPowerOperator_prod (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ hyPos).2.2.2 _ _ k2 hLower8).2.1 _ _ u).2 ?_)⟩
  rwa [← negStep.exp_add_of_eigen hyPos w k1_2, sub_add_cancel]

theorem tangent_mem_compatLocus {N : ℕ} {d : LayeredIndex B r → ℂ} (h1 : liftToGenericFiber N (lowerBlock d) * B.E.complexAdjoint (B.flipFirstBlock p) = B.E.complexAdjoint (B.flipFirstBlock p) * liftToGenericFiber N (lowerBlock d))
    (h2 : liftToGenericFiber N (lowerBlock d) *ᵥ permutationTags (B.flipFirstBlock p) = 0) (h : IsTangent (PrimeFieldClosure2 B r) d (lexKey p) Δ) : Δ ∈ tangentSubmodule n (liftToGenericFiber N (lowerBlock d)) p := by
  have e1 := linear_vanish_on_tangent h (entryLinear ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ firstComponent - firstComponent)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := linear_vanish_on_tangent h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ secondComponent - secondComponent) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ hyPos).2 _ hx.2).1)
  refine (mem_compatLocus_iff _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, mulVec_eq_zero (paired_point_mem_domain hp) h1 h2 fun i => ?_⟩
  have q : HasPolynomialCoordinates (polynomialFunctions2 (LayeredIndex B r ⊕ (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n))) fun u => combinedMap n ((fun j => u (.inr j)) - lexKey p) :=
    linearMap_comp_mem (placeCoeff_sub_const coords_placeCoefficient (lexKey p)) (combinedMap n)
  have q' : BoundedEntries (polynomialFunctions2 (LayeredIndex B r ⊕ (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n))) fun u => liftToGenericFiber N (lowerBlock fun e => u (.inl e)) :=
    productCorr_lift (fun i j => coord_mem_polynomialFunctions (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (placeCoeff_twisted (y := B.flipFirstBlock p) q' q (q.e2.modularAction (HasPolynomialCoordinates.const (permutationTags (B.flipFirstBlock p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, vanishes b.aut (paired_point_mem_domain hp) (change_support_weight_bound b ν hp hx).1 (change_support_weight_bound b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem tangent_mem_slice_tangent (routing_lower_bound : SpecialLocalParametrization) {U : RationalSubspace B.E.n} {N : ℕ} {v : LayeredIndex B r → ℤ} (pj : B.E.IsCellProjection U N (lowerBlock v)) (hU : B.E.IsAdmissibleExtension U (B.flipFirstBlock p))
    {𝔭 : Siegel2.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ MixedShimura2.IsParabolicInfinitesimal A) (h2 : MixedShimura2.TorsionMatrixCompatibility 𝔭 p.1) (h3 : MixedShimura2.lieLocus 𝔭 p.1 = MixedShimura2.siegelBlockMatrices g r)
    (h : IsTangent (PrimeFieldClosure2 B r) (fun e => v e) (lexKey p) Δ) : B.D.pm B.D.y₀ *ᵥ secondComponent Δ = secondComponent Δ ∧ Δ ∈ MixedDatum.tangent4 (pairedLocus (𝔭, U) p) p := by
  have hUCond := negStep.torsionCompat_of_admissible hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.overflow_le_bucket_capacity _ U _ hUCond
  have t := fun Δ => tangent_mem_compatLocus b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (negStep.lift_commutes_adjoint b.aut hU.1 ((s2 N _ pj _ hU.1).2 hUCond))
    (negStep.lift_mulVec_tags_eq_zero pj hUCond hU.2.2)
  refine ⟨((mem_compatLocus_iff Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (tangent_of_hasDerivAt u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.levelPowerOperator_prod.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.energyBounds _ U _ hUCond).1 _ m.2).1, rfl⟩))
  refine (finrank_le_add ((B.E.pm (B.flipFirstBlock p)).mulVecLin ∘ₗ combinedMap n) (A := B.E.slice U (B.flipFirstBlock p)) (B := MixedDatum.tangent4 (pairedLocus (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨negStep.mem_degreeBlock_of_kernel pj ((mem_compatLocus_iff Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (hJT B.e _ _) *ᵥ hJT B.e (n (MixedShimura2.tau2 (firstComponent Δ))) (secondComponent Δ) = 0 at e
    rw [pm_concat B.levelPowerOperator_prod, block_diag_mulVec_concat, ← concat_zero (e := B.e), concat_inj_iff] at e
    obtain ⟨hDeltaMatrix, hDeltaAux, -⟩ := (mem_compatLocus_iff Δ).1 m
    have e1 : truncationLinear (firstComponent Δ) = 0 := ν.inj _ hp.1.2 _ (hDeltaMatrix.submatrix _) e.1
    have e2 : secondComponent Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ hyPos).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, hDeltaAux, e.2,
        sub_self, mulVec_zero, add_zero])
    have hConstantAlongDelta : ∀ s : ℂ, MixedShimura2.tau2 (p.1 + s • firstComponent Δ) = MixedShimura2.tau2 p.1 := fun s => show truncationLinear _ = truncationLinear _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • firstComponent Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (hDeltaMatrix.smul s), (hConstantAlongDelta s).symm.subst (motive := (· ∈ Siegel2.siegelProof g)) hp.1.2⟩, ?_⟩,
      (joinedRays (lexKey p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [flipFirstBlock, hConstantAlongDelta]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change lexKey p (.inr i) = lexKey p (.inr i) + s * secondComponent Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (routing_lower_bound g r B (𝔭, U) p ⟨h2, hUCond⟩).2.1.symm
    rw [(routing_lower_bound g r B (𝔭, ⊥) p ⟨h2, PrimeFiltrationFamily.bot_compatible hU.1⟩).2.1, s1, hFinMod, hFinMod, bot_inf_eq, (inf_eq_left (a := U)).2, Datum2.hFinMod.eq_1 B.E ⊥,
      show project2 (⊥ : RationalSubspace B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨MixedShimura2.toSubmodule2 0 _ 0 0, (h1 _).2 ((((a.l.hML2 g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.sum_single_mul_eq.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.hML2 g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem mem_slice_tangent_of_lie {𝔩 : Siegel2.Lie (g + r)} (h1 : MixedShimura2.TorsionMatrixCompatibility 𝔩 p.1) (h2 : firstComponent Δ ∈ MixedShimura2.lieTangentSubspace 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ secondComponent Δ = secondComponent Δ) :
    Δ ∈ MixedDatum.tangent4 (pairedLocus (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨hOneLeIOne, -, hThreeLeTwoPowIOne, hOneLeCo, hKMulCoBound⟩, hAnalytic2, -, -, ta, -⟩ := a.l.dataExists g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 hThreeLeTwoPowIOne).2 _).1 (hOneLeCo.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ hyPos).2 _ hp.2
  have hRecoverY : ∀ y ∈ B.D.X, point2 (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    HeightCounting.pointMap_eq b.aut hyPos (negStep.chart2 b.ch b.aut hyPos m).2.1 (negStep.chart2 b.ch b.aut hyPos m).2.2
  have l1 := joinedRays (B.D.co B.D.y₀ p.2) (secondComponent Δ)
  have routing_lower_bound := joinedRays 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • secondComponent Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := routing_lower_bound.continuousAt.eventually_mem (hOneLeIOne.mem_nhds (by simpa using hThreeLeTwoPowIOne))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (BoundedEntries.hAnalytic2 (x := 0) (A := Φ) fun i j => hAnalytic2 i j 0 hThreeLeTwoPowIOne).differentiableAt.hasFDerivAt
    routing_lower_bound (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), point2 (B.D.e2 (B.D.co B.D.y₀ p.2 + s • secondComponent Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, hOneLeCo, hRecoverY _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (point2 _ _) = _ by simp only [← e, hRecoverY y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := hKMulCoBound.le ⟨_, u, rfl⟩
    exact ⟨this, paired_point_mem_domain ⟨this.1, by rwa [← e, hRecoverY y m]⟩, L.mem_realSpan_top⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem slice_and_transcendence_of_curve (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) {l : B.L r} {Y v} (h : GaussianFiltrationData l Y v) (hp : IsAdmissibleExtension l p) {x : ℂ → B.P r} {d : ℂ → LayeredIndex B r → ℂ}
    (h1 : LocalModelGrowth x) (h2 : IsHolomorphicAtIdentity d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : HasTranscendenceDegreeAtMost 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, UniformPowerComparison (degreePair l p) (d t) (x t)) :
    x 0 ∈ pairedLocus l p ∧ ∀ k, TorsionMatrixCompatibility k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus k (x 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (k ⊓ l) (x 0)) fun t => lexKey (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (comparison_iff a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have hAdCond := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k k1_2 k2 => ?_⟩
  obtain ⟨-, -, hOneLeITwo, 𝒬, hFamilyCond, hFamilyAux⟩ := routing_lower_bound g r B k _ k1_2
  rw [← (routing_lower_bound g r B _ _ ((((l1 g r B).2 k _).2 k1_2).2.2.2 l hAdCond).1).2.1, hOneLeITwo l hAdCond]
  refine transcendence_add_tangent_rank a.G.f.hVanishingRank h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (lexKey (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨hFamilyAux Δ fun P m => u _ (polynomial_comp_mem coords_placeCoefficient P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hFamilyCond P m _ (k2 t ht)
  obtain ⟨n, ν⟩ := nu2 B.sum_single_mul_eq
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
  have hPointCond := (((a.l.hMatrixInput g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := tangent_mem_slice_tangent a b ν (hx 0 z0) routing_lower_bound pj ad.2 p1 hPointCond (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (routing_lower_bound g r B (l.1, ⊤) _ ⟨hAdCond.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.1 (𝔭, l.2) ⟨hPointCond, hAdCond.2⟩]
  refine ⟨mem_slice_tangent_of_lie a b (hx 0 z0) hAdCond.1 (MixedShimura2.N.span_conj_le_tangentImage _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := MixedShimura2.N.exists_rank_and_tangent_equations a.k (g + r) (degreePair l p).1 (degreePair l p).2 (Siegel2.SymplecticIndex (g + r) × Siegel2.SymplecticIndex (g + r))
  obtain ⟨k1_2, -, k2, hLower8⟩ := (a.l.rankBound g r).1 _ _ ad.1
  have q : HasPolynomialCoordinates (polynomialFunctions2 (LayeredIndex B r ⊕ (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [coord_mem_polynomialFunctions (Sum.inl (Sum.inl e)), coord_mem_polynomialFunctions (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.rankBound g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((k1_2 _ hp.1.1).1 hp.1).1) (firstComponent Δ)
    (fun i => u _ (polynomial_comp_mem q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 k2
  rwa [hLower8, Submodule.smul_mem_iff _ (by simp)] at this
end MixedShimura3.N
