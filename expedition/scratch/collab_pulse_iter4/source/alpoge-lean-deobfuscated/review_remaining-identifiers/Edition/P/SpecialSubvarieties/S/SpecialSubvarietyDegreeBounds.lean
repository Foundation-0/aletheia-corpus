/- Reading edition
Gives criteria for sets cut out by bounded-degree equations, bounds the defining degree of
orbit-related sub-fibres, expresses rational linear maps in coordinates and bounds Lie
algebra generators.
-/

import P.SpecialSubvarieties.H.HermitianDomainOrbitClosedness
import P.SpecialSubvarieties.J.JointHermitianProductEmbedding
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.SpecialSubvarietyBounds
open Matrix PureShimura2 MixedShimura3 Set MvPolynomial
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient mem_closed_of_proportional proportional_refl inter_linear_conditions)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual Le le_E_one_of_Le E)
open ZilberPink3.A (defined_by_inter maximal_components_count_le effective_bound_of_degree levelStepCount tailComplementSum)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
open FinitenessStatement (closed_of_cutOut)
open PureShimuraBounds2.B (heightAtMost_mono heightAtMost_mul heightAtMost_sum)
open IsProductDecomp.poly7 (exists_int_factorial_mul heightAtMost_of_flagWeights)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem cutOut_of_separating2 (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, CoordDual univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    IsCutOutByHomogeneousEquations X θ univ δ W := ⟨{Q | CoordDual univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem eval2 [Fintype κ] (fx : GrowthBounds.IsTrivialOn) {𝒯} (hFinMod : Siegel2.F.ImportedModel X θ 𝒯) (hX : Siegel2.F.Subvariety2 X (coordForm θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : ZilberPink3.CoordinateRelationDegreeBound θ (Siegel2.F.dim X (coordForm θ) X) ω X) (c : IsCutOutByHomogeneousEquations X θ univ δ W) (l1 : ω ^ levelStepCount (Fintype.card κ) + 1 ≤ δ)
    (routing_lower_bound : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, NonzeroScalarProportional (θ y) (θ z)) :
    PureShimuraBounds2.B.StepFiber Y θ (δ ^ levelStepCount (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, hSecondConsequence, hThirdConsequence, -⟩ := fx.hNSucc _ _ _ (fx.hFieldInput _ _ _ _ _ hFinMod).1
  have hPreimageProperty : IsCutOutByHomogeneousEquations X θ univ δ {z ∈ X | θ z ∈ U} := cutOut_of_separating2 (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have hCConsequence := defined_by_inter c hPreimageProperty
  have hYSubsetX : Y ⊆ X := s.trans (closed_subset_ambient (closed_of_cutOut c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | NonzeroScalarProportional (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨hYSubsetX (q x' m').1, proportional_refl _⟩).2) (hSecondConsequence _ (closed_of_cutOut hCConsequence)).1)).trans
    (maximal_components_count_le fx hFinMod (effective_bound_of_degree fx hFinMod hX l dX) l1 routing_lower_bound hCConsequence).1
  have u := hYSubsetX (q x m).1
  have o : x ∈ {z ∈ X | NonzeroScalarProportional (θ x) (θ z)} := ⟨u, proportional_refl _⟩
  have k : ∀ {Z}, Siegel2.F.Closed2 X (coordForm θ) Z → x ∈ Z → {z ∈ X | NonzeroScalarProportional (θ x) (θ z)} ⊆ Z := fun z v w i => (mem_closed_of_proportional z u i.1 i.2).2 v
  refine ⟨⟨⟨inter_linear_conditions hFinMod.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (closed_of_cutOut hCConsequence) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, theta_mem_projective_cone, rfl⟩, y2⟩ := (hThirdConsequence ((fun y => {z ∈ X | NonzeroScalarProportional (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => inter_linear_conditions hFinMod.ne (hYSubsetX i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, theta_mem_projective_cone, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y theta_mem_projective_cone ((mem_closed_of_proportional (closed_of_cutOut hPreimageProperty) (hYSubsetX theta_mem_projective_cone) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (mem_closed_of_proportional (inter_linear_conditions hFinMod.ne (hYSubsetX b)) (hYSubsetX theta_mem_projective_cone) (z.2 i).2.1 y2).2 ⟨hYSubsetX theta_mem_projective_cone, d⟩⟩
  exact fun w i => (mem_closed_of_proportional (inter_linear_conditions hFinMod.ne u) (hYSubsetX theta_mem_projective_cone.2) (y2 i).1 (y2 i).2).2 ((mem_closed_of_proportional (inter_linear_conditions hFinMod.ne u) (hYSubsetX theta_mem_projective_cone.2) u (y2 (v o)).2).1 o)
end

theorem height_bound_of_growth_and_placement {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem exists_scaled_trace_projection {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : Vec2 n ℚ →ₗ[ℚ] V) (x : Vec2 n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {e : CoordinateRankEmbedding D μ₀ r B 𝔲}
theorem induced_lie_size_le (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (s : separatedImageBound e R) (l : R.factorial * R ≤ N) : MixedShimura2.SizeAtMost2 (e.hLabelCoord ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.monoElt x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [exists_scaled_trace_projection]
  refine height_bound_of_growth_and_placement (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := exists_int_factorial_mul fun u : _ × _ => heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.hLabelCoord ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : Siegel2.intToRat (1 : Siegel2.SubFamily (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem bounded_span_induced (a : OptimalSubvarietyInputs) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (li : PureShimuraBounds2.B.BoundedGeneralizedInverse) (s : separatedImageBound e R) : LinearGroup.SpannedByBounded (e.hLabelCoord ⊤).2 (E 4 R) := by
  have hContainsSpecialLinear : GrowthBounds.ScaleAtLeast65536 R := s.2.2.1.1.1
  have hGLeR : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_E_one_of_Le hContainsSpecialLinear (.mul (.add (.pairSub hGLeR) (.pairSub hGLeR)) (.add (.pairSub hGLeR) (.pairSub hGLeR)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (hContainsSpecialLinear.E 1) cd
    ((Fintype.card_fin _).trans_le (GrowthBounds.le_E_of_le 1 s.2.2.1.2.1.2.1.1)) fun p j => heightAtMost_mono (heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.1.2.2.2 j p.1 p.2)) (GrowthBounds.le_E 1 R)
  generalize hP : (of fun (p : Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [exists_scaled_trace_projection, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.sum_single_mul_eq.2.1 _).1 (MixedShimura3.L.projected_block_condition a (e.monoElt (Pi.single i 1)).1)
  have h : ∀ i j, PureShimuraBounds2.HeightAtMost2 (E 3 R) (LinearGroup.prob B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [LinearGroup.prob, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.sum_single_mul_eq.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine heightAtMost_mono (heightAtMost_sum (B := E 2 R * R) _ fun p => heightAtMost_mul (GrowthBounds.E_comp 1 1 R ▸ ht j p) ?_) (GrowthBounds.le_E_succ_of_Le (k := 2) hContainsSpecialLinear (.pow (.add
        (.mul (.pairSub le_rfl) (.pairSub (GrowthBounds.le_E 2 R))) (.mul (.pairSub le_rfl) (.pairSub (GrowthBounds.le_E 2 R)))) (.pairSub (GrowthBounds.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.2.1 i _ _)
    · simpa using heightAtMost_mono (heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.1 j i)) (GrowthBounds.le_E 3 R)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.sum_single_mul_eq.1 (by
    rw [u, map_sum, exists_scaled_trace_projection e.ρ x]
    ext p q; simp [hc, MixedShimura2.castBlock, Matrix.sum_apply])
  rw [show LinearGroup.prob B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • LinearGroup.prob B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [LinearGroup.prob, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine height_bound_of_growth_and_placement (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := exists_int_factorial_mul (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (GrowthBounds.le_E_succ_of_Le (k := 3) hContainsSpecialLinear (.mul (.factorial3 (.pairSub le_rfl)) (.pairSub le_rfl))))⟩
end ShimuraComponentBounds.SpecialSubvarietyBounds
