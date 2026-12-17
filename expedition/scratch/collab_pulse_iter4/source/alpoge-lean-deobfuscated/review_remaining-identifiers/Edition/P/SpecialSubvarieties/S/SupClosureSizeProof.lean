/- Reading edition
Bounds the size and integral spanning height of Lie pairs induced from bounded subspaces
closed under the bracket, using factorial denominators and height estimates for sums of
products.
-/

import P.SpecialSubvarieties.F.FinitenessStatementInterfaces
import P.SpecialSubvarieties.S.SpecialSubvarietyDegreeBounds
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q.SupClosureSizeProof
open Matrix PureShimura2 MixedShimura3
open GrowthBounds (le_E_one_of_Le E)
open PureShimuraBounds2.B (heightAtMost_mono heightAtMost_mul heightAtMost_sum)
open IsProductDecomp.poly7 (exists_int_factorial_mul heightAtMost_of_flagWeights)
open SpecialSubvarietyBounds (exists_scaled_trace_projection)
open PureShimuraBounds2.K (scaleOfGrowthBound le_affineLineGrading_of_le levelPowerOperator)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem height_bound_of_growth_and_placement {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (Vec2 n ℚ)} (φ : Vec2 n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : Vec2 n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem heightAtMost_sum_mul {k : ℕ} {y z : Vec2 n ℚ} (hGrowthScale : GrowthBounds.ScaleAtLeast65536 R) (l : n ≤ R) (h : HeightAtMost2 R y) (h' : ∀ i, PureShimuraBounds2.HeightAtMost2 (E k R) (z i)) :
    PureShimuraBounds2.HeightAtMost2 (E (k + 1) R) (∑ i, y i * z i) :=
  heightAtMost_mono (heightAtMost_sum (B := R * E k R) _ fun i => heightAtMost_mul (h i) (h' i)) (GrowthBounds.le_E_succ_of_Le hGrowthScale (.pow (.add (.mul (.pairSub (GrowthBounds.le_E k R)) (.pairSub le_rfl))
    (.mul (.pairSub (GrowthBounds.le_E k R)) (.pairSub le_rfl))) (.pairSub ((Finset.card_fin n).trans_le (GrowthBounds.le_E_of_le k l)))))

variable {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {e : CoordinateRankEmbedding D μ₀ r B 𝔲} {U : RationalSubspace n}
theorem induced_lie_size_le (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (s : separatedImageBound e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost2 R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : MixedShimura2.SizeAtMost2 (e.hLabelCoord U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.monoElt x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine height_bound_of_growth_and_placement e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := exists_int_factorial_mul (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := heightAtMost_sum_mul (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.2.1 i u.1 u.2)
    rwa [exists_scaled_trace_projection e.ρ y, Matrix.sum_apply]
  refine ⟨(e.hLabelCoord U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : Siegel2.intToRat (1 : Siegel2.SubFamily (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem bounded_span_induced (a : OptimalSubvarietyInputs) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (li : PureShimuraBounds2.B.BoundedGeneralizedInverse) (s : separatedImageBound e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost2 R x}) :
    LinearGroup.SpannedByBounded (e.hLabelCoord U).2 (E 5 R) := by
  have hContainsSL3 : GrowthBounds.ScaleAtLeast65536 R := s.2.2.1.1.1
  have hGLeR : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_E_one_of_Le hContainsSL3 (.mul (.add (.pairSub hGLeR) (.pairSub hGLeR)) (.add (.pairSub hGLeR) (.pairSub hGLeR)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (hContainsSL3.E 1) cd
    ((Fintype.card_fin _).trans_le (GrowthBounds.le_E_of_le 1 s.2.2.1.2.1.2.1.1)) fun p j => heightAtMost_mono (heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.1.2.2.2 j p.1 p.2)) (GrowthBounds.le_E 1 R)
  generalize hP : (of fun (p : Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [exists_scaled_trace_projection, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.sum_single_mul_eq.2.1 _).1 (MixedShimura3.L.projected_block_condition a (e.monoElt (Pi.single i 1)).1)
  have h : ∀ i j, PureShimuraBounds2.HeightAtMost2 (E 3 R) (LinearGroup.prob B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [LinearGroup.prob, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.sum_single_mul_eq.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine heightAtMost_mono (heightAtMost_sum (B := E 2 R * R) _ fun p => heightAtMost_mul (GrowthBounds.E_comp 1 1 R ▸ ht j p) ?_) (GrowthBounds.le_E_succ_of_Le (k := 2) hContainsSL3 (.pow (.add
        (.mul (.pairSub le_rfl) (.pairSub (GrowthBounds.le_E 2 R))) (.mul (.pairSub le_rfl) (.pairSub (GrowthBounds.le_E 2 R)))) (.pairSub (GrowthBounds.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.2.1 i _ _)
    · simpa using heightAtMost_mono (heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.1 j i)) (GrowthBounds.le_E 3 R)
  have hRhoSum : ∀ x : Vec2 n ℚ, B.ρ (∑ i, x i • c i) = MixedShimura2.castBlock (e.ρ x) := fun x => by
    rw [map_sum, exists_scaled_trace_projection e.ρ x]
    ext p q; simp [hc, MixedShimura2.castBlock, Matrix.sum_apply]
  have hLinComb : ∀ x : Vec2 n ℚ, Fintype.linearCombination ℚ (fun i => LinearGroup.prob B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      LinearGroup.prob B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, LinearGroup.prob, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.sum_single_mul_eq.1 (u.trans (hRhoSum x).symm), ← hLinComb]
  refine height_bound_of_growth_and_placement _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := exists_int_factorial_mul fun j => heightAtMost_sum_mul hContainsSL3 s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, hRhoSum y, hLinComb y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (GrowthBounds.le_E_succ_of_Le (k := 4) hContainsSL3 (.mul (.factorial3 (.pairSub le_rfl)) (.pairSub le_rfl))))⟩

theorem size_bound_sup_closure_holds (a : OptimalSubvarietyInputs) (l1 : SpecialSubvarietyAxioms) (hLieInput2 : embeddingDomainCorrespondence) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (li : PureShimuraBounds2.B.BoundedGeneralizedInverse) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) {F : ℕ → ℕ} (G : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) :
    sizeBoundSupClosure (PureShimuraBounds2.hxPolar F) := by
  rintro n D μ₀ p g r B 𝔲 e R U hEmbBound lie sp ⟨μ, m⟩
  have hContainsSL3 : PureShimuraBounds2.ScaleAtLeast65536 R := hEmbBound.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((hLieInput2 n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have hFormulaPart := hEmbBound.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := scaleChain B.E R hContainsSL3 ⟨hFormulaPart.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hFormulaPart.2.1.2 i j k))⟩
  obtain ⟨N, hNLe, N2⟩ := (hc _ _ (bounded_span_induced a algebraic_height_properties li hEmbBound sp)).1 _ no.2
  have : levelPowerOperator (scaleOfGrowthBound G hContainsSL3) (E 1 R) 1 := ⟨iterate_bound_step G (m := 0) hContainsSL3 le_rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound G hContainsSL3) (E 5 R) 1 := ⟨iterate_bound_step G (m := 0) hContainsSL3 le_rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound G hContainsSL3) c 4 := ⟨cl.trans (PureShimuraBounds2.K.aLeM G (n := 4) (by norm_num) R)⟩
  exact ⟨induced_lie_size_le algebraic_height_properties hEmbBound lie sp (le_affineLineGrading_of_le (scaleOfGrowthBound G hContainsSL3) _ 99), N, hNLe.trans (le_affineLineGrading_of_le (scaleOfGrowthBound G hContainsSL3) _ 99), N2⟩
end ShimuraComponentBounds.Q.SupClosureSizeProof
