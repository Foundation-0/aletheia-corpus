/- Reading edition
Introduces a structure requiring a factorial unit bound for group membership and proves
basic facts about complexifying matrices, injectivity of embeddings and residue field
maximality.
-/

import P.PureShimura.A.AutomorphismMatricesAndTorusConjugacy
import P.PureShimura.F.FrobeniusLiftingTransportFacts
import P.PureShimura.R.ReductionDataForFrobeniusAdmissibleGauges
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.F.FrobeniusTransportMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K LatticeModel.X GaloisTorusUnits IsLocalRing
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open FiniteGrowthAlgebra (G T)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : LevelStructure2 e L} {b : LevelStructure2 e L'}
  {c : LevelStructure2 e L''} {α β θ : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {E E' : EnvironmentMatrix e} {ξ : a.R →+* e.w.V}
variable (e) in
structure FactorialHypotheses : Prop extends KeyAssumptions e where
  selectByKeyOrder : ∃ c, IsUnit (c.factorial : e.W) ∧ isDefinedAtLevel e.H c
theorem consistent_extension (k : consistentBlockSum KeyAssumptions) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) : consistentBlockSum FactorialHypotheses := (k.conj2 (uniform_of_everyAtom (Q := fun H c _ => isDefinedAtLevel H c) fun _ _ _ σ =>
  (selectByKeyOrder aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, factorial_isUnit_of_lt_prime fact_prime l (GaloisTorusUnits.base_scale_input κ.hasFrobenius), u⟩
variable (e) in
abbrev complexEmbedding3 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem complexEmbedding_injective : Function.Injective (complexEmbedding3 e) := e.w.V.subtype_injective.comp (injective11 e.toLoc)
theorem complexify_mul2 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : netParams e (g * h) = netParams e g * netParams e h :=
  Matrix.map_mul (f := complexEmbedding3 e)
theorem complexify_one2 : netParams e (1 : MatrixGroup e) = 1 := map_one8 (complexEmbedding3 e)
theorem ring_hom_eq_of_embed_comp_eq {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => injective11 e.toLoc (DFunLike.congr_fun h r)
theorem three_dvd_three_mul : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace FactorialHypotheses
variable (κ : FactorialHypotheses e)
include κ
theorem exists_factorial_bound2 (j : e.W →+* A) : FiniteGrowthAlgebra.IsGoodRing e.H A ∧ FiniteGrowthAlgebra.SecondAuxIndex.AdmissibleRing e.H A := let ⟨_, u, k⟩ := κ.selectByKeyOrder; k.std_properties A (factorial_isUnit_map u j)
theorem levelProduct : FiniteGrowthAlgebra.TaggedIndex e.H e.W := (κ.exists_factorial_bound2 (.id _)).1.toTaggedIndex
theorem complex_good_structure : FiniteGrowthAlgebra.TaggedIndex e.H ℂ := (κ.exists_factorial_bound2 (complexEmbedding3 e)).1.toTaggedIndex
theorem linear_theta_coordinate_comparison {g : MatrixGroup e} (h : g ∈ G e.H ⊤ ⊤) : isFiberwiseGroupValued e.H g := ⟨κ.levelProduct.mem_lieAut_of_mem_G h, fun _ _ f => G_map f κ.levelProduct.two (fun _ _ => trivial) h⟩
theorem compare_of_coordinate_dependence {g : MatrixGroup e} (a : isAutomorphismMatrix e.H.L g) (h : netParams e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.selectByKeyOrder; k.loc _ u g a ℂ (complexEmbedding3 e) h
theorem hMax2 : (pIdeal p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.maximalIdeal_eq_span_p2 ▸ maximalIdeal.isMaximal e.W
theorem rho2 : ∃ ρ : e.w.V →+* e.W ⧸ pIdeal p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.composeLeft.ge) ⟨Ideal.quotientMap_injective' κ.composeLeft.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.output.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.hMax2 _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := Witness.exists_frobeniusLift e hb
  have := a.torsion_bound_of_projection_inputs
  refine ⟨fun i => ?_, (lowerTriangular_iff e.toTaggedSlotIndex).2 (isWeightTriangular_mul (isWeightTriangular_map (over_lowerTriangular o') η) (over_lowerTriangular o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (bounded_mul4 (map_ringHom2 (over_automorphism o') η) (over_automorphism o)).1.2 v), fun x y E h => ?_⟩
  · have h := PureShimura2.IsPrimrecBoundedIndex.connection_trans (over_derivation_compat o (.id _) φ i) ((PureShimura2.IsPrimrecBoundedIndex.withinBounds_zero (Witness.selectedChart_withinBounds e hb f)).map_derivation_compat (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (over_derivation_compat o' φ (.id _)) (a.d i))
    rw [isGaugeCompatible, e.hH.2.1] at h
    simp only [Environment.selectCoordinateBlock, RingHom.id_apply, sum_smul_eq] at h
    exact h
  obtain ⟨E₁, u, v⟩ := on_over_transport κ.monic_relation_bound l o h
  obtain ⟨E₂, u', v'⟩ := on_over_transport κ.monic_relation_bound l' o' u
  refine ⟨E, E₂, h, rational_action_mul β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem span_bounded_elements_eq_top {a : LevelStructure2 e (3 * M)} {ξ} (hCoprime18 : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.On2 ξ y E) (h : SubmoduleModel D p θ) (f : translateWitt θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.On2 ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := exists_lift_over ha (mul_assoc 3 M _).symm hCoprime18 cd (admissible_one2 h.1) (family_mem o) ((rational_action_one y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, hE2Spec, v₂, o₂⟩ := exists_lift_over ha (mul_assoc 3 M _).symm hCoprime18 cd h (family_mem o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.approxData.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ hE2Spec
  exact ⟨_, hCoprime18.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : SquareMatrix D.n ℚ) ▸ κ.comp three_dvd_three_mul three_dvd_three_mul m₁ w₁ o₁,
    mul_one θ ▸ κ.comp three_dvd_three_mul three_dvd_three_mul m₂ w₂ o₂, v₁, v₂, w⟩
theorem transport_twist_eq (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.On2 ξ y E) (f : translateWitt θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.On2 (ξ.comp η) y E') : E' * ratMatrixToComplex θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := on_over_transport κ.monic_relation_bound l o' u
  rw [f, h] at s
  rw [← frame_unique_of_three_dvd κ.monic_relation_bound l' v s, t, frame_unique_of_three_dvd κ.monic_relation_bound l' (on_over_trivial κ.monic_relation_bound l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem mem_range_low_iff (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem lowIndex_injective : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem hBlockEnd {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    hsCompat (κ.hRelation3 ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩) (over_derivation_compat o (.id _) (.id _) i) (over_automorphism o).1 (over_lowerTriangular o) ((mem_range_low_iff _).1 ⟨j, rfl⟩)
  rw [sum_smul_eq, Finset.sum_apply] at this
  exact this.trans ((sum_reindex lowIndex_injective (fun c => (abs_le.1 (abs_weight_dot_le_one e.toTaggedSlotIndex c)).1) mem_range_low_iff (over_lowerTriangular o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end FactorialHypotheses

theorem twisted_torsion_assembly (k : consistentBlockSum KeyAssumptions) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) (lb : FiniteGrowthAlgebra.TwistedCentralizerDenominatorBound) (reg : FiniteGrowthAlgebra.GramDeterminantAndGenerationBounds) (normalizedDeviationSum : hasTranslationInvariantSize.IntegralLiftsFromUnitDet) : DiagonalFrameGaugeLift := ((consistent_extension k aut).conj2 ((uniform_of_everyAtom lb).conj2
    ((uniform_of_everyAtom reg).conj2 normalizedDeviationSum))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, normalizedDeviationSum⟩ M hCoprime18 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, weight_one, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, hFinalRelation⟩ := κ.span_bounded_elements_eq_top hCoprime18 ha o pp fx
  obtain ⟨_, u₀, hUnitAux⟩ := κ.selectByKeyOrder
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := exists_zero_weight_of_nonzero e.hH.1 h; weight_one j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have hProductBounded := bounded_mul4 (over_automorphism o₂) (inv_eq_right_inv g₁.mul_inv ▸ nonsing_inv (over_automorphism o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := exists_integral_conjugate2 hUnitAux (factorial_isUnit_map u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (withinBounds_of_map κ.output l₁ (complexEmbedding3 e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (map_ringHom2 hProductBounded ζ).1 v2
    (mul_right_cancel3 o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.transport_twist_eq three_dvd_three_mul three_dvd_three_mul o₁ o₂ hFinalRelation fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), isWeightTriangular e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T h; isWeightTriangular_mul (z ▸ diagonal_isWeightLowerTriangular _) ((lowerTriangular_iff e.toTaggedSlotIndex).1
    (lowerTriangular_of_frame_relation e.toTaggedSlotIndex (a.fr _ _ _ o).2.1 ((rational_action_one y).symm ▸ fr) hom_one (c := 1) (by rw [one_smul, rat_cast_single_one, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := normalizedDeviationSum _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.hBlockEnd o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.hBlockEnd o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.hsCompat.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (isUnit_det_submatrix_sub FactorialHypotheses.lowIndex_injective (fun c => (abs_le.1 (abs_weight_dot_le_one e.toTaggedSlotIndex c)).1) FactorialHypotheses.mem_range_low_iff
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (isWeightTriangular_map (over_lowerTriangular o₁) ζ)
      (((κ.exists_factorial_bound2 e.ι).1.mem_lieAut_of_mem_G hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.rho2
  have := κ.hasFrobenius.2
  obtain ⟨auxElement, ε, hε, s, hs, e₅⟩ := diagonal_mem_torus_of_conj hUnitAux u₀ κ.hMax2 (injective11 e.toLoc) r (fun t h u => (reg _ _ (withinBounds_of_map κ.output l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (map_ringHom2 hProductBounded z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have hMappedMulMemT : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.exists_factorial_bound2 (complexEmbedding3 e)).2 (isAutomorphism_map ((κ.exists_factorial_bound2 e.ι).1.mem_lieAut_of_mem_G (Λ := ⊤) (FiniteGrowthAlgebra.T_le_G hs)) _) (by
    obtain ⟨_, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T hs
    rw [diagonal_map (map_zero _)]; exact theta_lift_bound_of_scaled_pairs)) ht
  have e₆ : netParams e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have hEpsilonCondition : isWeightTriangular e.H e.μ ε := fun i j h => complexEmbedding_injective (((congrFun₂ e₆ i j).trans (fg _ hMappedMulMemT i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, hMappedMulMemT, rfl, κ.linear_theta_coordinate_comparison hε, hEpsilonCondition, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.exists_lifted_frame hc κ.hasFrobenius κ.lift13 z
  have cm := trans9 (symm13 (map_mul_inv_eq_one2 z) (κ.lifted_frames_pullback_intertwined hc κ.hasFrobenius κ.lift13 ha cd (admissible_one2 hθ.1) o₁ hQ hP))
    (κ.lifted_frames_pullback_intertwined hc κ.hasFrobenius κ.lift13 ha cd hθ o₂ hQ ((ring_hom_eq_of_embed_comp_eq e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (injective11 e.toLoc) (by
    obtain ⟨_, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.lifted_frame_weight_condition ha κ.hasFrobenius κ.lift13 hP
  have hEpsilonAux := supported_of_mem_group κ.levelProduct hε
  have γ := κ.hRelation3 κ.hasFrobenius
  have sq := γ.mul_index_eq_index_mul_shift (p := p) (isWeightTriangular_map hEpsilonCondition e.frobeniusOnValuationRing)
  have c₁ : Intertwining2 e.frobeniusOnValuationRing (hCofWeight p e.H e.μ _ * g₀) (hCofWeight p e.H e.μ _ * (scaleByWeightDiffPower p e.H e.μ (ε.map e.frobeniusOnValuationRing) * g₀ * ε⁻¹)) ε := by
    rw [Intertwining2, mul_assoc, nonsing_inv_mul_cancel_right _ _ (bounded_det2 hEpsilonAux), ← mul_assoc, ← sq, mul_assoc]
  have hTripleProductBounded := bounded_mul4 (bounded_mul4 (γ.automorphism_of_shift_conj κ.hasFrobenius.1 (map_ringHom2 hEpsilonAux _) sq) a₀) (nonsing_inv hEpsilonAux)
  generalize scaleByWeightDiffPower p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ hTripleProductBounded
  have e₈ : diagonal (e.frobeniusOnValuationRing ∘ l) * u = u * diagonal l := pScaling_mul_left_cancel (H := e.H) (μ := e.μ) κ.hasFrobenius.1 (hEpsilonAux.1.1.mul_right_cancel (by
    have := trans9 cm c₁
    rw [e₇, Intertwining2, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, hCofWeight, commute_diagonal, ← hCofWeight, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨hTripleProductBounded.1, fun i j h => mem_kernel_lattice_iff.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega

end PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
