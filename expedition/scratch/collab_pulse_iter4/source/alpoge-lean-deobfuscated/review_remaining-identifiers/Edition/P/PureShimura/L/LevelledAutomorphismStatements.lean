/- Reading edition
Derives levelled large-prime statements from a levelled saturation hypothesis and an
automorphism decomposition, with a variant also using lower bound and regularity inputs.
-/

import P.PureShimura.T.TrivialTwistedTorsionFiberBasics
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.A.ArithmeticReductionStepStatements
import P.PureShimura.L.LevelTwoFactorialConstantAssembly
import P.PureShimura.E.EnvironmentLevelLiftingAndAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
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
theorem levelled_statement_of_saturation_aut (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) FactorialHypotheses := PureShimura2.LatticeModel.X.LevelledUniform.up ( (k.conj2 (lift_from_index_family (degreeBound24 := PureShimuraBounds2.Y.affineLineGrading 3) (kernelBounds := .top) (Q := fun H c _ => isDefinedAtLevel H c) fun _ _ _ σ =>
  (exists_level_two_constant aut σ).imp_of_const fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, factorial_isUnit_of_lt_prime fact_prime l (GaloisTorusUnits.base_scale_input κ.hasFrobenius), u⟩)
namespace FactorialHypotheses
variable (κ : FactorialHypotheses e)
include κ
end FactorialHypotheses
theorem levelled_statement_with_regularity (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) (lb : FiniteGrowthAlgebra.boundedDenominatorStatement) (reg : FiniteGrowthAlgebra.henselLiftingStatement) (normalizedDeviationSum : hasTranslationInvariantSize.etaleUnitMinorLifting) : FrameDiagonalizationData := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( ((levelled_statement_of_saturation_aut k aut).conj2 ((lift_from_index_family lb).conj2
    ((lift_from_index_family reg).conj2 normalizedDeviationSum))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, normalizedDeviationSum⟩ M hCoprime18 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, weight_one, pm⟩ => by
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
  rw [sub_dotProduct]; omega)
end PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
