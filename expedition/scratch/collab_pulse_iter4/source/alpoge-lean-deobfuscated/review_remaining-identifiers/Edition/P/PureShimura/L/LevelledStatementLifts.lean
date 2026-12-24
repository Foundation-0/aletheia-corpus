/- Reading edition
Transfers uniform statements about weighted matrix data to levelled form, and derives a
further levelled statement using saturation, automorphism decomposition and definability
hypotheses.
-/

import P.PureShimura.B.BasepointChartAndTranslationFactors
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LevelledAutomorphismStatements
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
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime]
theorem levelled_statement_of_uniform {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q : ∀ {n l : ℕ}, Transfer4.WeightedLieData n l → ℕ → FiniteGrowthAlgebra.AuxVar2 l → Prop} (h : FiniteGrowthAlgebra.boundedConstantStatement (degree18 := degreeBound24) (Sₜ := kernelBounds) Q) : FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) degreeBound24))) (Sₜ := kernelBounds) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).imp_of_const fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem levelled_statement_with_definability (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) (lang : FiniteGrowthAlgebra.langLemmaStatement) (intervalProjection2 : EtaleFrameExists) (hInput58 : FrameStabilizerApproximation) (twisted_torsion_assembly : FrameDiagonalizationData) : BaseFrameExists := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( ((levelled_statement_of_saturation_aut k aut).conj2
    ((lift_from_index_family (levelled_statement_of_uniform lang)).conj2 (LevelledUniform.conj2 intervalProjection2 (LevelledUniform.conj2 hInput58 twisted_torsion_assembly)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, hInput58, twisted_torsion_assembly⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := hInput58 F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, pZero, E₀, pt0⟩ := e.approxData.cover 1 _ c1 (basepoint_in_local_chart e)
  obtain ⟨g, hg, e₀⟩ := f.inner_frame_apply_eq_matrix_sum _ a₀ m₀ _ _ _ pt0
  have e₁ : g⁻¹ * E₀ = netParams e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det2 (κ.complex_good_structure.mem_lieAut_of_mem_G hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, hXZero, hEps, e₂, hs⟩ := twisted_torsion_assembly 1 c1 a₀ m₀ θ _ E₀ l pZero _ (inv_mem7 κ.complex_good_structure hg) pt0 (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.exists_lifted_frame m₀ κ.hasFrobenius κ.lift13 x₀
  obtain ⟨u, huMem, huSpec, du⟩ := hs P₀ hP
  have δ := (κ.exists_factorial_bound2 (.id _)).2
  have huTor : u ∈ T e.H ⊤ := tor δ huMem.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.output.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.maximalIdeal_eq_span_p2 ▸ κ.hasFrobenius.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.frobeniusOnValuationRing p 1 (fact_prime (p := p)).two_le (withinBounds_of_map κ.output l₁ (.id _) fun _ => trivial) (κ.maximalIdeal_eq_span_p2 ▸ κ.lift13) (isLatticeAutomorphism_one (Λ := ⊤)).1
    (fun i j z => by rw [theta_lift_bound_of_scaled_pairs (H := e.H) i j z]) _ (inv_mem7 κ.levelProduct (FiniteGrowthAlgebra.T_le_G huTor))
  have hLevel := supported_of_mem_group κ.levelProduct hh
  obtain ⟨h, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T (tor δ hLevel.1 fun i j z => sub_eq_zero.1 (hLevel.2 i j z))
  have c₀ : Intertwining2 e.frobeniusOnValuationRing P₀ (hCofWeight p e.H e.μ _) (diagonal h * ε) := trans9 huSpec (by
    obtain ⟨u, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T huTor
    rw [Intertwining2, ← one_mul (Matrix.map _ _), ← e₃, mul_one, hCofWeight, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (bounded_det2 huMem),
      commute_diagonal])
  have hCombined := isAutomorphism_mul hLevel.1 hXZero.1
  have f₀ := isWeightTriangular_mul (diagonal_isWeightLowerTriangular h) hEps
  refine ⟨netParams e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.exists_factorial_bound2 (complexEmbedding3 e)).2 (isAutomorphism_map hLevel.1 (complexEmbedding3 e)) (by
    rw [diagonal_map (map_zero _)]; exact theta_lift_bound_of_scaled_pairs)) ht, f, by rw [complexify_mul2, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M hM a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, hE2, rfl, o₂⟩ := exists_lift_over ha (mul_assoc 3 M _).symm hM cd hβ (family_mem pt0) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.approxData.up _ _ three_dvd_three_mul (hM.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ pt0
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.approxData.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ hE2
  have r₁ := mul_one (1 : SquareMatrix D.n ℚ) ▸ κ.comp three_dvd_three_mul three_dvd_three_mul m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp three_dvd_three_mul three_dvd_three_mul m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.exists_factor_of_comp m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := ring_hom_eq_of_embed_comp_eq v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ hCombined f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, isAutomorphism_mul (isAutomorphism_mul hCombined (map_ringHom2 (over_automorphism r₁) z).1)
    (map_ringHom2 (i ▸ nonsing_inv (over_automorphism r₂)) z).1, isWeightTriangular_mul (isWeightTriangular_mul f₀ (isWeightTriangular_map (over_lowerTriangular r₁) z))
    (isWeightTriangular_map (i ▸ inv10 (over_lowerTriangular r₂) (isUnit_det2 g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := on_over_transport κ.monic_relation_bound three_dvd_three_mul r₂ w
    rw [frame_unique_of_three_dvd κ.monic_relation_bound three_dvd_three_mul s o, Matrix.mul_assoc, t, frame_unique_of_three_dvd κ.monic_relation_bound three_dvd_three_mul (on_over_trivial κ.monic_relation_bound three_dvd_three_mul r₁ w) pt0]
    change _ * (netParams e (g₂.1.map z) * _) = _ * (netParams e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← complexify_mul2, ← complexify_mul2, mul_assoc, map_inv_mul_eq_one, mul_one]
  obtain ⟨Q, hQ⟩ := κ.exists_lifted_frame m κ.hasFrobenius κ.lift13 z
  exact trans9 (symm13 (map_mul_inv_eq_one2 z) (κ.lifted_frames_pullback_intertwined m κ.hasFrobenius κ.lift13 ha cd hβ r₂ hQ hP')) (trans9 (κ.lifted_frames_pullback_intertwined m κ.hasFrobenius κ.lift13 m₀ c1 absoluteHeight_self r₁ hQ hP) c₀))
end PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
