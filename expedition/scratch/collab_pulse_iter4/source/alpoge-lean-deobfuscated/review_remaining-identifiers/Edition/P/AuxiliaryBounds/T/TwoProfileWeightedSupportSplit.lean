/- Reading edition
For a dense model over 𝔽_p with p ≥ 7, splits the weighted support at six sampled degrees
into two measurable profiles bounded by 3l, with an exact energy identity on [1, p).
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition
public import P.AuxiliaryBounds.Z.ZeroTwoThreeDensityEstimates
public import P.AuxiliaryBounds.P.ProjectiveShearCoordinateRealization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem fibre_interp_decomposition {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W) (hp : 7 ≤ p)
    {η l : ℝ} (hEtaPos9 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (hSubset36 : PrimeCoordinates.joinShiftedUnit η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : isAdmissibleWeight p U) (hUnitNondegenerate : ∀ μ, U μ ≤ 1) (hUOneOn : ∀ μ ∈ PrimeCoordinates.joinShiftedUnit η l, U μ = 1) :
    ∃ weight10 γ₂ : ℝ → ℝ≥0, Measurable weight10 ∧ Measurable γ₂ ∧ (∀ μ, (weight10 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), weight10 μ - PrimeCoordinates.doubleLowerThreshold η l = PrimeCoordinates.energy η l μ) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod p, Uniform2 (pair2 e₁ e₂) →
        hDataZ p (fun i => ((interpolationNodes i : ℕ) : ℤ)) (fun v => D.digitCone (l.toNNReal • U) fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.digitCone weight10 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.digitCone γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have hLoEq : PrimeCoordinates.lo η l = l * (1 - η / 4) := rfl
  have hHiEq : PrimeCoordinates.hi2 η l = l * (1 + η / 2) := rfl
  have hLoLtHi : PrimeCoordinates.lo η l < PrimeCoordinates.hi2 η l := by rw [hLoEq, hHiEq]; nlinarith
  have hOneLeLo : 1 ≤ PrimeCoordinates.lo η l := by
    by_contra h
    push_neg at h
    have hx : (PrimeCoordinates.lo η l + min 1 (PrimeCoordinates.hi2 η l)) / 2 ∈ PrimeCoordinates.joinShiftedUnit η l := by
      constructor
      · have := lt_min h hLoLtHi; linarith
      · have := min_le_right 1 (PrimeCoordinates.hi2 η l); have := lt_min h hLoLtHi; linarith
    have := (hSubset36 hx).1
    have := min_le_left 1 (PrimeCoordinates.hi2 η l)
    have := lt_min h hLoLtHi
    linarith
  have hHiLeP : PrimeCoordinates.hi2 η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (PrimeCoordinates.lo η l) + PrimeCoordinates.hi2 η l) / 2 ∈ PrimeCoordinates.joinShiftedUnit η l := by
      constructor
      · have := max_lt h hLoLtHi; have := le_max_right (p : ℝ) (PrimeCoordinates.lo η l); linarith
      · have := max_lt h hLoLtHi; linarith
    have := (hSubset36 hx).2
    have := le_max_left (p : ℝ) (PrimeCoordinates.lo η l)
    have := max_lt h hLoLtHi
    linarith
  set N : Finset (OnePoint (ZMod p)) := zeroTwoThreePoints p with hN
  set sixPt : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with hSPow6
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with hSq
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with hGammaDef2
  have hγ : isAdmissibleWeight p γ := hU.smul _
  have hcard : N.card = 3 := ImportedGap.card_zeroTwoThree hp
  set a : ℝ → ℝ≥0 := ImportedGap.hom (ImportedGap.base_proof N) γ with hAEq6
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => ImportedGap.hom (ImportedGap.fiberDensity N sixPt t) γ with hbDef2
  have ha : isAdmissibleWeight p a := (ImportedGap.zeroPreservingLipschitz_baseProof N).admissible_hom hγ
  have hb : ∀ t, isAdmissibleWeight p (b t) := fun t => (ImportedGap.zeroPreservingLipschitz_importedGapProof N sixPt t).admissible_hom hγ
  have hGammaLeL : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast hUnitNondegenerate μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [hGammaDef2, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - uniformLimitDensity N (γ μ / μ.toNNReal)) / 2) +
        μ * (ImportedGap.fiberDensity N sixPt t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, hAEq6, hbDef2, ImportedGap.coe_hom_of_nonneg hμ.le,
      ImportedGap.coe_baseCoeff, hcard]
    push_cast
    ring
  have hDensityLeLimit : ∀ t ω, (ImportedGap.fiberDensity N sixPt t ω : ℝ) ≤ uniformLimitDensity N ω := by
    intro t ω
    unfold ImportedGap.fiberDensity
    split_ifs <;> simp
  have hLimitLeThreeOmega : ∀ ω : ℝ≥0, (uniformLimitDensity N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := ImportedGap.uniformLimitDensity_le_card_mul N ω
    rw [hcard] at this
    exact_mod_cast this
  have hMulDivGammaEq : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [ImportedGap.coe_div_toNNReal hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [hAEq6, hbDef2, ImportedGap.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := hDensityLeLimit t (γ μ / μ.toNNReal)
      have h2 := hLimitLeThreeOmega (γ μ / μ.toNNReal)
      have h3 := hMulDivGammaEq μ hμ
      have h4 := hGammaLeL μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have hMuMulLe := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b sixPt, a + b t2, (ha.add (hb sixPt)).1, (ha.add (hb t2)).1, fun μ => hbound sixPt μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have hSumAtMu := hsum μ hμ0 sixPt
    have hMuMulOmegaEq := hMulDivGammaEq μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (PrimeCoordinates.doubleLowerThreshold η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ PrimeCoordinates.joinShiftedUnit η l
    · have hUAtMuEqOne : U μ = 1 := hUOneOn μ hw
      have hGammaEqL : (γ μ : ℝ) = l := by simp [hGammaDef2, hUAtMuEqOne, Real.coe_toNNReal _ hl.le]
      have hMuMulOmegaEqL : μ * (ω : ℝ) = l := by rw [hMuMulOmegaEq, hGammaEqL]
      obtain ⟨hW, hWProp⟩ := weighted_average_eq_on_join hp hEtaPos9 hη hl hw hMuMulOmegaEqL
      rw [← hN] at hW hWProp
      have hDensityEqLimit : (ImportedGap.fiberDensity N sixPt sixPt ω : ℝ) = uniformLimitDensity N ω := by
        unfold ImportedGap.fiberDensity; rw [if_pos (hWProp sixPt)]
      have hSumEqMin : ((a + b sixPt) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [hSumAtMu, hDensityEqLimit, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [hLoEq] at h1
      rw [hHiEq] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have hLowerLeSum : PrimeCoordinates.doubleLowerThreshold η l ≤ (a + b sixPt) μ := by
        rw [← NNReal.coe_le_coe, hθ, hSumEqMin]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub hLowerLeSum, hθ, hSumEqMin]
      unfold PrimeCoordinates.energy
      rw [Real.coe_toNNReal _ (by rw [hLoEq, hHiEq]; apply le_min <;> nlinarith), hLoEq, hHiEq,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : PrimeCoordinates.energy η l μ = 0 := by
        unfold PrimeCoordinates.energy
        apply Real.toNNReal_of_nonpos
        simp only [PrimeCoordinates.joinShiftedUnit, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, hSumAtMu]
      have hle := weighted_average_le_off_join hp hEtaPos9 hη hl hOneLeLo hHiLeP hμ1 hμp hw (ω := ω) (by rw [hMuMulOmegaEq]; exact hGammaLeL μ)
      rw [← hN] at hle
      have h1 := hDensityLeLimit sixPt ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have hEvalAtSampleEq : ∀ i, ImportedGap.ratio_scalar_descends (D.B (Function.Embedding.refl ℕ)) γ (WeightedStepFiberCompatibility.branchSpace p ((interpolationNodes i : ℕ) : ℤ)) =
        D.digitCone γ fun ω => coord2 p 0 ω + ((interpolationNodes i : ℕ) : ZMod p) * coord2 p 1 ω := by
      intro i
      have := projective_value_eq_shear_support D hγ ((interpolationNodes i : ℕ) : ZMod p)
      simp only [WeightedStepFiberCompatibility.branchSpace, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ sixPt → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [hbDef2, ImportedGap.hom]
      rw [(ImportedGap.triple_six_coeffs_supported_six_two hp _).2 u hu1 hu2, mul_zero]
    have hInterpSixEq : hDataZ p (fun i => ((interpolationNodes i : ℕ) : ℤ))
        (fun v => D.digitCone γ fun ω => coord2 p 0 ω + ((interpolationNodes v : ℕ) : ZMod p) * coord2 p 1 ω) 6 =
        D.digitCone (a + b sixPt) (fun ω => coord2 p 0 ω + 6 * coord2 p 1 ω) ⊞₂
          D.digitCone (a + b t2) (fun ω => coord2 p 0 ω + 2 * coord2 p 1 ω) := by
      calc _ = fibreInterp p (WeightedStepFiberCompatibility.threeBranchMatrices p fun i => ((interpolationNodes i : ℕ) : ℤ)) (ImportedGap.ratio_scalar_descends (D.B (Function.Embedding.refl ℕ)) γ)
              (WeightedStepFiberCompatibility.branchSpace p 6) := WeightedStepFiberCompatibility.fibre_interp_int_eq_fibre_interp hEvalAtSampleEq 6
        _ = fibreInterp p N (ImportedGap.ratio_scalar_descends (D.B (Function.Embedding.refl ℕ)) γ) sixPt := by
              rw [WeightedStepFiberCompatibility.sample_branches_eq_zero_two_three_points]; simp only [WeightedStepFiberCompatibility.branchSpace, Int.cast_ofNat]; rfl
        _ = ImportedGap.ratIndicator (D.B (Function.Embedding.refl ℕ)) N sixPt γ := ImportedGap.fibreInterp_eq_interpField _ N sixPt hγ
        _ = ImportedGap.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = ImportedGap.ratio_scalar_descends (D.B (Function.Embedding.refl ℕ)) (a + b sixPt) sixPt ⊞₂
              ImportedGap.ratio_scalar_descends (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (ImportedGap.admissibleScale_weightTarget N sixPt hγ).field_eq_of_two_point_support _ (ImportedGap.projective_six_ne_two hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (projective_value_eq_shear_support D (ha.add (hb sixPt)) 6) (projective_value_eq_shear_support D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := Uniform2.conj_pair nondegenerate_pair_first_two_coords he
    have h1 : ∀ ω, coord2 p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, coord2 p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have hForallGamma : ∀ {γ' : ℝ → ℝ≥0}, isAdmissibleWeight p γ' → ∀ c : ZMod p,
        g • D.digitCone γ' (fun ω => coord2 p 0 ω + c * coord2 p 1 ω) = D.digitCone γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (nondegenerate_shear c)]
      congr 1
      funext ω
      simp only [rename2, Function.comp_apply, h1, h2]
    have hSmulAdd : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.actOn_add g y z
    have key := congrArg (fun y => g • y) hInterpSixEq
    beta_reduce at key
    have e1 : (fun v => g • (D.digitCone γ fun ω => coord2 p 0 ω + ((interpolationNodes v : ℕ) : ZMod p) * coord2 p 1 ω)) =
        fun v => D.digitCone γ fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod p) * e₂ ω := funext fun v => hForallGamma hγ _
    rw [smul_fibre_interp_int (injective_cast_interpolation_nodes hp) g, e1, hSmulAdd, hForallGamma (ha.add (hb sixPt)), hForallGamma (ha.add (hb t2))] at key
    exact key

end ZeroEstimates
