import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Main
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Main
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfCyclicSubgroup
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.HeightUnderFieldMap
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.RootHeights
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LegendreParameterHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.LegendreParameterAndFactorials

open IsogenyEstimate IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.IsogenyAssembly

noncomputable section

theorem isogenyEstimateNoCMLattice_aux : ZilberPinkModularCurves.G.IsogenyEstimateNoCMLattice := by
  intro K _ _ W _ N l hleg hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, hΛN, K1, _, _, ι1, l1, r, hl1, hg, hd1⟩ := existsLatticeOfCyclicSubgroup_holds K W N l hleg hst hN
  have hhl : hgt l1 = hgt l := by
    rw [← heightMapInvariant_holds K1 ℂ ι1 l1, hl1, heightMapInvariant_holds _ ℂ ι l]
  have hnn : 0 ≤ hgt l := absolute_height_nonneg l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hd1R : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd1
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
  have hlog6N : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h6 := one_lt_log_six
  have hH : 26 ≤ 3 * hgt l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [hlog6N]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * hgt l + 26 * Real.log (6 * (N : ℝ))) ≤
      (isogenyEstimateParam (Module.finrank ℚ K) (hgt l) N : ℝ) := Nat.le_ceil _
  have hh0 : h0 l1 Λ.N = 3 * hgt l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h0, hhl, hΛN]
  generalize hℓ : isogenyEstimateParam (Module.finrank ℚ K) (hgt l) N = ℓ at hceil ⊢
  have h46R : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have h46 : 46000 ≤ ℓ := by exact_mod_cast h46R
  have h1000 : 1000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ ℓ := by
    rw [hh0]; nlinarith
  have hht : Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N := by
    have := htRoots_holds (ι l) Λ K1 ι1 l1 r hl1 hg
    rw [hh0]; rw [hΛN, hhl] at this
    rw [hlog6N]; linarith
  obtain ⟨F, hF0, hTwoTorsionFieldDegreeLe, hFk⟩ := auxiliaryFunction_holds (ι l) Λ ℓ K1 ι1 l1 r hl1 hg hht h1000 h46
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have hF'0 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have hF'deg : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < DegreeParameter ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (hTwoTorsionFieldDegreeLe i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have hline : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l hleg ι Λ.L1 Λ.legendre
  have hZ := zeroEstimate_holds (ι l) Λ (DegreeParameter ℓ) (VanishingOrderParameter ℓ) (nine_mul_degree_sq_add_one_lt_vanishingOrder ℓ (by omega)) _ hF'0 hF'deg hFk hline
  rw [hΛN] at hZ
  exact hZ.trans (zero_le ℓ (by omega))

theorem isog_lat (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : ZilberPinkModularCurves.G.NoCMLat W) (hst : StableCyclic W N) :
    (N : ℝ) ≤ isogenyEstimateConstant * ((Module.finrank ℚ K : ℝ) * (1 + hgt W.j)) ^ kIE := by
  obtain ⟨l, hleg⟩ := HeightsAndIsogenyEstimateStep.exists_isLeg W
  have := HeightsAndIsogenyEstimateStep.step_arith _ _ _ _ Module.finrank_pos (HeightsAndIsogenyEstimateStep.absLogHeight_nonneg₂ _)
    (boundL_holds K W l hleg) (isogenyEstimateNoCMLattice_aux K W N l hleg hno hst)
  unfold isogenyEstimateConstant kIE
  exact this

theorem top_lat : ZilberPinkModularCurves.G.G3top := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ isogenyEstimateConstant := by unfold isogenyEstimateConstant; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ kIE := by unfold kIE; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hconstGe1024 : (1024 : ℝ) ≤ (IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast le_isogenyBoundConstant hA B hd
  have hdk := IsogenyEstimate.F.FrameHeightReduction.le_isogenyBoundConstant₂ hA B (Module.finrank ℚ K)
  have hie := isog_lat K W N hno hS
  have h00 := IsogenyEstimate.MainTheorems₂.cyclicSubgroupBoundOfAbc_holds A B hA hU K W N hS
  generalize isogenyEstimateConstant = c at hc hie ⊢
  generalize kIE = κ at hκ hie ⊢
  generalize k1 = e at h00 ⊢
  set k : ℝ := (IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have hpow : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [hpow]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h00 with h1 | h2
  · have h1' : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have hZ : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2 := le_mul_of_one_le_right (by linarith) t1
      have t3 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans t3
    have hZ1 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans hZ
    have hZ2 := Real.self_le_rpow_of_one_le hZ1 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have hc2 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e * k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have hh0 : 0 ≤ hgt W.j := IsogenyEstimate.F.FrameHeightReduction.logHeight_nonneg_of_charZero _
    exact IsogenyEstimate.F.FrameHeightReduction.le_six_mul_sq_mul_rpow_of_le_log N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk hh0 h2 hie

theorem j_legendre_parameter : ZilberPinkModularCurves.G.LegendreParameterJ := by
  intro K _ _ W _ l' hleg
  obtain ⟨Cv, hCv⟩ := hleg
  have e1 : (IsogenyEstimate.Leg l').c₄ = (↑Cv.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← hCv, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (IsogenyEstimate.Leg l').Δ = (↑Cv.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← hCv, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑Cv.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end ZilberPinkModularCurves.G.LegendreParameterAndFactorials

namespace ZilberPinkModularCurves.G

theorem legendreParameterJ_holds : LegendreParameterJ := LegendreParameterAndFactorials.j_legendre_parameter

theorem isogenyEstimateNoCMLattice_holds : IsogenyEstimateNoCMLattice := LegendreParameterAndFactorials.isogenyEstimateNoCMLattice_aux

theorem G3top_holds : G3top := LegendreParameterAndFactorials.top_lat

end ZilberPinkModularCurves.G
