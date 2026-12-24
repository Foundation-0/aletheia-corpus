/- Reading edition
Uses the cross-pair approximation estimate and a local coordinate expansion to derive
integral coordinate bounds and a quadratic approximation with error at most 2⁻¹ᐟ².
-/

import P.Arithmetic.C.ConstantElementsAndUnitStep
import P.Arithmetic.C.CharTwoQuadraticIdentityAndScaleCase

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem pow_eq_twoPowNeg {f : ℝ} (hfNonneg4 : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = twoPowNeg q :=
  (pow_left_inj₀ (pow_nonneg hfNonneg4 m) (twoPowNeg_pos q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [dyadic_scale_pow_of_mul_eq q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem coordinate_bounds_of_cross_pair : CoordinateBoundsFromCrossPair := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, hZDecomp, h7, hXBound⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.exists_curveData h2
  have s1 : secondMinusOne a = (C.z - 1 : nuUnitBall K (a 1)) := by rw [secondMinusOne, ← hz]; rfl
  have s2 : diffZeroOne a = (C.x - tInUnitBall K (a 1) : nuUnitBall K (a 1)) := by rw [diffZeroOne, ← hx]; rfl
  have hV2LeMax : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have hRhoLtOne : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have hLeOne18 := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (hV2LeMax.trans (max_le (h3.le.trans b) le_rfl)))
    have hOneLeNorm4 := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at hOneLeNorm4
    have hProdLt6 : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left hLeOne18 (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have hNormV2Lt := hV2LeMax.trans_lt (max_lt h3 hRhoLtOne)
  have hNuBound := h7.nu2 h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧ unitBallNu g = ‖c‖ :=
    fun c h => ⟨constOfNormLeOne c h, bounded_scalar_is_constant _ _, rfl, size_bounded_scalar _ _⟩
  obtain ⟨μ, hMuMem, hMuEq, hMuNorm⟩ := lift v₁ h3.le
  obtain ⟨ν, hNuMem, hNuEq, hNuNorm⟩ := lift v₂ hNormV2Lt.le
  obtain ⟨r, cr, hREq, hRNorm⟩ := lift ρ hRhoLtOne.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : nuUnitBall K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (nu_nonneg _) two_ne_zero).1 (by
    rw [← nu_pow]; simpa using ad hNuBound.le nu_t_le_one)⟩, rfl⟩
  have hS : unitBallNu (S ^ 2 - tInUnitBall K (a 1)) < 1 := hNuBound
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (nuUnitBall K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [hREq, eβ, hMuEq, hNuEq, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have hZSubOne : C.z - 1 = μ * tInUnitBall K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, hZDecomp, ← hMuEq, ← hNuEq, ← hREq]; rfl)
  have hNuSubMuLe : unitBallNu (ν - μ) ≤ unitBallNu r := by
    rw [hRNorm]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← nu_algebra_map (t := a 1), map_sub, ← hMuEq, ← hNuEq]; rfl
  have hXDiffLe : unitBallNu (C.x - tInUnitBall K (a 1) - (C.z - 1)) ≤ unitBallNu r := by rw [s1, s2] at hXBound; rw [hRNorm]; exact hXBound.nu2
  have hβ : unitBallNu β < unitBallNu μ := by rwa [nβ, hMuNorm]
  have hμ : unitBallNu μ < 1 := by rwa [hMuNorm]
  have hr : unitBallNu r ≤ unitBallNu μ := (lt_of_sq_lt (((congrArg unitBallNu e2).trans_le (size_mul_le_left _ _)).trans_lt (size_mul_lt_sq_of_lt_of_le hβ le_rfl))).le
  have m1 : unitBallNu (C.z - 1) ≤ unitBallNu μ := (congrArg unitBallNu (by linear_combination hZSubOne)).trans_le
    (val_add_le2 (val_add_le2 (size_mul_le_left μ (1 + tInUnitBall K (a 1))) (hNuSubMuLe.trans hr)) ((size_mul_le_left r S).trans hr))
  have hTwoLtMuPow : unitBallNu (2 : nuUnitBall K (a 1)) < unitBallNu (μ ^ 4) := by
    rw [← e1, size_pow, size_pow]; exact pow_lt_pow_left₀ hβ (val_nonneg2 _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.exists_normalization hMuMem hTwoLtMuPow.le m1 ((congrArg unitBallNu (by ring)).trans_le (val_add_le2 (hXDiffLe.trans hr) m1))
  obtain ⟨π, hPiSpec, rfl⟩ := N.smulCancels.root4 two_pos
  have hπ : unitBallNu π < 1 := by
    have := (hMuMem.pow 4).hSteps ((congrArg unitBallNu N.two.symm).trans_lt hTwoLtMuPow)
    rw [← pow_mul, size_pow] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have hR8Eq : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have hValBound := size_le_of_pow_le (by norm_num) ((congrArg unitBallNu hR8Eq).trans_le (size_mul_le_left _ _))
  obtain ⟨j, hJMem, -⟩ := (hMuMem.mul N.smulCancels).exists_factor_of_le hValBound
  obtain ⟨w, hWMem, hWEq, -⟩ := (hMuMem.mul N.smulCancels).exists_factor_of_le (hNuSubMuLe.trans hValBound)
  replace hWEq := hWEq (hNuMem.sub2 hMuMem)
  have hJPow8 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.hMuPos2 N.phi_ne_zero)) (by rw [← hR8Eq, hJMem]; ring)
  have hBEq : b = 1 + tInUnitBall K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.hMuPos2 (by linear_combination hZSubOne - N.hz + hWMem + S * hJMem)
  obtain ⟨R, -⟩ := C.red [] trivial
  have hOneJS : HasLevel 1 (j * S) := by
    have := N.ga
    have e : b - 1 - tInUnitBall K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination hBEq
    obtain ⟨y, hy, -, gy⟩ := N.smulCancels.exists_factor_of_le ((congrArg unitBallNu e).trans_le (size_mul_le_left _ _))
    rw [mul_left_cancel₀ N.phi_ne_zero (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.exists_next_step hμ hπ hPiSpec hWEq hOneJS hBEq ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) hJPow8
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (hNuNorm.trans_lt hNormV2Lt), add_zero, one_pow] at a1
    rw [ReductionSystem.pow_two_pow_injective (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + tInUnitBall K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * hBEq
  have hXDiffEq : C.x - tInUnitBall K (a 1) - μ * (1 + tInUnitBall K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * hBEq
  have hValLtMu : ∀ {y z : nuUnitBall K (a 1)}, y = μ * (π * z) → unitBallNu y < unitBallNu μ := fun e =>
    (congrArg unitBallNu e).trans_lt (hMuMem.val_mul_lt_of_lt_one N.hMuPos2 ((size_mul_le_left _ _).trans_lt hπ))
  have hValSubLt : ∀ {y z : nuUnitBall K (a 1)}, y - μ * (1 + tInUnitBall K (a 1)) = μ * (π * z) →
      StrictLe K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← hMuNorm, ← hMuEq, ← size_pow]
    exact strict_le_of_nu_lt ((congrArg unitBallNu (show y ^ 2 - (μ * (1 + tInUnitBall K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + tInUnitBall K (a 1))) * e)).trans_lt
      (size_mul_lt_sq_of_lt_of_le (hValLtMu e) (size_mul_le_left μ (π * z + 2 * (1 + tInUnitBall K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, hkEq9⟩, ⟨k₁, hSumEqK⟩, hKScale⟩, ⟨i, ⟨i₀, hIEq⟩, hIFixed⟩, l, l', ⟨l₀, el⟩, ⟨l₁, hL1Eq⟩, hCenter, hDistSix, hDistSeven⟩ :=
    M.fin fun k k' m ⟨k₀, hkEq9⟩ ⟨k₁, hSumEqK⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := size_pos_of_ne_zero N.hMuPos2
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (unitBallNu (μ * m)) (size_pos_of_ne_zero (mul_ne_zero N.hMuPos2 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact hValSubLt l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact hValSubLt hXDiffEq)
        (by rw [← h12, ← hkEq9, ← hx]; exact le_of_nu_le a1) (by rw [← hz', ← hSumEqK, ← hz]; exact le_of_nu_le a2)
        (norm_pos_iff.1 (p1.trans_eq hMuNorm))
      rw [hMuMem.size_mul3, ← hMuNorm, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have hLeOne18 := hc.nu2.trans nm.ge
      have hOneLeNorm4 := nu_sub_le_of_le (size_le_one C.p) (hLeOne18.trans (size_le_one m))
      have hProdLt6 : nu2 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg unitBallNu (mul_one (C.x * C.z)).symm).trans (C.nu_mul_eq_of_residues_ne_zero fun R v => by
        rw [map_mul, M.residue_x_eq_T, M.residue_z_eq_one, mul_one]; exact CharTwoValuedField.t_ne_zero (R.rootAvoids v))).trans size_one4
      rw [sub_sub_cancel, mul_assoc, nu_algebra_map_mul, hProdLt6, mul_one] at hOneLeNorm4
      exact ⟨constOfNormLeOne c hOneLeNorm4, bounded_scalar_is_constant _ _, hLeOne18⟩
  rw [size_pow] at f1 hKScale hIFixed hDistSeven
  rw [pow_eq_twoPowNeg (val_nonneg2 _) f1 (7 / 4) 28 (by norm_num)] at hKScale
  rw [pow_eq_twoPowNeg (val_nonneg2 _) f1 (3 / 2) 24 (by norm_num)] at hIFixed
  rw [pow_eq_twoPowNeg (val_nonneg2 _) f1 (1 / 2) 8 (by norm_num)] at hDistSeven
  have two : ((2 : nuUnitBall K (a 1)) : F) = 2 := map_ofNat (nuUnitBall K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← hMuEq, ← two]; exact f2
  · rw [s1, ← hMuNorm, ← hMuEq]; exact strict_le_of_nu_lt (hValLtMu l1)
  · rw [s2, ← hMuNorm, ← hMuEq]; exact strict_le_of_nu_lt (hValLtMu hXDiffEq)
  · rw [← hz, ← hkEq9, ← hSumEqK]; exact le_of_nu_le hKScale
  · rw [← hp, ← hx, ← hz, ← hIEq]; exact le_of_nu_le hIFixed
  · rw [← nu_algebra_map (t := a 1), map_sub, map_one, ← el]; exact hCenter
  · rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← hL1Eq, ← two]; exact hDistSix
  · rw [← hx, ← hz, ← el, ← hL1Eq]; exact le_of_nu_le hDistSeven

end ArithmeticCore.GaussNorm
