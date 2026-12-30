import Mathlib
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues
import AbelianVarieties.IsogenyEstimate.Velu.Part02
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionDerivations
import AbelianVarieties.IsogenyEstimate.Velu.CommutingDerivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.VeluCommutingDerivations

open Polynomial

noncomputable section

theorem velu_differential_equation_of (h2b : IsogenyEstimate.V.V2b) (h5 : IsogenyEstimate.V.V5) : IsogenyEstimate.V.V3b := by
  intro Om _ _ _ l hl0 hl1 C _ δ hδ
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (IsogenyEstimate.ord l C : Om) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hD2 : IsogenyEstimate.Q l C ^ 3 - IsogenyEstimate.R l C ^ 2 ≠ 0 := by
    have h := h5 Om l hl0 hl1 C
    simpa [IsogenyEstimate.D2, IsogenyEstimate.VariableQ, IsogenyEstimate.VariableR, IsogenyEstimate.vel] using h
  have hRQ : IsogenyEstimate.R l C ^ 2 - IsogenyEstimate.Q l C ^ 3 ≠ 0 := by
    intro h; apply hD2; linear_combination -h
  have haOm : 2 * IsogenyEstimate.a l * l * (l - 1) = 1 := by
    rw [IsogenyEstimate.a]; field_simp
  set k1 : Om := (2 * IsogenyEstimate.R l C * δ (IsogenyEstimate.R l C) - 3 * IsogenyEstimate.Q l C ^ 2 * δ (IsogenyEstimate.Q l C)) /
    (6 * (IsogenyEstimate.R l C ^ 2 - IsogenyEstimate.Q l C ^ 3)) with hyp434
  set k2 : Om := (2 * IsogenyEstimate.Q l C * δ (IsogenyEstimate.R l C) - 3 * IsogenyEstimate.R l C * δ (IsogenyEstimate.Q l C)) /
    (6 * (IsogenyEstimate.R l C ^ 2 - IsogenyEstimate.Q l C ^ 3)) with hyp436
  have hkQ : δ (IsogenyEstimate.Q l C) = 2 * IsogenyEstimate.Q l C * k1 - 2 * IsogenyEstimate.R l C * k2 := by
    rw [hyp434, hyp436]; field_simp; ring
  have hkR : δ (IsogenyEstimate.R l C) = 3 * IsogenyEstimate.R l C * k1 - 3 * IsogenyEstimate.Q l C ^ 2 * k2 := by
    rw [hyp434, hyp436]; field_simp; ring
  set ι := algebraMap Om (RatFunc Om) with hι
  have hιinj : Function.Injective ι := (algebraMap Om (RatFunc Om)).injective
  set x : RatFunc Om := RatFunc.X with hxdef
  set F := algebraMap Om[X] (RatFunc Om) (IsogenyEstimate.f l) with hFdef
  set F1 := algebraMap Om[X] (RatFunc Om) (derivative (IsogenyEstimate.f l)) with hyp156
  set X := IsogenyEstimate.V.VeluXNormalised l C with hXdef
  set Lam := IsogenyEstimate.Lam l C with hLamdef
  set nh : RatFunc Om := ((IsogenyEstimate.ord l C : ℕ) : RatFunc Om) with hnhdef
  have hdxX : dx x = 1 := dx_X_eq_one₂
  have hexX : de δ x = 0 := de_X_eq_zero δ
  have hdc : ∀ c : Om, dx (ι c) = 0 := dx_algebraMap_const
  have hec : ∀ c : Om, de δ (ι c) = ι (δ c) := coeffDerivation_algebraMap δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [hFdef, IsogenyEstimate.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, algebraMap_ratFunc_C]
  have hF1 : F1 = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [hyp156, ← dx_algebraMap_polynomial, ← hFdef, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdxX, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [IsogenyEstimate.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : Om)
  have hM : ∀ z, IsogenyEstimate.M l z = F1 * z + 2 * F * dx z := by
    intro z; rw [IsogenyEstimate.M, ratFuncDeriv_eq]
  have hV1 : X = x + ι (IsogenyEstimate.p l C) - (F1 * Lam + 2 * F * dx Lam) := by
    rw [← hM]; exact IsogenyEstimate.V.V1a_holds Om l C
  have hV2 : F * dx X ^ 2 = nh * (X ^ 3 - 3 * ι (IsogenyEstimate.Q l C) * X + 2 * ι (IsogenyEstimate.R l C)) := by
    have h := h2b Om l hl0 hl1 C
    rw [IsogenyEstimate.gh_eq l C hn, ratFuncDeriv_eq] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have hnh : nh = ι (IsogenyEstimate.ord l C : Om) := by rw [hnhdef, map_natCast]
  have hnh0 : nh ≠ 0 := by
    rw [hnh]; exact (map_ne_zero ι).mpr hn
  have hdn : dx nh = 0 := by rw [hnh]; exact hdc _
  have hen : de δ nh = 0 := by rw [hnh, hec, Derivation.map_natCast, map_zero]
  have hel : de δ (ι l) = 1 := by rw [hec, hδ, map_one]
  have ha : 2 * ι (IsogenyEstimate.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι haOm
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : dx X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_const_of_deriv_eq_zero X h0
    have hMl : IsogenyEstimate.M l Lam = ι (IsogenyEstimate.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (IsogenyEstimate.V.V3a_holds Om l hl0 hl1 Lam _ _ hMl).2.2
    exact one_ne_zero this
  have heq' : de δ (ι (IsogenyEstimate.Q l C)) = 2 * ι (IsogenyEstimate.Q l C) * ι k1 - 2 * ι (IsogenyEstimate.R l C) * ι k2 := by
    rw [hec, hkQ]; simp only [map_sub, map_mul, map_ofNat]
  have her' : de δ (ι (IsogenyEstimate.R l C)) = 3 * ι (IsogenyEstimate.R l C) * ι k1 - 3 * ι (IsogenyEstimate.Q l C) ^ 2 * ι k2 := by
    rw [hec, hkR]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := step1 dx (de δ) x (ι l) (ι (IsogenyEstimate.p l C)) (ι (IsogenyEstimate.Q l C)) (ι (IsogenyEstimate.R l C)) nh
    (ι (IsogenyEstimate.a l)) (ι k1) (ι k2) Lam X F F1 dx_X_eq_one₂ (de_X_eq_zero δ) (hdc _) hel (hdc _)
    heq' (hdc _) her' hdn hen (hdc _) (hdc _) (hdc _)
    (comm δ) hF hF1 hV1 hV2 hX1 hF0 ha
  obtain ⟨z, hzdef⟩ : ∃ z, z = (de δ X - (ι k2 * X ^ 2 + ι k1 * X - 2 * ι (IsogenyEstimate.Q l C) * ι k2) +
      2 * ι (IsogenyEstimate.a l) * x * (x - 1) * dx X - ι k2 * F * Lam * dx X) / (dx X * F) := ⟨_, rfl⟩
  rw [← hzdef] at hs1
  have hMz : IsogenyEstimate.M l z = ι (k1 - k2 * IsogenyEstimate.p l C - 2 * IsogenyEstimate.a l * l) + ι (2 * IsogenyEstimate.a l - k2) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨hz0, hα, hβ⟩ := IsogenyEstimate.V.V3a_holds Om l hl0 hl1 z _ _ hMz
  have hk2 : k2 = 2 * IsogenyEstimate.a l := by linear_combination -hβ
  have hk1 : k1 = 2 * IsogenyEstimate.a l * (IsogenyEstimate.p l C + l) := by linear_combination hα + IsogenyEstimate.p l C * hk2
  have hη : de δ X = (2 * ι (IsogenyEstimate.a l) * X ^ 2 + 2 * ι (IsogenyEstimate.a l) * (ι (IsogenyEstimate.p l C) + ι l) * X -
      2 * ι (IsogenyEstimate.Q l C) * (2 * ι (IsogenyEstimate.a l))) - 2 * ι (IsogenyEstimate.a l) * x * (x - 1) * dx X +
      2 * ι (IsogenyEstimate.a l) * F * Lam * dx X := by
    have hk2' : ι k2 = 2 * ι (IsogenyEstimate.a l) := by rw [hk2, map_mul, map_ofNat]
    have hk1' : ι k1 = 2 * ι (IsogenyEstimate.a l) * (ι (IsogenyEstimate.p l C) + ι l) := by
      rw [hk1, map_mul, map_mul, map_add, map_ofNat]
    rw [hz0, eq_comm, div_eq_zero_iff] at hzdef
    rcases hzdef with h | h
    · rw [hk1', hk2'] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have hMX := second_order_eq_of_velu_equation dx (ι (IsogenyEstimate.Q l C)) (ι (IsogenyEstimate.R l C)) nh X F F1
    (by rw [hFdef, hyp156, dx_algebraMap_polynomial]) (hdc _) (hdc _) hdn hV2 hX1
  have hs2 := step2 dx (de δ) x (ι l) (ι (IsogenyEstimate.p l C)) (ι (IsogenyEstimate.Q l C)) nh (ι (IsogenyEstimate.a l)) Lam X F F1
    dx_X_eq_one₂ (de_X_eq_zero δ) (hdc _) hel hdn (hdc _) (hdc _) (comm δ) hF hF1 hV1 hMX hη hnh0 ha
  have hMw := hs2
  rw [← hM, hec] at hMw
  have hMw' : IsogenyEstimate.M l (de δ Lam + ι (IsogenyEstimate.a l) * (dx X / nh + (X + 3 * x - 2 - ι (IsogenyEstimate.p l C)) * Lam +
      2 * x * (x - 1) * dx Lam - 1)) =
      ι (δ (IsogenyEstimate.p l C) - IsogenyEstimate.a l * (IsogenyEstimate.p l C ^ 2 + 2 * l * IsogenyEstimate.p l C + l - IsogenyEstimate.Q l C)) + ι 0 * x := by
    rw [hMw]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (IsogenyEstimate.V.V3a_holds Om l hl0 hl1 _ _ _ hMw').2.1
  have hδp : δ (IsogenyEstimate.p l C) = IsogenyEstimate.a l * (IsogenyEstimate.p l C ^ 2 + 2 * l * IsogenyEstimate.p l C + l - IsogenyEstimate.Q l C) := by
    linear_combination hp
  have hδa : δ (IsogenyEstimate.a l) = -(2 * IsogenyEstimate.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ haOm
    have hδ2 : δ (2 : Om) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (IsogenyEstimate.a l) * h - δ (IsogenyEstimate.a l) * haOm
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (IsogenyEstimate.vel l C) (IsogenyEstimate.D ℤ (IsogenyEstimate.VariableL ℤ))
    rw [IsogenyEstimate.D_l, map_one, hδ]
  · show δ (IsogenyEstimate.a l) = MvPolynomial.aeval (IsogenyEstimate.vel l C) (IsogenyEstimate.D ℤ (IsogenyEstimate.VariableA ℤ))
    rw [IsogenyEstimate.D_a]
    simp [IsogenyEstimate.VariableA, IsogenyEstimate.VariableL, IsogenyEstimate.vel, hδa]
  · show δ (IsogenyEstimate.P l C) = MvPolynomial.aeval (IsogenyEstimate.vel l C) (IsogenyEstimate.D ℤ (IsogenyEstimate.VariableP ℤ))
    rw [IsogenyEstimate.D_P]
    simp [IsogenyEstimate.VariableA, IsogenyEstimate.VariableL, IsogenyEstimate.VariableP, IsogenyEstimate.VariableQ, IsogenyEstimate.cY, IsogenyEstimate.vel, IsogenyEstimate.P, hδp, hδ]
    linear_combination -haOm
  · show δ (IsogenyEstimate.Q l C) = MvPolynomial.aeval (IsogenyEstimate.vel l C) (IsogenyEstimate.D ℤ (IsogenyEstimate.VariableQ ℤ))
    rw [IsogenyEstimate.D_Q]
    simp [IsogenyEstimate.VariableA, IsogenyEstimate.VariableP, IsogenyEstimate.VariableQ, IsogenyEstimate.VariableR, IsogenyEstimate.vel, IsogenyEstimate.P, hkQ, hk1, hk2]
    ring
  · show δ (IsogenyEstimate.R l C) = MvPolynomial.aeval (IsogenyEstimate.vel l C) (IsogenyEstimate.D ℤ (IsogenyEstimate.VariableR ℤ))
    rw [IsogenyEstimate.D_R]
    simp [IsogenyEstimate.VariableA, IsogenyEstimate.VariableP, IsogenyEstimate.VariableQ, IsogenyEstimate.VariableR, IsogenyEstimate.vel, IsogenyEstimate.P, hkR, hk1, hk2]
    ring

end

end IsogenyEstimate.V.VeluCommutingDerivations
