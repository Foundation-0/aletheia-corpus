import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.IntegerPolynomialLift
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.IntegerPolynomialNorm
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A IsogenyEstimate.G MvPolynomial NumberField

noncomputable section

lemma log_le_posLog' (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma liouville {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := log_le_posLog' (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma proj1_hvec_eq_comp {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    projectivePointOfAffine (hvec l1 r) = hvec l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [projectivePointOfAffine, hvec]
  | some j => rfl

lemma height_poly {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (hvec l1 r) G) ≤
      G.totalDegree * Height.logHeight (hvec l1 r) + Module.finrank ℚ K1 * Real.log (mvNorm G) := by
  have h := IsogenyEstimate.G.height_aeval_bound K1 (Fin 9) G (hvec l1 r)
  have h2 : Height.logHeight (projectivePointOfAffine (hvec l1 r)) ≤ Height.logHeight (hvec l1 r) := by
    rw [proj1_hvec_eq_comp]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma N_pos {l : ℂ} (Λ : Lat l) : 1 ≤ Λ.N := by
  unfold Lat.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hM0, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hM0, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have m00 : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have m01 : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.hM0, m00, m01]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma logHeight_nonneg_of_numberField {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ IsogenyEstimate.hgt x := by
  have h := IsogenyEstimate.G.htBridge_hb1 K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma numbers (L d h lN lL T : ℝ) (hd1 : 1 ≤ d) (hdh : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (hlN : 26 * lN ≤ h) (_hlN0 : 0 ≤ lN) (hlL : lL ≤ L) (hlL0 : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * lN + 119 * T * lL) < L ^ 2 * T / 4 := by
  have hd0 : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have e3 : d * lN ≤ L / 26000 := by nlinarith
  have e4 : d * lL ≤ d * L := mul_le_mul_of_nonneg_left hlL hd0.le
  have e5 : d * L ≤ L * L / 26000 := by nlinarith
  have e6 : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have e7 : d * (T * lN + 119 * T * lL) = T * (d * lN) + 119 * T * (d * lL) := by ring
  have e8 : T * (d * lN) ≤ T * (L / 26000) := by nlinarith
  have e9 : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have e10 : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have hTL : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma nat_pow_facts (ℓ : ℕ) (h46 : 46000 ≤ ℓ) :
    4 * DegreeParameter ℓ ≤ VanishingOrderParameter ℓ ∧ VanishingOrderParameter ℓ ≤ ℓ ^ 30 ∧ 1 ≤ VanishingOrderParameter ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold VanishingOrderParameter DegreeParameter
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma S_bound {l : ℂ} (Λ : Lat l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (vz Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (vz Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [vz, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have b1 := Nat.mul_le_mul_left a (hM 0 1)
  have b2 := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have hNl : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ hNl
  nlinarith

lemma B_bound (ℓ N T k S : ℕ) (h46 : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * DegreeParameter ℓ ≤ T) (hT30 : T ≤ ℓ ^ 30) (hT1 : 1 ≤ T) :
    DegreeParameter ℓ ^ 4 * 2 ^ T * (8 * S * (4 * DegreeParameter ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * DegreeParameter ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * DegreeParameter ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have s3 : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul hT30 hT30
    have s4 : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) s3
    have s5 : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * DegreeParameter ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : DegreeParameter ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold DegreeParameter
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hℓ1 (by omega)
  have p3 : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc DegreeParameter ℓ ^ 4 * 2 ^ T * (8 * S * (4 * DegreeParameter ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 p3) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma one_le_log_six_mul (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have h6 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem liouville_vanishing_of_lattice_bound (h2g : A2g) : DerivativeVanishingByLiouville := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdeg hc a ha k hk hsmall
  obtain ⟨lam, hl, hγ⟩ := gam_eq H F a k
  set G := bind₁ lam ((⇑(intDirectionalDerivation (vz Λ a)))^[k] (rename abscissaVariableEmbedding F)) with hG
  by_contra hne
  have hL := liouville ι (aeval (hvec l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖gam Λ F a k‖ := norm_pos_iff.mpr hne
  have hup : Real.log ‖gam Λ F a k‖ ≤ -(rho ℓ * VanishingOrderParameter ℓ / 4) := by
    have := Real.log_le_log hpos hsmall
    rwa [Real.log_exp] at this
  have hN := N_pos Λ
  obtain ⟨hD, hT30, hT1⟩ := nat_pow_facts ℓ H.h46
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := S_bound Λ ℓ a (VanishingOrderParameter ℓ) hM ha hT1 hN (by have := H.h46; omega)
  obtain ⟨hdegG, hnormG⟩ := G_bounds (DegreeParameter ℓ) (VanishingOrderParameter ℓ) k F hdeg hc (vz Λ a) lam hl
  have hB := B_bound ℓ Λ.N (VanishingOrderParameter ℓ) k _ H.h46 hN hk.le hS hD hT30 hT1
  have hnorm : mvNorm G ≤ Λ.N ^ VanishingOrderParameter ℓ * ℓ ^ (119 * VanishingOrderParameter ℓ) := hnormG.trans hB
  have hht := height_poly l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have hℓ1 : (1 : ℝ) ≤ ℓ := by have := H.h46; exact_mod_cast (show 1 ≤ ℓ by omega)
  have hlN0 : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have hlL0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
  have hlog : Real.log (mvNorm G) ≤ VanishingOrderParameter ℓ * Real.log Λ.N + 119 * VanishingOrderParameter ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (mvNorm G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (mvNorm G : ℝ) ≤ (Λ.N : ℝ) ^ VanishingOrderParameter ℓ * (ℓ : ℝ) ^ (119 * VanishingOrderParameter ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have hd1 : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have hhv : Height.logHeight (hvec l1 r) ≤ d * h0 l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hhv0 := Height.logHeight_nonneg (hvec l1 r)
  have h0ge : 26 * Real.log (6 * Λ.N) ≤ h0 l1 Λ.N := by
    unfold h0; have := logHeight_nonneg_of_numberField l1; linarith
  have hl6 := one_le_log_six_mul Λ.N hN
  have hlN : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have hlL : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hdegR : (G.totalDegree : ℝ) ≤ 3 * VanishingOrderParameter ℓ := by
    have : G.totalDegree ≤ 3 * VanishingOrderParameter ℓ := hdegG.trans (by omega)
    exact_mod_cast this
  have hT0 : (0 : ℝ) < VanishingOrderParameter ℓ := by exact_mod_cast hT1
  have key := numbers (ℓ : ℝ) d (h0 l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (VanishingOrderParameter ℓ) hd1 H.hd
    (by linarith) (by linarith) hlN0 hlL hlL0 hT0 (by exact_mod_cast H.h46)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (hvec l1 r) ≤ 3 * VanishingOrderParameter ℓ * (d * h0 l1 Λ.N) :=
    mul_le_mul hdegR hhv hhv0 (by positivity)
  have c2 : d * Real.log (mvNorm G) ≤ d * (VanishingOrderParameter ℓ * Real.log Λ.N + 119 * VanishingOrderParameter ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have e : rho ℓ * VanishingOrderParameter ℓ / 4 = (ℓ : ℝ) ^ 2 * VanishingOrderParameter ℓ / 4 := by simp [rho]
  linarith

end

end IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift
