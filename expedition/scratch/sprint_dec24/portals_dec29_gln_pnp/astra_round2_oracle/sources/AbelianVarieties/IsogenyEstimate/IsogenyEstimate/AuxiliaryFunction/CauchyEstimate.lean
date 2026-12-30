import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.ChainRule
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LogBoundStep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.WeierstrassChainRule

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A

noncomputable section

theorem periodPair_omega_one_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem periodPair_omega_two_ne_zero (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section Geo

variable {l : ℂ} (Λ : Lat l)

theorem varpi_eq (i : Fin 4) : Λ.varpi i = Λ.L2.ω₁ * Λ.w1 i + Λ.L2.ω₂ * Λ.w2 i := by
  fin_cases i <;> simp [Lat.varpi, Lat.w1, Lat.w2, Lat.Mw, Λ.hM0, Λ.hM1] <;> ring

theorem varpi_ne (i : Fin 4) : Λ.varpi i ≠ 0 := by
  fin_cases i <;> simp [Lat.varpi, periodPair_omega_one_ne_zero, periodPair_omega_two_ne_zero]

theorem N_ne : Λ.N ≠ 0 := by
  intro hN
  have hdet : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at hdet
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.hM0
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hdet]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hdet]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨h10, h00⟩ := hind _ _ hA
  obtain ⟨h11, h01⟩ := hind _ _ hB
  have h00' : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp h00
  have h01' : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp h01
  apply periodPair_omega_one_ne_zero Λ.L1
  rw [e0, h00', h01']
  simp

theorem varpi_mul_zt_eq (ℓ : ℕ) (hη : (eta Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.varpi i * zt Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (eta Λ ℓ : ℂ)) =
      Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i := by
  simp only [zt, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hv := varpi_ne Λ i
  have h1 := periodPair_omega_one_ne_zero Λ.L2
  have e := varpi_eq Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.varpi i = p := ⟨_, rfl⟩
  rw [hp] at hv e ⊢
  subst e
  field_simp
  ring

theorem im_inv_ne {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem tau_im_ne (i : Fin 4) : (periodRatio Λ i).im ≠ 0 := by
  have h1 := Λ.red1.1
  have h2 := Λ.red2.1
  fin_cases i
  · simpa [periodRatio] using h1.ne'
  · have := im_inv_ne h1
    rw [inv_div] at this
    simpa [periodRatio] using this
  · simpa [periodRatio] using h2.ne'
  · have := im_inv_ne h2
    rw [inv_div] at this
    simpa [periodRatio] using this

theorem mem_lat_iff (i : Fin 4) (ζ : ℂ) (h : Λ.varpi i * ζ ∈ (Λ.blk i).lattice) :
    ∃ m k : ℤ, ζ = m + k * periodRatio Λ i := by
  have a1 := periodPair_omega_one_ne_zero Λ.L1
  have a2 := periodPair_omega_two_ne_zero Λ.L1
  have b1 := periodPair_omega_one_ne_zero Λ.L2
  have b2 := periodPair_omega_two_ne_zero Λ.L2
  fin_cases i
  · simp only [Lat.varpi, Lat.blk] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [periodRatio]
    field_simp
    linear_combination -hmn
  · simp only [Lat.varpi, Lat.blk] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [periodRatio]
    field_simp
    linear_combination -hmn
  · simp only [Lat.varpi, Lat.blk] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [periodRatio]
    field_simp
    linear_combination -hmn
  · simp only [Lat.varpi, Lat.blk] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [periodRatio]
    field_simp
    linear_combination -hmn

theorem S_zero_of_mem (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (hsmall : |ζ.im| ≤ IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ + 2)
    (h : Λ.varpi i * ζ ∈ (Λ.blk i).lattice) : SineProduct Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := mem_lat_iff Λ i ζ h
  have hτ := tau_im_ne Λ i
  have him : ((m : ℂ) + (k : ℂ) * periodRatio Λ i).im = (k : ℝ) * (periodRatio Λ i).im := by simp
  rw [him, abs_mul] at hsmall
  have hk : (k.natAbs : ℝ) ≤ (IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ + 2) / |(periodRatio Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using hsmall
  have hk2 : k.natAbs ≤ IsogenyEstimate.TranscendenceArgument.A.SineProductRange Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * periodRatio Λ i - (k : ℂ) * periodRatio Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end Geo

section Num

theorem lin_le_exp {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem pow_le_exp {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (lin_le_exp hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem T_cast (ℓ : ℕ) : ((VanishingOrderParameter ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [VanishingOrderParameter, DegreeParameter]; push_cast; ring

theorem D_cast (ℓ : ℕ) : ((DegreeParameter ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [DegreeParameter]; push_cast; ring

theorem T_le_exp {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have h30 := pow_le_exp (x := L) (by linarith) 30
  have hL1 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast h30
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem K_bound {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (_hN0 : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := pow_le_exp (x := L) (by linarith) 32
  have hL1 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ hL1 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ hL1
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have hA0 : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem final_num (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < VanishingOrderParameter ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ) /
        Real.exp (-(rho ℓ + ℓ)) ^ k ≤ Real.exp (-(rho ℓ * VanishingOrderParameter ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := T_cast ℓ
  have hD := D_cast ℓ
  have hTe : ((VanishingOrderParameter ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact T_le_exp hL
  have hkT : (k : ℝ) ≤ VanishingOrderParameter ℓ := by exact_mod_cast hk.le
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hfact : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ hk0 (hkT.trans hTe) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(rho ℓ + ℓ)) ^ k = Real.exp (-(k * (rho ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ) *
        Real.exp (k * (rho ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ) *
        Real.exp (k * (rho ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (rho ℓ + 2 * ℓ) - 14 / 10 * rho ℓ * VanishingOrderParameter ℓ +
          160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(rho ℓ * VanishingOrderParameter ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ rho ℓ + 2 * ℓ := by unfold rho; positivity
        have h1 : (k : ℝ) * (rho ℓ + 2 * ℓ) ≤ VanishingOrderParameter ℓ * (rho ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right hkT hρ
        simp only [rho, IsogenyEstimate.TranscendenceArgument.A.StripHeight] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have hL1 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ hL1 (by norm_num)
        have h29 : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : Lat l)

theorem N_le {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : Hyp Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (N_ne Λ)
  have hlog : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ hgt l1 := IsogenyEstimate.TranscendenceArgument.HeightsAndIsogenyEstimateStep.absLogHeight_nonneg₂ l1
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : h0 l1 Λ.N = 3 * hgt l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have hlog' : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have h6 : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact hlog'
  linarith

end Main

section Proof

theorem norm_inv_varpi_le {l : ℂ} (Λ : Lat l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.varpi i‖⁻¹ ≤ E := by
  have r1 := Λ.red1.2.2
  have r2 := Λ.red2.2.2
  have a1 := periodPair_omega_one_ne_zero Λ.L1
  have b1 := periodPair_omega_one_ne_zero Λ.L2
  have q1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have q2 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 b1)] at r2; linarith
  fin_cases i
  · simpa [Lat.varpi] using h1
  · simp only [Lat.varpi]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) q1).trans h1
  · simpa [Lat.varpi] using h2
  · simp only [Lat.varpi]
    simpa using (inv_anti₀ (norm_pos_iff.2 b1) q2).trans h2

theorem norm_v_le {l : ℂ} (Λ : Lat l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.w1 + (a : ℂ) • Λ.w2) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [Lat.w1, Lat.w2, Lat.Mw] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [Lat.w1, Lat.w2, Lat.Mw] using key _ _ (hB 1 0) (hB 1 1)
  · simp [Lat.w1, Lat.w2, Lat.Mw]; nlinarith
  · simp [Lat.w1, Lat.w2, Lat.Mw]; nlinarith

theorem sigma_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have hlog : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ := by unfold IsogenyEstimate.TranscendenceArgument.A.StripHeight; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem cauchy_estimate_of_lattice_bounds (h2e : A2e) (h2f : A2f) (h2g : A2g) (h3d : SineProductLowerBound) (h3e : A3e) : DirectionalDerivativeCauchyBound := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdeg hsmall a ha k hk
  have h46 := H.h46
  have hℓ1 : 1 ≤ ℓ := le_trans (by norm_num) h46
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast h46
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, he2⟩ := h2e l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have hNle := N_le Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (N_ne Λ)
  have haT : (a : ℝ) ≤ VanishingOrderParameter ℓ := by exact_mod_cast ha
  have hT := T_cast ℓ
  have hT0 : (0 : ℝ) ≤ VanishingOrderParameter ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have hB2 : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + VanishingOrderParameter ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.exp (-(rho ℓ + ℓ)) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 he2
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 2 * Λ.N * ℓ * (1 + VanishingOrderParameter ℓ + ℓ) * E := ⟨_, rfl⟩
  have hKb4 : 4 * ℓ * Kb ≤ Real.exp ℓ := by
    rw [hKb, hT, hE]; exact K_bound hℓ hNle (by linarith)
  have hEK : E ≤ Kb := by rw [hKb]; exact le_mul_of_one_le_left hE0.le hB2
  have hrr0 : 0 < rr ℓ := Real.exp_pos _
  have hrr1 : rr ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold rho; nlinarith)
  have h4l : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * Kb ≤ 1 / (4 * ℓ) * rr ℓ := by
    have hR' : R = rr ℓ * Real.exp (-ℓ) := by
      rw [hRdef, rr, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * Kb ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * Kb * (4 * ℓ) = (4 * ℓ * Kb) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ hKb4 (Real.exp_pos _).le
    rw [hR']
    calc rr ℓ * Real.exp (-ℓ) * Kb = rr ℓ * (Real.exp (-ℓ) * Kb) := by ring
      _ ≤ rr ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * rr ℓ := by ring
  have hRK1 : R * Kb ≤ rr ℓ := hRK.trans (mul_le_of_le_one_left hrr0.le h4l)
  have hRK2 : R * Kb ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ,
      Cst = Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ) :=
    ⟨_, rfl⟩
  have hη0 : 0 < eta Λ ℓ := by
    unfold eta
    have := norm_pos_iff.2 (periodPair_omega_one_ne_zero Λ.L2)
    positivity
  have hη : (eta Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast hη0.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ LineParametersOffPoles Λ (fun i => Λ.varpi i / 2) (Λ.w1 + (a : ℂ) • Λ.w2) ∧
      ‖MvPolynomial.eval (Λ.psi fun i => Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i)
        (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ Cst := by
    intro w hw
    have hdec := varpi_mul_zt_eq Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (eta Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at hdec
    have hzt : ∀ i, ‖zt Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have hvi := varpi_ne Λ i
      have hsub : zt Λ ℓ i t s - 1 / 2 = w * (Λ.w1 + (a : ℂ) • Λ.w2) i / Λ.varpi i := by
        have := hdec i
        rw [eq_div_iff hvi]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := norm_v_le Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := norm_inv_varpi_le Λ E he1 he2 i
      calc ‖w‖ * ‖(Λ.w1 + (a : ℂ) • Λ.w2) i‖ * ‖Λ.varpi i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) hR0.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * Kb := by
          have h3 : 1 + (a : ℝ) ≤ 1 + VanishingOrderParameter ℓ + ℓ := by linarith
          rw [hKb]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hE0.le) hR0.le
        _ ≤ 1 / (4 * ℓ) := hRK2
    have htb : ‖t‖ ≤ rr ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw he2 (by positivity) hR0.le
        _ ≤ R * Kb := by gcongr
        _ ≤ rr ℓ := hRK1
    have hsb : ‖s‖ ≤ rr ℓ := by
      have hηr : ‖(eta Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ VanishingOrderParameter ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ VanishingOrderParameter ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (periodPair_omega_one_ne_zero Λ.L2)
      have hNl : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, hηr]; field_simp
        _ ≤ R * (VanishingOrderParameter ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (VanishingOrderParameter ℓ + ℓ) * E) := by ring
        _ ≤ R * Kb := by
          have h3 : (VanishingOrderParameter ℓ : ℝ) + ℓ ≤ 1 + VanishingOrderParameter ℓ + ℓ := by linarith
          rw [hKb]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hE0.le) hR0.le
        _ ≤ rr ℓ := hRK1
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ)) ≤
        ‖SineProduct Λ ℓ i (zt Λ ℓ i t s)‖ :=
      fun i => (sigma_ge ℓ hℓ1).trans (h3d l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.varpi i * zt Λ ℓ i t s ∉ (Λ.blk i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ + 2 := by
        have : 0 ≤ IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ := by unfold IsogenyEstimate.TranscendenceArgument.A.StripHeight; positivity
        linarith
      have him : |(zt Λ ℓ i t s).im| ≤ IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ + 2 := by
        have e1 : (zt Λ ℓ i t s - 1 / 2).im = (zt Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (zt Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := S_zero_of_mem Λ ℓ i _ him hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [LineParametersOffPoles, Set.mem_ofPred_eq]
      intro i
      rw [← hdec i]
      exact hoff i
    · have heq := h3e l Λ ℓ F t s hdeg hoff
      have hG : MvPolynomial.eval (Λ.psi fun i => Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i)
            (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.psi fun i => Λ.varpi i * zt Λ ℓ i t s)
            (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i) =
            fun i => Λ.varpi i * zt Λ ℓ i t s := funext fun i => (hdec i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ)) ≤
          ‖∏ i, SineProduct Λ ℓ i (zt Λ ℓ i t s) ^ (2 * DegreeParameter ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ)) ^ (2 * DegreeParameter ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖SineProduct Λ ℓ i (zt Λ ℓ i t s)‖ ^ (2 * DegreeParameter ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have hphi := hsmall t s htb hsb
      rw [heq, norm_mul] at hphi
      have hPpos := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ)) /
              ‖∏ i, SineProduct Λ ℓ i (zt Λ ℓ i t s) ^ (2 * DegreeParameter ℓ)‖ := by
            rw [le_div_iff₀ hPpos]; linarith
        _ ≤ Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimate.TranscendenceArgument.A.StripHeight ℓ * DegreeParameter ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = Cst := by rw [hCst, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ LineParametersOffPoles Λ (fun i => Λ.varpi i / 2) (Λ.w1 + (a : ℂ) • Λ.w2) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.psi fun i => Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i)
      (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hR0.ne']
    exact (differentiableOn_eval_psi_line Λ (fun i => Λ.varpi i / 2) (Λ.w1 + (a : ℂ) • Λ.w2) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.psi fun i => Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i)
      (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ Cst :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hdc hC
  have descentField2 : gam Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.psi fun i => Λ.varpi i / 2 + w * (Λ.w1 + (a : ℂ) • Λ.w2) i)
      (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [iter_eq Λ (fun i => Λ.varpi i / 2) (Λ.w1 + (a : ℂ) • Λ.w2) _ k 0
      (hsub (Metric.mem_closedBall_self hR0.le))]
    simp [gam, Lat.p0]
  rw [descentField2]
  refine hcau.trans ?_
  rw [hCst, hRdef]
  exact final_num ℓ k h46 hk

end Proof

end

end IsogenyEstimate.TranscendenceArgument.WeierstrassChainRule
