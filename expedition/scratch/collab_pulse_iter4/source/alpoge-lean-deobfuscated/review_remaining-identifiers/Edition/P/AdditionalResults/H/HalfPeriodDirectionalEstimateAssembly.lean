/- Reading edition
Combines period and matrix bounds, sine product lower bounds and auxiliary function
factorization with explicit exponential estimates along directions through half periods.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction
import P.AdditionalResults.W.WeierstrassDirectionalChainRule
import P.AdditionalResults.E.ExplicitIsogenyHeightReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.HalfPeriodDirectionalEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A

noncomputable section

theorem first_period_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem second_period_ne_zero2 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section ActionDatum

variable {l : ℂ} (Λ : PeriodData l)

theorem period_vector_eq_graph_combination (i : Fin 4) : Λ.periodVector i = Λ.L2.ω₁ * Λ.hWidthBound i + Λ.L2.ω₂ * Λ.periodVector3 i := by
  fin_cases i <;> simp [PeriodData.periodVector, PeriodData.hWidthBound, PeriodData.periodVector3, PeriodData.periodGraphMatrix, Λ.hOmegaOne2, Λ.hM1] <;> ring

theorem period_vector_ne_zero (i : Fin 4) : Λ.periodVector i ≠ 0 := by
  fin_cases i <;> simp [PeriodData.periodVector, first_period_ne_zero, second_period_ne_zero2]

theorem lattice_index_ne_zero : Λ.N ≠ 0 := by
  intro hN
  have hDetZero : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at hDetZero
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.hOmegaOne2
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hDetZero]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hDetZero]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨hAComponent, hNegEntryZeroZero⟩ := hind _ _ hA
  obtain ⟨hBComponent, hNegEntryZeroOne⟩ := hind _ _ hB
  have hM00 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp hNegEntryZeroZero
  have hEntryZeroOneEqZero : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp hNegEntryZeroOne
  apply first_period_ne_zero Λ.L1
  rw [e0, hM00, hEntryZeroOneEqZero]
  simp

theorem scaled_argument_eq_half_period_line (ℓ : ℕ) (hη : (etaOfScale Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.periodVector i * seq2 Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (etaOfScale Λ ℓ : ℂ)) =
      Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i := by
  simp only [seq2, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hLatticeIndex := period_vector_ne_zero Λ i
  have h1 := first_period_ne_zero Λ.L2
  have e := period_vector_eq_graph_combination Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.periodVector i = p := ⟨_, rfl⟩
  rw [hp] at hLatticeIndex e ⊢
  subst e
  field_simp
  ring

theorem inv_im_ne_zero_of_im_pos {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem periodRatio_im_ne_zero (i : Fin 4) : (periodRatios Λ i).im ≠ 0 := by
  have h1 := Λ.assemble_reconstruction_input.1
  have h2 := Λ.latticeRelation.1
  fin_cases i
  · simpa [periodRatios] using h1.ne'
  · have := inv_im_ne_zero_of_im_pos h1
    rw [inv_div] at this
    simpa [periodRatios] using this
  · simpa [periodRatios] using h2.ne'
  · have := inv_im_ne_zero_of_im_pos h2
    rw [inv_div] at this
    simpa [periodRatios] using this

theorem normalized_lattice_coordinates (i : Fin 4) (ζ : ℂ) (h : Λ.periodVector i * ζ ∈ (Λ.matrixBlock i).lattice) :
    ∃ m k : ℤ, ζ = m + k * periodRatios Λ i := by
  have a1 := first_period_ne_zero Λ.L1
  have a2 := second_period_ne_zero2 Λ.L1
  have b1 := first_period_ne_zero Λ.L2
  have hSecondLattice := second_period_ne_zero2 Λ.L2
  fin_cases i
  · simp only [PeriodData.periodVector, PeriodData.matrixBlock] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [periodRatios]
    field_simp
    linear_combination -hmn
  · simp only [PeriodData.periodVector, PeriodData.matrixBlock] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [periodRatios]
    field_simp
    linear_combination -hmn
  · simp only [PeriodData.periodVector, PeriodData.matrixBlock] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [periodRatios]
    field_simp
    linear_combination -hmn
  · simp only [PeriodData.periodVector, PeriodData.matrixBlock] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [periodRatios]
    field_simp
    linear_combination -hmn

theorem sine_product_zero_in_closed_strip (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (hImLe5 : |ζ.im| ≤ CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ + 2)
    (h : Λ.periodVector i * ζ ∈ (Λ.matrixBlock i).lattice) : sineProduct Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := normalized_lattice_coordinates Λ i ζ h
  have hτ := periodRatio_im_ne_zero Λ i
  have hMapAux4 : ((m : ℂ) + (k : ℂ) * periodRatios Λ i).im = (k : ℝ) * (periodRatios Λ i).im := by simp
  rw [hMapAux4, abs_mul] at hImLe5
  have hk : (k.natAbs : ℝ) ≤ (CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ + 2) / |(periodRatios Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using hImLe5
  have hNatAbsLeFloor : k.natAbs ≤ CyclicIsogenyBounds.PeriodMethod.A.stripRegion Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * periodRatios Λ i - (k : ℂ) * periodRatios Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end ActionDatum

section Num

theorem self_le_exp_div {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem pow_le_exp_mul_div {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (self_le_exp_div hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem cast_derivative_order_eq (ℓ : ℕ) : ((Compat ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [Compat, leftKer]; push_cast; ring

theorem cast_degree_bound_eq (ℓ : ℕ) : ((leftKer ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [leftKer]; push_cast; ring

theorem derivative_order_le_exp {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have hLPowThirty := pow_le_exp_mul_div (x := L) (by linarith) 30
  have hOneLeL9 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast hLPowThirty
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem direction_scale_growth_le_exp {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (hNNonneg : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := pow_le_exp_mul_div (x := L) (by linarith) 32
  have hOneLeL9 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ hOneLeL9 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ hOneLeL9
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have hProductNonneg : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem factorial_exp_ratio_le (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < Compat ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ) + 160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ) /
        Real.exp (-(rho2 ℓ + ℓ)) ^ k ≤ Real.exp (-(rho2 ℓ * Compat ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := cast_derivative_order_eq ℓ
  have hD := cast_degree_bound_eq ℓ
  have hTLeExp : ((Compat ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact derivative_order_le_exp hL
  have hKLeT : (k : ℝ) ≤ Compat ℓ := by exact_mod_cast hk.le
  have hKNonneg : (0 : ℝ) ≤ k := by positivity
  have hFactorialLeExp : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ hKNonneg (hKLeT.trans hTLeExp) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(rho2 ℓ + ℓ)) ^ k = Real.exp (-(k * (rho2 ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ) + 160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ) + 160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ) *
        Real.exp (k * (rho2 ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ) + 160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ) *
        Real.exp (k * (rho2 ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (rho2 ℓ + 2 * ℓ) - 14 / 10 * rho2 ℓ * Compat ℓ +
          160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(rho2 ℓ * Compat ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ rho2 ℓ + 2 * ℓ := by unfold rho2; positivity
        have h1 : (k : ℝ) * (rho2 ℓ + 2 * ℓ) ≤ Compat ℓ * (rho2 ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right hKLeT hρ
        simp only [rho2, CyclicIsogenyBounds.PeriodMethod.A.lambdaVar] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have hOneLeL9 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ hOneLeL9 (by norm_num)
        have hFortyMulPowLe : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : PeriodData l)

theorem hNLe7 {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : Assumptions Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (lattice_index_ne_zero Λ)
  have hLogBound47 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ affineHeight2 l1 := CyclicIsogenyBounds.PeriodMethod.HeightReduction.affineHeight_nonneg l1
  have hOneLeFinrank : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : projective_height_properties l1 Λ.N = 3 * affineHeight2 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have hLogSixNLe : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have hSixNLeExp : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact hLogSixNLe
  linarith

end Main

section Proof

theorem inverse_period_vector_norm_le {l : ℂ} (Λ : PeriodData l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.periodVector i‖⁻¹ ≤ E := by
  have r1 := Λ.assemble_reconstruction_input.2.2
  have r2 := Λ.latticeRelation.2.2
  have a1 := first_period_ne_zero Λ.L1
  have b1 := first_period_ne_zero Λ.L2
  have hFirstPeriodNormLe : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have hSecondPeriodNormLe : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 b1)] at r2; linarith
  fin_cases i
  · simpa [PeriodData.periodVector] using h1
  · simp only [PeriodData.periodVector]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) hFirstPeriodNormLe).trans h1
  · simpa [PeriodData.periodVector] using h2
  · simp only [PeriodData.periodVector]
    simpa using (inv_anti₀ (norm_pos_iff.2 b1) hSecondPeriodNormLe).trans h2

theorem graph_direction_norm_le {l : ℂ} (Λ : PeriodData l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [PeriodData.hWidthBound, PeriodData.periodVector3, PeriodData.periodGraphMatrix] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [PeriodData.hWidthBound, PeriodData.periodVector3, PeriodData.periodGraphMatrix] using key _ _ (hB 1 0) (hB 1 1)
  · simp [PeriodData.hWidthBound, PeriodData.periodVector3, PeriodData.periodGraphMatrix]; nlinarith
  · simp [PeriodData.hWidthBound, PeriodData.periodVector3, PeriodData.periodGraphMatrix]; nlinarith

theorem exp_neg_le_sine_product_lower (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have hLogBound47 : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ := by unfold CyclicIsogenyBounds.PeriodMethod.A.lambdaVar; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem half_period_directional_estimate (hInvPeriod : InverseFirstPeriodBounds) (h2f : PeriodRatioBounds) (h2g : PeriodMatrixEntryBound) (hSineLower : SineProductLowerBoundNearHalf) (hAuxFactor : AuxiliaryFunctionFactorization) : BidiscToDirectionalDerivativeBound := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hFCondition hImLe5 a ha k hk
  have hEllLarge := H.hEllLarge
  have hOneLeEll : 1 ≤ ℓ := le_trans (by norm_num) hEllLarge
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hEllLarge
  have hEllPos : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, hSecondEstimate⟩ := hInvPeriod l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have hLatticeBound := hNLe7 Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (lattice_index_ne_zero Λ)
  have hALeT : (a : ℝ) ≤ Compat ℓ := by exact_mod_cast ha
  have hT := cast_derivative_order_eq ℓ
  have hTNonneg : (0 : ℝ) ≤ Compat ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have hOneLeProduct : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + Compat ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, hREqExp⟩ : ∃ R : ℝ, R = Real.exp (-(rho2 ℓ + ℓ)) := ⟨_, rfl⟩
  have hRPos : 0 < R := by rw [hREqExp]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have hEPos : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 hSecondEstimate
  obtain ⟨kBound, hKBound⟩ : ∃ kBound : ℝ, kBound = 2 * Λ.N * ℓ * (1 + Compat ℓ + ℓ) * E := ⟨_, rfl⟩
  have hExpBound15 : 4 * ℓ * kBound ≤ Real.exp ℓ := by
    rw [hKBound, hT, hE]; exact direction_scale_growth_le_exp hℓ hLatticeBound (by linarith)
  have hELeK : E ≤ kBound := by rw [hKBound]; exact le_mul_of_one_le_left hEPos.le hOneLeProduct
  have hRadiusPos : 0 < taggedConsistencyRows ℓ := Real.exp_pos _
  have hrr1 : taggedConsistencyRows ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold rho2; nlinarith)
  have hInvFourEllLeOne : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * kBound ≤ 1 / (4 * ℓ) * taggedConsistencyRows ℓ := by
    have hR' : R = taggedConsistencyRows ℓ * Real.exp (-ℓ) := by
      rw [hREqExp, taggedConsistencyRows, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * kBound ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * kBound * (4 * ℓ) = (4 * ℓ * kBound) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ hExpBound15 (Real.exp_pos _).le
    rw [hR']
    calc taggedConsistencyRows ℓ * Real.exp (-ℓ) * kBound = taggedConsistencyRows ℓ * (Real.exp (-ℓ) * kBound) := by ring
      _ ≤ taggedConsistencyRows ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * taggedConsistencyRows ℓ := by ring
  have hRKLeRows : R * kBound ≤ taggedConsistencyRows ℓ := hRK.trans (mul_le_of_le_one_left hRadiusPos.le hInvFourEllLeOne)
  have hRKLeInv : R * kBound ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨expFactor, hExpFactor⟩ : ∃ expFactor : ℝ,
      expFactor = Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ) + 160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ) :=
    ⟨_, rfl⟩
  have hEtaPos : 0 < etaOfScale Λ ℓ := by
    unfold etaOfScale
    have := norm_pos_iff.2 (first_period_ne_zero Λ.L2)
    positivity
  have hη : (etaOfScale Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast hEtaPos.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ latticeAvoidingParameters Λ (fun i => Λ.periodVector i / 2) (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) ∧
      ‖MvPolynomial.eval (Λ.energy fun i => Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i)
        (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ expFactor := by
    intro w hw
    have hWEstimate := scaled_argument_eq_half_period_line Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (etaOfScale Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at hWEstimate
    have hzt : ∀ i, ‖seq2 Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have hIndexData := period_vector_ne_zero Λ i
      have hsub : seq2 Λ ℓ i t s - 1 / 2 = w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i / Λ.periodVector i := by
        have := hWEstimate i
        rw [eq_div_iff hIndexData]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := graph_direction_norm_le Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := inverse_period_vector_norm_le Λ E he1 hSecondEstimate i
      calc ‖w‖ * ‖(Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i‖ * ‖Λ.periodVector i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) hRPos.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * kBound := by
          have h3 : 1 + (a : ℝ) ≤ 1 + Compat ℓ + ℓ := by linarith
          rw [hKBound]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hEPos.le) hRPos.le
        _ ≤ 1 / (4 * ℓ) := hRKLeInv
    have hNormTLe : ‖t‖ ≤ taggedConsistencyRows ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw hSecondEstimate (by positivity) hRPos.le
        _ ≤ R * kBound := by gcongr
        _ ≤ taggedConsistencyRows ℓ := hRKLeRows
    have hNormSLe : ‖s‖ ≤ taggedConsistencyRows ℓ := by
      have hNormEta : ‖(etaOfScale Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hEtaPos.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ Compat ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ Compat ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (first_period_ne_zero Λ.L2)
      have hTwoNEllPos : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, hNormEta]; field_simp
        _ ≤ R * (Compat ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (Compat ℓ + ℓ) * E) := by ring
        _ ≤ R * kBound := by
          have h3 : (Compat ℓ : ℝ) + ℓ ≤ 1 + Compat ℓ + ℓ := by linarith
          rw [hKBound]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hEPos.le) hRPos.le
        _ ≤ taggedConsistencyRows ℓ := hRKLeRows
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ)) ≤
        ‖sineProduct Λ ℓ i (seq2 Λ ℓ i t s)‖ :=
      fun i => (exp_neg_le_sine_product_lower ℓ hOneLeEll).trans (hSineLower l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.periodVector i * seq2 Λ ℓ i t s ∉ (Λ.matrixBlock i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ + 2 := by
        have : 0 ≤ CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ := by unfold CyclicIsogenyBounds.PeriodMethod.A.lambdaVar; positivity
        linarith
      have hMapAux4 : |(seq2 Λ ℓ i t s).im| ≤ CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ + 2 := by
        have e1 : (seq2 Λ ℓ i t s - 1 / 2).im = (seq2 Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (seq2 Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := sine_product_zero_in_closed_strip Λ ℓ i _ hMapAux4 hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [latticeAvoidingParameters, Set.mem_ofPred_eq]
      intro i
      rw [← hWEstimate i]
      exact hoff i
    · have heq := hAuxFactor l Λ ℓ F t s hFCondition hoff
      have hG : MvPolynomial.eval (Λ.energy fun i => Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i)
            (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.energy fun i => Λ.periodVector i * seq2 Λ ℓ i t s)
            (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i) =
            fun i => Λ.periodVector i * seq2 Λ ℓ i t s := funext fun i => (hWEstimate i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ)) ≤
          ‖∏ i, sineProduct Λ ℓ i (seq2 Λ ℓ i t s) ^ (2 * leftKer ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ)) ^ (2 * leftKer ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖sineProduct Λ ℓ i (seq2 Λ ℓ i t s)‖ ^ (2 * leftKer ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have hProductBound := hImLe5 t s hNormTLe hNormSLe
      rw [heq, norm_mul] at hProductBound
      have hPPos := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ)) /
              ‖∏ i, sineProduct Λ ℓ i (seq2 Λ ℓ i t s) ^ (2 * leftKer ℓ)‖ := by
            rw [le_div_iff₀ hPPos]; linarith
        _ ≤ Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * CyclicIsogenyBounds.PeriodMethod.A.lambdaVar ℓ * leftKer ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = expFactor := by rw [hExpFactor, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ latticeAvoidingParameters Λ (fun i => Λ.periodVector i / 2) (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.energy fun i => Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i)
      (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hRPos.ne']
    exact (differentiable_on_uniformized_line Λ (fun i => Λ.periodVector i / 2) (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.energy fun i => Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i)
      (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ expFactor :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have hIteratedDerivBound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hRPos hdc hC
  have hDerivEq : indicatorWeight Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.energy fun i => Λ.periodVector i / 2 + w * (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) i)
      (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [iteratedDeriv_eval_line Λ (fun i => Λ.periodVector i / 2) (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3) _ k 0
      (hsub (Metric.mem_closedBall_self hRPos.le))]
    simp [indicatorWeight, PeriodData.halfPeriodWeierstrassValues]
  rw [hDerivEq]
  refine hIteratedDerivBound.trans ?_
  rw [hExpFactor, hREqExp]
  exact factorial_exp_ratio_le ℓ k hEllLarge hk

end Proof

end

end CyclicIsogenyBounds.PeriodMethod.HalfPeriodDirectionalEstimates
