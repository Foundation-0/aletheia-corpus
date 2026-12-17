/- Reading edition
Bounds two indexed quantities by the initial chain size and controls a weighted logarithm
of the product of gluing parameters by T²⁰.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ScalingConsequences
open ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem chain_weighted_log_product_le_pow {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c) {M : ℕ} {T d : ℝ} (hHundredLeT : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.topModulus ≤ G.B₀) (hLogBound28 : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤ T ^ 20 := by
  have hOneLeT : 1 ≤ T := by linarith
  have hBaseLeM : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.topModulus ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [ChainGluingData.S, ChainGluingData.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.b0_pos G.hQZeroPowDvdBZero).trans hBaseLeM
    have h3 : G.topModulus ≤ M := hQR.trans hBaseLeM
    calc G.S * G.u * G.B₀ * G.topModulus = (G.S * G.B₀) * G.u * G.topModulus := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.topModulus :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.b0_pos)
      (Nat.pos_of_ne_zero (NeZero.ne G.topModulus))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have hDMulLogLe := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [hLogBound28]
  have hNAddTwoLeTwoT : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, hHundredLeT]
  have hDMulLogNonneg : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul hNAddTwoLeTwoT (hDMulLogLe.trans h7) hDMulLogNonneg (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)

theorem chain_aux_size_le_initial_size {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.stepModulus k ≤ G.M 0 := by
  simp only [ChainGluingData.stepModulus, ChainGluingData.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem chain_size_le_initial_size {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [ChainGluingData.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end ZeroEstimates.Field.Quantitative2.ScalingConsequences
