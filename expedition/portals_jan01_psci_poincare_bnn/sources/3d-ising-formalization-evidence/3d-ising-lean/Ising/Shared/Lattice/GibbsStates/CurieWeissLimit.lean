import Ising.Shared.Foundations.Prelude

/-!
# The Curie–Weiss pressure as a variational formula

For `β > 0`, `N⁻¹ log Σ_S exp(β (N - 2|S|)² / (2N))` converges to
`log 2 + sup_μ (log cosh μ - μ² / (2β))`.  We prove this in the form needed later: if the
supremum is attained at `l`, the Curie–Weiss pressure is `log 2 + log cosh l - l² / (2β)`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The Curie–Weiss pressure `lim_N N⁻¹ log Σ_σ exp(β (Σ_i σ_i)² / (2N))`; a configuration of
`N` spins is given by its set `S` of minus spins, with `Σ_i σ_i = N - 2|S|`. -/
def curieWeissPressure (β : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦
    Real.log (∑ S ∈ (Finset.range N).powerset,
      Real.exp (β * ((N : ℝ) - 2 * S.card) ^ 2 / (2 * N))) / N

/-- At `β = 0` the Curie–Weiss pressure is `log 2`. -/
theorem curieWeissPressure_zero : curieWeissPressure 0 = Real.log 2 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  simp only [zero_mul, zero_div, Real.exp_zero, Finset.sum_const, Finset.card_powerset,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  field_simp

/-- Binomial theorem in the form `∑_k C(N,k) exp(λ (N - 2k)) = (2 cosh λ)^N`. -/
theorem sum_choose_exp_eq_two_cosh_pow (lam : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * Real.exp (lam * ((N : ℝ) - 2 * k)) =
      (2 * Real.cosh lam) ^ N := by
  rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, add_comm (Real.exp lam), add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_sub hk', mul_comm]
  congr 2
  ring

/-- The Curie–Weiss partition function, grouped by the number `k` of minus spins. -/
theorem sum_powerset_exp_eq_sum_choose (β : ℝ) (N : ℕ) :
    ∑ S ∈ (Finset.range N).powerset, Real.exp (β * ((N : ℝ) - 2 * S.card) ^ 2 / (2 * N)) =
      ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * Real.exp (β * ((N : ℝ) - 2 * k) ^ 2 / (2 * N)) := by
  refine (Finset.sum_powerset_apply_card
    (fun k : ℕ ↦ Real.exp (β * ((N : ℝ) - 2 * k) ^ 2 / (2 * N)))).trans ?_
  simp only [Finset.card_range, nsmul_eq_mul]

/-- `(2 cosh λ)^N exp(-N λ² / (2β)) = exp(N (log 2 + log cosh λ - λ² / (2β)))`. -/
theorem two_cosh_pow_mul_exp_eq (β lam : ℝ) (N : ℕ) :
    (2 * Real.cosh lam) ^ N * Real.exp (-(N * lam ^ 2 / (2 * β))) =
      Real.exp (N * (Real.log 2 + (Real.log (Real.cosh lam) - lam ^ 2 / (2 * β)))) := by
  have hc : 0 < 2 * Real.cosh lam := by positivity
  have h : (2 * Real.cosh lam) ^ N = Real.exp (N * Real.log (2 * Real.cosh lam)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hc]
  rw [h, ← Real.exp_add, Real.log_mul two_ne_zero (Real.cosh_pos lam).ne']
  congr 1
  ring

/-- Lower bound for the Curie–Weiss partition function, from `β s²/(2N) ≥ l s - N l²/(2β)`. -/
theorem exp_le_sum_powerset_exp (β : ℝ) (hβ : 0 < β) (l : ℝ) (N : ℕ) (hN : 0 < N) :
    Real.exp (N * (Real.log 2 + (Real.log (Real.cosh l) - l ^ 2 / (2 * β)))) ≤
      ∑ S ∈ (Finset.range N).powerset,
        Real.exp (β * ((N : ℝ) - 2 * S.card) ^ 2 / (2 * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← two_cosh_pow_mul_exp_eq, ← sum_choose_exp_eq_two_cosh_pow, Finset.sum_mul,
    sum_powerset_exp_eq_sum_choose]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  rw [← sub_nonneg]
  have h : β * ((N : ℝ) - 2 * k) ^ 2 / (2 * N) -
      (l * ((N : ℝ) - 2 * k) + -(N * l ^ 2 / (2 * β))) =
      (β * ((N : ℝ) - 2 * k) - N * l) ^ 2 / (2 * N * β) := by
    field_simp
    ring
  rw [h]
  positivity

/-- Upper bound `Z_N ≤ (N + 1) exp(N (log 2 + M))` when `M` is the maximum. -/
theorem sum_powerset_exp_le (β : ℝ) (hβ : 0 < β) (l : ℝ)
    (hmax : ∀ μ : ℝ, Real.log (Real.cosh μ) - μ ^ 2 / (2 * β) ≤
      Real.log (Real.cosh l) - l ^ 2 / (2 * β)) (N : ℕ) (hN : 0 < N) :
    ∑ S ∈ (Finset.range N).powerset, Real.exp (β * ((N : ℝ) - 2 * S.card) ^ 2 / (2 * N)) ≤
      (N + 1) * Real.exp (N * (Real.log 2 + (Real.log (Real.cosh l) - l ^ 2 / (2 * β)))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_powerset_exp_eq_sum_choose]
  have hcard : ((N : ℝ) + 1) = ((Finset.range (N + 1)).card : ℝ) := by simp
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  set s : ℝ := (N : ℝ) - 2 * k with hs
  set lam : ℝ := β * s / N with hlam
  have hid : β * s ^ 2 / (2 * N) = lam * s + -(N * lam ^ 2 / (2 * β)) := by
    rw [hlam]
    field_simp
    ring
  have hterm : (N.choose k : ℝ) * Real.exp (lam * s) ≤ (2 * Real.cosh lam) ^ N := by
    rw [← sum_choose_exp_eq_two_cosh_pow]
    exact Finset.single_le_sum
      (f := fun j ↦ (N.choose j : ℝ) * Real.exp (lam * ((N : ℝ) - 2 * j)))
      (fun j _ ↦ by positivity) hk
  calc (N.choose k : ℝ) * Real.exp (β * s ^ 2 / (2 * N))
      = (N.choose k : ℝ) * Real.exp (lam * s) * Real.exp (-(N * lam ^ 2 / (2 * β))) := by
        rw [hid, Real.exp_add, mul_assoc]
    _ ≤ (2 * Real.cosh lam) ^ N * Real.exp (-(N * lam ^ 2 / (2 * β))) :=
        mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
    _ = Real.exp (N * (Real.log 2 + (Real.log (Real.cosh lam) - lam ^ 2 / (2 * β)))) :=
        two_cosh_pow_mul_exp_eq β lam N
    _ ≤ _ := Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left ((add_le_add_iff_left _).mpr (hmax lam)) hN'.le

/-- Variational formula: if `μ ↦ log cosh μ - μ² / (2β)` attains its maximum at `l`, the
Curie–Weiss pressure at `β > 0` is `log 2` plus that maximum. -/
theorem curieWeissPressure_eq_of_isMax (β : ℝ) (hβ : 0 < β) (l : ℝ)
    (hmax : ∀ μ : ℝ, Real.log (Real.cosh μ) - μ ^ 2 / (2 * β) ≤
      Real.log (Real.cosh l) - l ^ 2 / (2 * β)) :
    curieWeissPressure β = Real.log 2 + (Real.log (Real.cosh l) - l ^ 2 / (2 * β)) := by
  refine Tendsto.limUnder_eq ?_
  have hlog : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / N) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine h.congr fun N ↦ ?_
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hlog) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN']
    have h := exp_le_sum_powerset_exp β hβ l N hN
    calc (Real.log 2 + (Real.log (Real.cosh l) - l ^ 2 / (2 * β))) * N
        = Real.log (Real.exp
            (N * (Real.log 2 + (Real.log (Real.cosh l) - l ^ 2 / (2 * β))))) := by
          rw [Real.log_exp, mul_comm]
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) h
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN']
    have h := sum_powerset_exp_le β hβ l hmax N hN
    have hpos := (Real.exp_pos _).trans_le (exp_le_sum_powerset_exp β hβ l N hN)
    refine (Real.log_le_log hpos h).trans_eq ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    field_simp
    ring

end

end Ising3D
