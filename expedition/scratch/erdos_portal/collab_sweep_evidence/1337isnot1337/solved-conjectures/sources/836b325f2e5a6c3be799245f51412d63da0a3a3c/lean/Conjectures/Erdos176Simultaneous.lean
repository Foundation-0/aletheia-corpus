import Conjectures.Erdos176Length

/-!
# Erdős 176 with one signing of the integers

The coloring is independent of the starting point, the positive step
and the length. The lower bound on the length depends only on ε.
The exponent is c m √(m / log m), the same scale as the fixed-length
theorem. This strengthens the negative answer at every positive
interior proportion.
-/

namespace E176
open Finset Filter Real Level
noncomputable section

private theorem constants {ε : ℝ} (he : 0 < ε) :
    ∃ M J : ℕ, 16 ≤ M ∧ M ≤ J ∧ ε/2 + 3/M ≤ ε ∧
      500000000 ≤ (ε/2)^2/16 * M ∧
      4 * exp (-(J:ℝ)) ≤ 1 - 1/exp ((ε/2)^2/8) := by
  let η := ε/2
  obtain ⟨M,hM⟩ := exists_nat_gt (max (16:ℝ) (max (3/η) (500000000/(η^2/16))))
  have h₁ := (max_lt_iff.mp hM).1
  have hm : 16 ≤ M := by exact_mod_cast h₁.le
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp (max_lt_iff.mp hM).2
  have hη : 0 < η := half_pos he
  have hmp : (0:ℝ) < M := by linarith
  have h₄ : 3/(M:ℝ) ≤ η := by
    rw [div_le_iff₀ hmp,mul_comm]
    exact (div_lt_iff₀ hη).mp h₂ |>.le
  have h₅ : 1 < exp (η^2/8) := one_lt_exp_iff.mpr (by positivity)
  have hg : 0 < 1 - 1/exp (η^2/8) :=
    sub_pos.mpr ((div_lt_one (exp_pos _)).mpr h₅)
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (M:ℝ) (4/(1-1/exp (η^2/8))))
  obtain ⟨hj,hk⟩ := max_lt_iff.mp hJ
  refine ⟨M,J,hm,by exact_mod_cast hj.le,by unfold η at h₄; linarith,
    ?_,?_⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < η^2/16)).mp h₃).le
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
  refine ((div_lt_iff₀ hg).mp hk).le.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (J:ℝ)]) hg.le

/-- Simultaneous version of the proportional discrepancy bound. -/
theorem simultaneous (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) ∧
      ∀ᶠ m : ℕ in atTop, ∀ (a : ℤ) (d : ℕ), 0 < d →
        (d:ℝ) ≤ exp (c*m*Real.sqrt ((m:ℝ)/log m)) →
        |∑ j : Fin m, X (a + (j.val:ℤ)*d)| < ε*m := by
  obtain ⟨M,J,hM,hJ,hε,h₁,h₂⟩ := constants he
  let F := family hM hJ
  have hp : 0 < M := by omega
  obtain ⟨X,hX,good⟩ := F.assign (half_pos he) h₂
    (fun i => (numeric hM hJ h₁ i).1) (fun i => (numeric hM hJ h₁ i).2)
  refine ⟨rate M,by unfold rate; positivity,X,hX,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (M * b M J)] with m hm hm₀
  intro a d hd hs
  obtain ⟨i,hi⟩ := band hM hJ hd
  have hl := enough hM hJ hm hm₀ hi hs
  exact lt_of_lt_of_le (F.long_sum hp (half_pos he) hX (fun a => good i a d hi) hi
    (extra hM hJ i) a m hl) (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

end
end E176
