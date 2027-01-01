import Erdos1183.TreeDefect

/-! Polynomial single-window prices, addition of interval budgets,
and the fixed-phase word selection principle. -/

namespace Erdos1183.Tree.Defect
open Finset
open scoped Classical BigOperators

variable {Ω Θ α : Type*} [Fintype Ω] [Fintype Θ]
    [PartialOrder α] [Fintype α] [DecidableEq α]
    {N x n k : ℕ} {C D : ℝ} {μ : Law Ω}
    {P : Node α} {wt : α → ℕ} {A : Set Ω} {ω : Ω}
    {ν : Law Θ} {law : Θ → Law Ω} {f g : Θ → Ω → ℕ → ℕ → ℝ}

noncomputable def penalty (n k : ℕ) (A : Set Ω) (ω : Ω) :=
  (n:ℝ)^(k+2) * Law.ind A ω

omit [Fintype Ω] in
theorem penalty_nn (n k : ℕ) (A : Set Ω) (ω : Ω) : 0 ≤ penalty n k A ω :=
  mul_nonneg (by positivity) (Law.ind_nn _ _)

theorem penalty_cost (hn : 0 < n) (h : μ.P A * n^(k+4) ≤ C) :
    μ.E (penalty n k A) * ((n:ℝ)*(n+1:ℕ)) ≤ 2*C := by
  unfold penalty; rw [μ.E_mul]
  change ((n:ℝ)^(k+2) * μ.P A) * _ ≤ _
  have h₁ : ((n+1:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  have h₂ := μ.P_nn A
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

omit [Fintype Ω] in
theorem penalty_pays (hn : P.copies ≤ n) (hs : P.score ≤ n^k) (hw : ω ∈ A) :
    (P.copies:ℝ)^2 * P.score ≤ penalty n k A ω := by
  rw [penalty,Law.ind_of_mem hw,mul_one,pow_add,mul_comm ((n:ℝ)^k)]
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hs

theorem Budget.plus (hf : Budget ν law f N C) (hg : Budget ν law g N D) :
    Budget ν law (fun θ ω x n => f θ ω x n + g θ ω x n) N (C+D) := by
  intro x hx n hn hN
  simp_rw [Law.E_add]
  rw [add_mul]
  exact add_le_add (hf x hx n hn hN) (hg x hx n hn hN)

theorem Budget.of_fixed
    (h : ∀ θ x, x ≤ N → ∀ n, 0 < n → n ≤ N+1 →
      (law θ).E (fun ω => f θ ω x n) * ((n:ℝ)*(n+1:ℕ)) ≤ C) : Budget ν law f N C := by
  intro x hx n hn hN
  rw [mul_comm,← ν.E_mul]
  exact (ν.E_mono (g := fun _ => C) (fun θ => (mul_comm _ _).le.trans
    (h θ x hx n hn hN))).trans (Law.E_const _ _).le

theorem Budget.penalties {bad : Θ → ℕ → ℕ → Set Ω}
    (h : ∀ θ x, x ≤ N → ∀ n, 0 < n → n ≤ N+1 →
      (law θ).P (bad θ x n) * n^(k+4) ≤ C) :
    Budget ν law (fun θ ω x n => penalty n k (bad θ x n) ω) N (2*C) :=
  of_fixed (fun θ x hx n hn hN => penalty_cost hn (h θ x hx n hn hN))

end Erdos1183.Tree.Defect

