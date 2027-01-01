import Erdos1183.TreePieceBill

/-! Fixed-clock defect bills. Use an arbitrary variable rate when
several strengths of structural bounds are needed. -/

namespace Erdos1183.Tree.Pieces
open Finset Defect Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    {μ : Law Ω} {ν : Law Θ} {law : Θ → Law Ω}
    {w : Ω → ℕ → Bool} {word : Θ → Ω → ℕ → Bool} {ω : Ω}
    {b : Bool} {x n k B N L : ℕ} {D : ℕ → ℕ} {bad : ℕ → Finset ℕ → Prop}

def failure (bad : ℕ → Finset ℕ → Prop) (N L : ℕ) (w : Ω → ℕ → Bool)
    (b : Bool) (x n k : ℕ) :=
  {ω | L ≤ n ∧ x+n ≤ N+1 ∧ Packed (bad n) (colour (w ω) b x n) k}

def total (bad : ℕ → Finset ℕ → Prop) (N L : ℕ) (D : ℕ → ℕ) (w : Ω → ℕ → Bool)
    (b : Bool) (ω : Ω) (x n : ℕ) :=
  ∑ j ∈ range n, penalty n (rate (D n)*(j+1)) (failure bad N L w b x n (j+1)) ω

def account (bad : ℕ → Finset ℕ → Prop) (N L : ℕ) (D : ℕ → ℕ) (w : Ω → ℕ → Bool)
    (ω : Ω) (x n : ℕ) :=
  total bad N L D w false ω x n + total bad N L D w true ω x n

def Priced (bad : ℕ → Finset ℕ → Prop) (N L : ℕ) (D : ℕ → ℕ)
    (w : Ω → ℕ → Bool) (μ : Law Ω) :=
  ∀ n, L ≤ n → ∀ x, x+n ≤ N+1 → ∀ b k, 0 < k → k ≤ n →
    μ.P {ω | Packed (bad n) (colour (w ω) b x n) k} * n^(rate (D n)*k+5) ≤ 1

omit [Fintype Ω] in
theorem total_nn (bad : ℕ → Finset ℕ → Prop) (N L : ℕ) (D : ℕ → ℕ) (w : Ω → ℕ → Bool)
    (b : Bool) (ω : Ω) (x n : ℕ) : 0 ≤ total bad N L D w b ω x n :=
  sum_nonneg fun _ _ => penalty_nn ..

omit [Fintype Ω] in
theorem account_nn (bad : ℕ → Finset ℕ → Prop) (N L : ℕ) (D : ℕ → ℕ) (w : Ω → ℕ → Bool)
    (ω : Ω) (x n : ℕ) : 0 ≤ account bad N L D w ω x n :=
  add_nonneg (total_nn ..) (total_nn ..)


omit [Fintype Ω] in
theorem amount_le (hL : L ≤ n) (hx : x+n ≤ N+1)
    (h : Packed (bad n) (colour (w ω) b x n) k) (hk : 0 < k) (hk' : k ≤ n) (D : ℕ → ℕ) :
    (amount n (D n) k:ℝ) ≤ account bad N L D w ω x n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hw : ω ∈ failure bad N L w b x n (j+1) := ⟨hL,hx,h⟩
  have hh : (amount n (D n) (j+1):ℝ) ≤ total bad N L D w b ω x n := by
    refine le_trans ?_ (single_le_sum (f := fun i => penalty n (rate (D n)*(i+1))
      (failure bad N L w b x n (i+1)) ω) (fun _ _ => penalty_nn ..)
      (mem_range.mpr (by omega : j < n)))
    rw [penalty,Law.ind_of_mem hw,mul_one,amount,Nat.cast_pow]
  cases b
  · exact hh.trans (le_add_of_nonneg_right (total_nn ..))
  exact hh.trans (le_add_of_nonneg_left (total_nn ..))


theorem Priced.failure_bound (h : Priced bad N L D w μ) (hk : 0 < k) (hk' : k ≤ n)
    (x : ℕ) (b : Bool) :
    μ.P (failure bad N L w b x n k) * n^(rate (D n)*k+5) ≤ 1 := by
  by_cases he : L ≤ n ∧ x+n ≤ N+1
  · refine le_trans ?_ (h n he.1 x he.2 b _ hk hk')
    exact mul_le_mul_of_nonneg_right (μ.P_mono fun _ hh => hh.2.2) (by positivity)
  have he' : failure bad N L w b x n k = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hh => he ⟨hh.1,hh.2.1⟩)
  simp [he',Law.P,Law.E,Law.ind,Law.cut]

theorem Priced.mean (h : Priced bad N L D w μ) (hn : 0 < n) (b : Bool) (x : ℕ) :
    μ.E (fun ω => total bad N L D w b ω x n) * ((n:ℝ)*(n+1:ℕ)) ≤ 2 := by
  unfold total
  rw [μ.E_sum (range n) (fun j => penalty n (rate (D n)*(j+1))
    (failure bad N L w b x n (j+1))),sum_mul]
  have hc : 0 < (n:ℝ) := by positivity
  refine (sum_le_card_nsmul _ _ (2*(1/(n:ℝ))) ?_).trans ?_
  · intro j hj
    obtain hj := mem_range.mp hj
    apply penalty_cost hn
    exact (le_div_iff₀ hc).mpr (by
      rw [mul_assoc,← pow_succ]
      exact h.failure_bound (Nat.succ_pos _) hj _ _)
  rw [card_range,nsmul_eq_mul]
  field_simp
  exact le_rfl

theorem budget (h : ∀ θ, Priced bad N L D (word θ) (law θ)) :
    Budget ν law (fun θ => account bad N L D (word θ)) N 4 := by
  have hh (b : Bool) : Budget ν law (fun θ => total bad N L D (word θ) b) N 2 :=
    Budget.of_fixed fun θ x _ n hn _ => (h θ).mean hn b x
  rw [show (4:ℝ) = 2+2 by norm_num]
  exact (hh false).plus (hh true)

end
end Erdos1183.Tree.Pieces


