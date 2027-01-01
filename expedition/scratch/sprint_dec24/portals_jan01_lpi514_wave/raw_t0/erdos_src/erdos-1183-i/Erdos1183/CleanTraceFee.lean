import Erdos1183.CleanReadTrace

/-!
Pruning costs are charged multiplicatively at all intervening gates.
The upper bound includes their cost even for unread table columns.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {α τ β : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]
  {M : Machine α τ κ U} {L : List Slot} {base μ ρ : Law (Store α κ U)}
  {π : List Slot → Store α κ U → β} {v : Slot → ℕ} {c : ℝ} {g : Slot}

def payment (M : Machine α τ κ U) (v : Slot → ℕ) (g : Slot) :=
  M.cost g * v g + 2 * ∑ k, M.fee g k

theorem cap.nn (h : M.cap μ g) (ho : M.ok g) : 0 ≤ ∑ k, M.fee g k := by
  apply sum_nonneg
  intro k _
  exact (μ.P_nn _).trans ((h k).tail (div_pos ho.1 (by norm_num)))

theorem cap.paid (h : M.cap μ g) (ho : M.ok g) (v : Slot → ℕ)
    (hu : ∑ k, M.fee g k ≤ 1/2) :
    M.factor g (v g) ≤ Real.exp (M.payment v g) := by
  let r := ∑ k, M.fee g k
  have hr : 0 ≤ r := h.nn ho
  have hs : r ≤ 1/2 := hu
  have hp : 0 < 1-r := sub_pos.mpr ho.2.2.2
  have he : 1 ≤ Real.exp (2*r) * (1-r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp.le)
    nlinarith only [mul_le_mul_of_nonneg_right hs hr]
  rw [factor,payment,Real.exp_add,div_le_iff₀ hp,mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le he

theorem Trace.fee (tr : M.Trace base L μ) (v : Slot → ℕ)
    (hu : ∀ g ∈ L, ∑ k, M.fee g k ≤ 1/2) :
    M.bill v L ≤ Real.exp (L.map (M.payment v)).sum := by
  induction tr with
  | start => simp [bill]
  | @next P g μ ν tr hg hok hc hd ih =>
    have h := ih (fun a ha => hu a (List.mem_append_left _ ha))
    have he := hc.paid hok v (hu _ (by simp))
    have hn : 0 ≤ M.factor g (v g) := div_nonneg (Real.exp_pos _).le
      (sub_pos.mpr hok.2.2.2).le
    have hb : M.bill v (P ++ [g]) = M.bill v P * M.factor g (v g) := by simp [bill]
    rw [hb,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Real.exp_add]
    exact mul_le_mul h he hn (Real.exp_pos _).le

theorem Trace.upper (tr : M.Trace base L μ) (hr : Closure π v L)
    (hd : Dominates base ρ Set.univ (π []) c) (hc : 0 ≤ c)
    (hu : ∀ g ∈ L, ∑ k, M.fee g k ≤ 1/2) :
    Dominates μ (M.reference ρ L) Set.univ (π L)
      (Real.exp (L.map (M.payment v)).sum * c) :=
  (tr.dominates hr hd).bound (mul_le_mul_of_nonneg_right (tr.fee v hu) hc)

end
end Erdos1183.Near.Schedule.Machine
