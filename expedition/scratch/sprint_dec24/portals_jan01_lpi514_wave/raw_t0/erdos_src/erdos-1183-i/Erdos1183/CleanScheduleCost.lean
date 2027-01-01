import Erdos1183.CleanReport

/-!
An elementary comparison cost for an arbitrary prefix of ordinary
gates. Its length is quadratic in the current gate height, without
reference to the final horizon or the number of live rows.
-/
namespace Erdos1183.Near.Schedule.Round
open Finset Law
open scoped Classical
noncomputable section

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} {r : Round α τ κ}
  {P S : List Slot} {g : Slot}

theorem prefix_length (he : r.slots = P ++ g::S) : P.length ≤ (g.1+2)^2 := by
  have ho := prefix_order he
  have hn : P.Nodup := ho.imp (fun h => Before.ne h)
  have hm : P.toFinset ⊆ range (g.1+2) ×ˢ range (g.1+2) := by
    have hp : r.slots.Pairwise Before := program_order _ _
    rw [he] at hp
    intro d hd
    have hi := List.mem_toFinset.mp hd
    have hv := (List.pairwise_append.mp hp).2.2 _ hi g List.mem_cons_self
    have hs : d ∈ r.slots := he ▸ List.mem_append_left _ hi
    have ht : d.1 ≤ g.1 := hv.elim (fun h => h.le) (fun h => h.1.le)
    have hl : d.2 ≤ group d.1 := (mem_program.mp hs).2.2
    refine mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr ?_⟩
    by_cases h : d.1 = 0
    · rw [h,show group 0 = 1 from rfl] at hl; omega
    exact lt_of_le_of_lt ((hl.trans (group_le (Nat.pos_of_ne_zero h))).trans ht) (by omega)
  simpa only [List.toFinset_card_of_nodup hn,card_product,card_range,sq]
    using card_le_card hm

theorem map_price (f : Slot → ℝ) (u : ℝ) (h : ∀ d ∈ P, f d ≤ u) :
    (P.map f).sum ≤ P.length*u := by
  induction P with
  | nil => simp
  | cons g P ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ u]
    exact add_le_add (h _ List.mem_cons_self) (ih fun d hd => h _ (List.mem_cons_of_mem _ hd))

namespace Atlas

def overhead (t n : ℕ) : ℝ := ((t:ℝ)+2)^2 * (n+1)

variable [∀ t h, Fintype (κ t h)]

def light (r : Round α τ κ) : Prop :=
  ∀ g ∈ r.slots, r.cost g * (4*2^(r.start+r.count)) ≤ 1

theorem cost_le (he : r.slots = P ++ g::S) (hl : r.limits) (hs : light r)
    (n : ℕ) : cost r P g.1 n ≤ overhead g.1 n := by
  have hu : g.1 ≤ r.start+r.count := (position he).2.2.1.le
  refine (map_price _ ((n:ℝ)+1) ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · intro d hd
    have hh : d ∈ r.slots := he ▸ List.mem_append_left _ hd
    have hp := (hl d hh).1
    have hv : r.cost d * (4*2^g.1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hu) (by norm_num))
        hp.le).trans (hs d hh)
    change r.cost d * ((n*(4*2^g.1):ℕ):ℝ) + 2 * ∑ k, r.fee d k ≤ _
    push_cast
    refine add_le_add ?_ (by linarith only [(hl d hh).2.2.2])
    rw [← mul_assoc,mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hv
  exact_mod_cast prefix_length he

end Atlas
end
end Erdos1183.Near.Schedule.Round
