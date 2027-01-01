import Erdos1183.TreeOffset
import Erdos1183.TreeMeter

/-! Once the active length reaches the fixed cutoff the angular
incidences can be counted inside the node. The fixed and dynamic
channels need not use the same gap witness. -/

namespace Erdos1183.Tree.Sweep
open Finset Terminal.Giant Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {M M' : ℤ} {V : Erdos1183.Angle.Channel M} {U : Erdos1183.Angle.Channel M'}
    {N a b x y d z w J : ℕ} {X : Finset ℕ}
    {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {Q : Node α} {wt : α → ℕ} {I : Finset α}

structure Fits (V : Erdos1183.Angle.Channel M) (J : ℕ) (D : Meter U) : Prop where
  same : V.D = U.D
  seen : ∀ d z w : ℕ, V.Seen d (reading z w) → U.Seen d (reading z w)
  margin : 4*(1+2*(J:ℤ)) ≤ M
  cost : J ≤ D.J

namespace Fits
variable {D : Meter U} (h : Fits V J D)
include h

theorem local_count (hl : Threshold.cutoff U ≤ N) (hu : N ≤ Threshold.cutoff V)
    (ht : ∀ x ∈ X, paired V J a b N x) : X.card * D.Z ≤ N := by
  rcases X.eq_empty_or_nonempty with hx|hx
  · simp [hx]
  obtain ⟨W,hw⟩ := same_offset h.margin hu hx ht
  refine zone_size (W := W) (Nat.succ_pos _) D.cash.gain D.cash.margin
    (Threshold.above hl) D.cash.unique ?_ ?_
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (ht x hx).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (ht y hy).1
    have := mem_range.mp hi
    omega
  intro x hx
  obtain ⟨d,z,w,hs,hr,he⟩ := hw x hx
  refine ⟨d,reading z w,h.seen _ _ _ hs,?_,?_⟩
  · rw [h.same] at he
    exact he.trans ((Int.ofNat_le.mpr D.cash.room).trans
      (le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast
          (show 1 ≤ D.J+1+1+2*D.J by omega))))
  · exact hr.trans (mul_le_mul (Int.ofNat_le.mpr (h.cost.trans (Nat.le_succ _)))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity))

theorem lit_count (hl : Threshold.cutoff U ≤ Q.length wt) (hu : Q.length wt ≤ Threshold.cutoff V)
    (I : Finset α) :
    (Q.lit wt (Echo Q wt (Match V J (Threshold.cutoff V))) I).card*D.Z ≤
      (Q.shifts wt).card*Q.length wt := by
  let X := fun b => (interval (Q.start wt I) (Q.length wt)).filter
    (paired V J (Q.start wt I) (Q.base+b) (Q.length wt))
  have hs : Q.lit wt (Echo Q wt (Match V J (Threshold.cutoff V))) I ⊆
      (Q.shifts wt).biUnion X := by
    intro x hx
    obtain ⟨hx,Y,hY,y,hy,hm⟩ := Node.mem_lit.mp hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hY,mem_filter.mpr ⟨Node.mem_copy.mpr hx,
      Node.mem_copy.mpr hx,y,Node.mem_copy.mpr hy,hm⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have hh : (∑ b ∈ Q.shifts wt,(X b).card*D.Z) ≤ ∑ _ ∈ Q.shifts wt,Q.length wt :=
    sum_le_sum fun b _ => h.local_count hl hu (a := Q.start wt I) (b := Q.base+b)
      (fun _ hx => (mem_filter.mp hx).2)
  simpa only [sum_const,smul_eq_mul] using hh

end Fits
end
end Erdos1183.Tree.Sweep

