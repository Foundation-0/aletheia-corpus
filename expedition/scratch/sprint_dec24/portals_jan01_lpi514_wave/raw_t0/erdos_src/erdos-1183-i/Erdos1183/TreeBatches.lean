import Erdos1183.TreeSourceList

/-! Cut off all small sources before splitting into the two step
ranges. A single mass estimate both leaves a positive share in one
range and provides the stronger loss needed for concentration. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {b Q h g p s d n v k : ℕ}
    {I : Finset α} {z : ℕ × Finset α} {ok : ℕ → Prop}

noncomputable abbrev all (wt : α → ℕ) (Q h b s : ℕ) := group wt Q h b s (fun _ => True)
noncomputable abbrev short (wt : α → ℕ) (Q h b s n : ℕ) := group wt Q h b s (fun d => d ≤ Q*n)
noncomputable abbrev remote (wt : α → ℕ) (Q h b s n : ℕ) := group wt Q h b s (fun d => Q*n < d)

theorem group_mono {ok' : ℕ → Prop} (hm : ∀ d, ok d → ok' d)
    (hi : I ∈ group wt Q h b s ok) : I ∈ group wt Q h b s ok' := by
  obtain ⟨z,hz,hi⟩ := mem_group.mp hi
  obtain ⟨hd,hh⟩ := mem_keep.mp hz
  exact mem_group.mpr ⟨z,mem_keep.mpr ⟨mem_rows.mpr
    ⟨(mem_rows.mp hd).1,hm z.1 (mem_rows.mp hd).2⟩,hh⟩,hi⟩

theorem partition (wt : α → ℕ) (Q h b s n : ℕ) :
    all wt Q h b s ⊆ short wt Q h b s n ∪ remote wt Q h b s n := by
  intro I hi
  obtain ⟨z,hz,hi⟩ := mem_group.mp hi
  obtain ⟨hd,hh⟩ := mem_keep.mp hz
  have he := (mem_rows.mp hd).1
  rcases le_or_gt z.1 (Q*n) with hl|hl
  · exact mem_union_left _ (mem_group.mpr
      ⟨z,mem_keep.mpr ⟨mem_rows.mpr ⟨he,hl⟩,hh⟩,hi⟩)
  · exact mem_union_right _ (mem_group.mpr
      ⟨z,mem_keep.mpr ⟨mem_rows.mpr ⟨he,hl⟩,hh⟩,hi⟩)

structure Batch (wt : α → ℕ) (Q h b g p s k : ℕ) : Prop extends Limits wt Q h b g p where
  lower : 2^k ≤ (ideals α).card
  upper : (ideals α).card < 2^(k+1)
  reserve : 32*(Fintype.card α+1)*(ideals α \ all wt Q h b s).card ≤ (ideals α).card

theorem Limits.batch (u : Limits wt Q h b g p)
    (hl : 2^k ≤ (ideals α).card) (hu : (ideals α).card < 2^(k+1))
    (hc : bits g p + s ≤ v) (hd : v+g+6 ≤ k)
    (hlo : ((ideals α).filter fun I => ¬HighFamily wt (2*b) I).card ≤ 2^v) :
    Batch wt Q h b g p s k := by
  let lost := ideals α \ all wt Q h b s
  have hs : lost ⊆ ((ideals α).filter fun I => ¬HighFamily wt (2*b) I) ∪
      (targets wt b (fun _ => True) \ all wt Q h b s) := by
    intro I hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    by_cases hh : HighFamily wt (2*b) I
    · obtain ⟨d,hd,hr⟩ := hh
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_targets.mpr
        ⟨mem_ideals.mp hi,d,hd,trivial,hr⟩,hn⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,hh⟩)
  have hn : lost.card ≤ 2^v + 2^v := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add hlo
      ((u.discarded s _).trans (Dyadic.two_mono hc))))
  have hsize : Fintype.card α+1 ≤ 2^g := by have := u.small; omega
  refine ⟨u,hl,hu,le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsize) hn) ?_⟩
  refine le_trans ?_ ((Dyadic.two_mono hd).trans hl)
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

namespace Batch
variable (u : Batch wt Q h b g p s k)
include u

theorem reserve_one : 32*(ideals α \ all wt Q h b s).card ≤ (ideals α).card :=
  le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) u.reserve

theorem split (n : ℕ) :
    (ideals α).card ≤ 4*(short wt Q h b s n).card ∨
    (ideals α).card ≤ 4*(remote wt Q h b s n).card := by
  have hc := (card_le_card (partition wt Q h b s n)).trans (card_union_le _ _)
  have hu := u.reserve_one
  have hh := card_sdiff_add_card_inter (ideals α) (all wt Q h b s)
  have hi := card_le_card (show ideals α ∩ all wt Q h b s ⊆ all wt Q h b s from inter_subset_right)
  omega

theorem largest (hm : (ideals α).card ≤ 4*(group wt Q h b s ok).card) :
    ∃ z ∈ keep wt Q h b s ok, (ideals α).card ≤ 2^(bits g p+2)*(members wt Q h b z).card := by
  have hn : (keep wt Q h b s ok).Nonempty := by
    by_contra! h
    simp [group,h] at hm
    exact (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := k)).not_ge (u.lower.trans (by rw [hm,card_empty]))
  obtain ⟨z,hz,hmax⟩ := (keep wt Q h b s ok).exists_max_image
    (fun z => (members wt Q h b z).card) hn
  refine ⟨z,hz,hm.trans ?_⟩
  have hu := Tree.union_cost _ _ hmax
  have hl : (keep wt Q h b s ok).card ≤ 2^bits g p :=
    (card_filter_le _ _).trans (u.toLimits.count ok)
  rw [pow_add,Nat.mul_comm (2^bits g p),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_right _ hl))

end Batch
end Erdos1183.Tree.Incoming



