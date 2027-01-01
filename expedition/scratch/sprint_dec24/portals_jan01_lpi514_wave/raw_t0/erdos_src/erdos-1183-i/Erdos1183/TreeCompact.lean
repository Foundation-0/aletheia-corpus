import Erdos1183.TreeRestrict

/-! A dominant short source and the final rank-concentrated block.
The selected family keeps a positive fraction of every original
comparison even when a rank is attained by many ideals. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {b Q h g p s d n k D : ℕ}
    {C U I Z G : Finset α} {z : ℕ × Finset α}

omit [PartialOrder α] in
theorem short_span (hc : Compatible wt C U d Q h) (hq : 0 < Q) (hd : d ≤ Q*n) :
    weight wt (U \ C) ≤ Fintype.card α * (h*n) := by
  have hu (x : α) (hx : x ∈ U \ C) : wt x ≤ h*n := by
    have he := (hc x hx).2.trans (Nat.mul_le_mul_left h hd)
    rw [Nat.mul_left_comm h Q] at he
    exact (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_of_mul_le_mul_left he hq)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem keeps_peaks (hi : I ∈ box C U) (hp : Peaks wt d I G) (hd : d ≤ D)
    (hh : ∀ J, IsIdeal J → (∀ x, D < wt x → (x ∈ I ↔ x ∈ J)) → J ∈ box C U) :
    G ⊆ U \ C := by
  have hr : I \ G ∈ box C U := by
    apply hh _ hp.remove
    intro x hx
    exact ⟨fun hv => mem_sdiff.mpr
      ⟨hv,fun hg => hx.not_ge ((hp.equal x hg).le.trans hd)⟩,fun hv => (mem_sdiff.mp hv).1⟩
  intro x hx
  exact mem_sdiff.mpr ⟨(mem_box.mp hi).2.2 (hp.sub hx),
    fun h => (mem_sdiff.mp ((mem_box.mp hr).2.1 h)).2 hx⟩

namespace Batch
variable (u : Batch wt Q h b g p s k)
include u

theorem dominant (hm : (ideals α).card ≤ 4*(short wt Q h b s n).card) :
    ∃ z ∈ keep wt Q h b s (fun d => d ≤ Q*n),
    ∃ H : Block wt (members wt Q h b z) (· = z.1) (2*b),
      0 < z.1 ∧ z.1 ≤ Q*n ∧ box H.C H.U = source wt z.1 Q h z.2 ∧
      weight H.incoming univ ≤ Fintype.card α * (h*n) ∧
      (ideals α).card ≤ 2^(bits g p+2)*H.family.card := by
  obtain ⟨z,hz,hm⟩ := u.largest hm
  have hr := (mem_keep.mp hz).1
  have hp := u.toLimits.positive hr
  have hn := (mem_rows.mp hr).2
  obtain ⟨I,hi⟩ := (mem_book.mp (mem_filter.mp hz).1).2
  obtain ⟨C,U,hv,hc,he⟩ := source_box ⟨I,(mem_members.mp hi).1⟩
  have hs : members wt Q h b z ⊆ box C U := by
    rw [he]
    exact filter_subset _ _
  have ha : ∀ I ∈ members wt Q h b z,
      ∃ d, 0 < d ∧ d = z.1 ∧ ∃ G ⊆ U \ C, Peaks wt d I G ∧ 2*b ≤ G.card := by
    intro I hi
    obtain ⟨hi,G,hp',hh⟩ := mem_members.mp hi
    exact ⟨z.1,hp,rfl,G,hp'.source_movable u.compat he hi,hp',hh⟩
  let H : Block wt (members wt Q h b z) (· = z.1) (2*b) := ⟨C,U,hv,hs,ha⟩
  refine ⟨z,hz,H,hp,hn,he,?_,?_⟩
  · rw [H.total]
    exact short_span hc u.qpos hn
  · rwa [H.count]

theorem concentrated (hm : (ideals α).card ≤ 4*(short wt Q h b s n).card)
    (hd : Q*n ≤ D)
    (hg : ∀ I ∈ all wt Q h b s, ∀ J ∈ all wt Q h b s, weight wt I ≤ weight wt J + D) :
    ∃ W ⊆ short wt Q h b s n, ∃ H : Block wt W (· ≤ Q*n) (2*b),
      weight H.incoming univ ≤ Fintype.card α * D ∧
      (ideals α).card ≤ 8*H.family.card := by
  obtain ⟨C,U,hc,hu,_,hw,hh,hcost⟩ := concentrated_box wt D _ hg
  let T := short wt Q h b s n
  let W := T ∩ box C U
  have he : 32*(ideals α \ box C U).card ≤ (ideals α).card := by
    refine le_trans (Nat.mul_le_mul_left _ hcost) ?_
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans u.reserve
  have hj : T ⊆ ideals α := fun I hi => mem_ideals.mpr (mem_targets.mp (u.toLimits.included hi)).1
  have hz : (T \ box C U).card ≤ (ideals α \ box C U).card :=
    card_le_card (sdiff_subset_sdiff hj (Subset.refl _))
  have hh' : (T \ box C U).card + W.card = T.card := card_sdiff_add_card_inter T _
  have hf : (ideals α).card ≤ 8*W.card := by change _ ≤ 4*T.card at hm;omega
  have hn : W.Nonempty := card_pos.mp (by
    have := u.lower
    have := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := k)
    omega)
  obtain ⟨I,hi⟩ := hn
  have hsub : W ⊆ box C U := inter_subset_right
  have hv : Terminal.Valid C U := ⟨hc,hu,(mem_box.mp (hsub hi)).2.1.trans (mem_box.mp (hsub hi)).2.2⟩
  have ha : ∀ I ∈ W,
      ∃ d, 0 < d ∧ d ≤ Q*n ∧ ∃ G ⊆ U \ C, Peaks wt d I G ∧ 2*b ≤ G.card := by
    intro I hi
    obtain ⟨_,d,hpos,hsmall,G,hp,hh'⟩ := mem_targets.mp (u.toLimits.included (mem_inter.mp hi).1)
    exact ⟨d,hpos,hsmall,G,keeps_peaks (hsub hi) hp (hsmall.trans hd) (hh _ (hsub hi)),hp,hh'⟩
  let H : Block wt W (· ≤ Q*n) (2*b) := ⟨C,U,hv,hsub,ha⟩
  refine ⟨W,inter_subset_left,H,?_,?_⟩
  · rw [H.total]
    exact hw
  · rwa [H.count]

end Batch
end Erdos1183.Tree.Incoming


