import Erdos1183.TreeIncoming

/-! List the defining weights and their incompatible traces. The price
depends on the number of distinct incoming ranks through an upper bound
for the number of items; it never depends on the size of the weights. -/

namespace Erdos1183.Tree.Incoming
open Finset Erdos1183.Tree.Dyadic Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {b Q h g p s d : ℕ}
    {I Z : Finset α} {z : ℕ × Finset α} {ok : ℕ → Prop}

def bits (g p : ℕ) := g + (g+1)*(16*g*(p+1))

structure Limits (wt : α → ℕ) (Q h b g p : ℕ) : Prop where
  pos : ∀ x, 0 < wt x
  qpos : 0 < Q
  peaks : 0 < b
  compat : Q*Q ≤ h
  gpos : 0 < g
  small : Fintype.card α*2 < 2^g
  width : ∀ d, 0 < d → AntichainBound wt d Q h b p

noncomputable def peaks (wt : α → ℕ) (b d : ℕ) :=
  (ideals α).filter (Rich wt d (2*b))

noncomputable def rows (wt : α → ℕ) (ok : ℕ → Prop) :=
  (univ.image wt).filter ok

noncomputable def entries (wt : α → ℕ) (Q h b d : ℕ) :=
  (Terminal.traces (peaks wt b d) (incompatible wt d Q h)).image (Prod.mk d)

noncomputable def book (wt : α → ℕ) (Q h b : ℕ) (ok : ℕ → Prop) :=
  (rows wt ok).biUnion (entries wt Q h b)

noncomputable def members (wt : α → ℕ) (Q h b : ℕ) (z : ℕ × Finset α) :=
  (source wt z.1 Q h z.2).filter (Rich wt z.1 (2*b))

noncomputable def keep (wt : α → ℕ) (Q h b s : ℕ) (ok : ℕ → Prop) :=
  (book wt Q h b ok).filter fun z => 2^s ≤ (members wt Q h b z).card

noncomputable def group (wt : α → ℕ) (Q h b s : ℕ) (ok : ℕ → Prop) :=
  (keep wt Q h b s ok).biUnion (members wt Q h b)

noncomputable def targets (wt : α → ℕ) (b : ℕ) (ok : ℕ → Prop) :=
  (ideals α).filter fun I => ∃ d, 0 < d ∧ ok d ∧ Rich wt d (2*b) I

omit [PartialOrder α] [DecidableEq α] in
theorem mem_rows : d ∈ rows wt ok ↔ (∃ x, wt x = d) ∧ ok d := by
  simp [rows]

theorem mem_members : I ∈ members wt Q h b z ↔
    I ∈ source wt z.1 Q h z.2 ∧ Rich wt z.1 (2*b) I := mem_filter

theorem mem_book : z ∈ book wt Q h b ok ↔
    z.1 ∈ rows wt ok ∧ (members wt Q h b z).Nonempty := by
  rcases z with ⟨d,Z⟩
  constructor
  · intro hz
    obtain ⟨d',hd,hz⟩ := mem_biUnion.mp hz
    obtain ⟨Y,hy,he⟩ := mem_image.mp hz
    cases he
    obtain ⟨I,hi,hY⟩ := Terminal.mem_traces.mp hy
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    exact ⟨hd,I,mem_members.mpr ⟨mem_source.mpr ⟨mem_ideals.mp hi,hY⟩,hr⟩⟩
  · rintro ⟨hd,I,hi⟩
    obtain ⟨hs,hr⟩ := mem_members.mp hi
    obtain ⟨hi,he⟩ := mem_source.mp hs
    exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr
      ⟨Z,Terminal.mem_traces.mpr ⟨I,mem_filter.mpr ⟨mem_ideals.mpr hi,hr⟩,he⟩,rfl⟩⟩

theorem mem_keep : z ∈ keep wt Q h b s ok ↔
    z.1 ∈ rows wt ok ∧ 2^s ≤ (members wt Q h b z).card := by
  rw [keep,mem_filter,mem_book]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,card_pos.mp
    (lt_of_lt_of_le (by positivity) h.2)⟩,h.2⟩⟩

theorem mem_group : I ∈ group wt Q h b s ok ↔
    ∃ z ∈ keep wt Q h b s ok, I ∈ members wt Q h b z := mem_biUnion

omit [DecidableEq α] in
theorem mem_targets : I ∈ targets wt b ok ↔
    IsIdeal I ∧ ∃ d, 0 < d ∧ ok d ∧ Rich wt d (2*b) I := by
  rw [targets,mem_filter,mem_ideals]

theorem licensed (hz : z ∈ keep wt Q h b s ok) :
    Licensed wt z.1 Q h (2*b) s z.2 := by
  have hm := (mem_keep.mp hz).2
  obtain ⟨I,hi⟩ := (mem_book.mp (mem_filter.mp hz).1).2
  exact ⟨hm.trans (card_le_card (filter_subset _ _)),I,mem_members.mp hi⟩

namespace Limits
variable (u : Limits wt Q h b g p)
include u

omit [DecidableEq α] in
theorem present (hr : Rich wt d (2*b) I) : ∃ x, wt x = d := by
  obtain ⟨H,hp,hh⟩ := hr
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by have := u.peaks;omega)
  exact ⟨x,hp.equal _ hx⟩

omit [DecidableEq α] in
theorem positive (hd : d ∈ rows wt ok) : 0 < d := by
  obtain ⟨x,hx⟩ := (mem_rows.mp hd).1
  exact hx ▸ u.pos x

theorem count (ok : ℕ → Prop) : (book wt Q h b ok).card ≤ 2^bits g p := by
  have hr : (rows wt ok).card ≤ 2^g := by
    have hs : (rows wt ok).card ≤ Fintype.card α :=
      (card_filter_le _ _).trans (card_image_le.trans (card_univ).le)
    have := u.small
    omega
  have ht (d : ℕ) (hd : d ∈ rows wt ok) :
      (entries wt Q h b d).card ≤ 2^((g+1)*(16*g*(p+1))) := by
    exact card_image_le.trans (incompatible_count u.gpos u.small
      (fun _ hx => incompatible_ne u.compat hx) (fun _ hi => (mem_filter.mp hi).2)
      (u.width d (u.positive hd)))
  unfold book bits
  rw [pow_add]
  exact (Tree.union_cost _ _ ht).trans (Nat.mul_le_mul_right _ hr)

theorem complete (hi : I ∈ targets wt b ok) :
    ∃ z ∈ book wt Q h b ok, I ∈ members wt Q h b z := by
  obtain ⟨hi,d,_,ho,hr⟩ := mem_targets.mp hi
  let z := (d,incompatible wt d Q h ∩ I)
  have hm : I ∈ members wt Q h b z := mem_members.mpr
    ⟨mem_source.mpr ⟨hi,rfl⟩,hr⟩
  exact ⟨z,mem_book.mpr ⟨mem_rows.mpr ⟨u.present hr,ho⟩,I,hm⟩,hm⟩

theorem included (hi : I ∈ group wt Q h b s ok) : I ∈ targets wt b ok := by
  obtain ⟨z,hz,hi⟩ := mem_group.mp hi
  have hd := (mem_keep.mp hz).1
  obtain ⟨hs,hr⟩ := mem_members.mp hi
  exact mem_targets.mpr ⟨(mem_source.mp hs).1,z.1,u.positive hd,(mem_rows.mp hd).2,hr⟩

theorem discarded (s : ℕ) (ok : ℕ → Prop) :
    (targets wt b ok \ group wt Q h b s ok).card ≤ 2^(bits g p+s) := by
  let small := (book wt Q h b ok).filter fun z => (members wt Q h b z).card < 2^s
  have hs : targets wt b ok \ group wt Q h b s ok ⊆ small.biUnion (members wt Q h b) := by
    intro I hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨z,hz,hm⟩ := u.complete hi
    have hl : (members wt Q h b z).card < 2^s :=
      lt_of_not_ge fun hl => hn (mem_group.mpr ⟨z,mem_filter.mpr ⟨hz,hl⟩,hm⟩)
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,hl⟩,hm⟩
  rw [pow_add]
  exact (Terminal.union_cost hs (fun z hz => (mem_filter.mp hz).2.le)).trans
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (u.count ok)))

end Limits
end Erdos1183.Tree.Incoming

