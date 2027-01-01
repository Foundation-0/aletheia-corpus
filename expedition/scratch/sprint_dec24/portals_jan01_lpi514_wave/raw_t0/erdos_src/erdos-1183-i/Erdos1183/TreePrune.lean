import Erdos1183.TreeWords

/-! A deterministic certificate for a recursively bad node. All primitive
failures retained in the certificate have one type, and every pair satisfies
the required separation. -/

namespace Erdos1183.Tree.Words

open Finset
open scoped Classical BigOperators

variable {V β κ Ω : Type*}

structure System (V β κ Ω : Type*) extends Menu V β where
  kind : β → κ
  kinds : V → Finset κ
  within : V → β → Prop
  sep : β → β → Prop
  event : β → Set Ω
  reach : ∀ v, ∀ x ∈ primitive v, within v x
  type_ok : ∀ v x, within v x → kind x ∈ kinds v

namespace System
variable (S : System V β κ Ω)

/-- The children are the already separated subset extracted from the bad
tiles. No assumptions are imposed on discarded siblings or other decompositions. -/
structure Spread (v : V) (H : Finset V) : Prop where
  pos : 0 < S.arity v
  many : (S.kinds v).card * S.arity v < H.card
  names : H ⊆ S.children v
  direct : ∀ w ∈ H, S.primitive w ⊆ S.direct v
  lift : ∀ w ∈ H, ∀ x, S.within w x → S.within v x
  separate : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ∀ x y, S.within a x → S.within b y → S.sep x y

def localFail (v : V) (ω : Ω) : Prop := ∃ x ∈ S.primitive v, ω ∈ S.event x

def internalFail : ℕ → V → Ω → Prop
  | 0, _, _ => False
  | d+1, v, ω => ∃ H, S.Spread v H ∧
      ∀ w ∈ H, S.localFail w ω ∨ internalFail d w ω

def fails (d : ℕ) (v : V) (ω : Ω) := S.localFail v ω ∨ S.internalFail d v ω

structure Testifies (v : V) (ω : Ω) (k : κ) (l : List β) : Prop where
  nonempty : ∃ x, x ∈ l
  single : ∀ x ∈ l, S.kind x = k
  reach : ∀ x ∈ l, S.within v x
  fail : ∀ x ∈ l, ω ∈ S.event x
  pair : l.Pairwise S.sep

variable {S} {v : V} {H : Finset V} {l : List β} {k : κ} {ω : Ω} {d : ℕ}

theorem Testifies.one {x : β} (hx : x ∈ S.primitive v) (he : ω ∈ S.event x) :
    S.Testifies v ω (S.kind x) [x] :=
  ⟨⟨x,by simp⟩,by simp,by simpa using S.reach v x hx,by simpa using he,by simp⟩

theorem Spread.merge (h : S.Spread v H) {P : Finset V} (hs : P ⊆ H)
    (hne : P.Nonempty) (f : V → List β) (hf : ∀ w ∈ P, S.Testifies w ω k (f w)) :
    S.Testifies v ω k (P.toList.flatMap f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨w,hw⟩ := hne
    obtain ⟨x,hx⟩ := (hf w hw).nonempty
    exact ⟨x,List.mem_flatMap.mpr ⟨w,mem_toList.mpr hw,hx⟩⟩
  · intro x hx
    obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp hx
    exact (hf w (mem_toList.mp hw)).single x hx
  · intro x hx
    obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp hx
    exact h.lift w (hs (mem_toList.mp hw)) x ((hf w (mem_toList.mp hw)).reach x hx)
  · intro x hx
    obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp hx
    exact (hf w (mem_toList.mp hw)).fail x hx
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun a ha => (hf a (mem_toList.mp ha)).pair,?_⟩
    have hn : P.toList.Pairwise (· ≠ ·) := nodup_toList P
    apply hn.imp_of_mem
    intro a b ha hb hab x hx y hy
    exact h.separate a (hs (mem_toList.mp ha)) b (hs (mem_toList.mp hb)) hab x y
      ((hf a (mem_toList.mp ha)).reach x hx) ((hf b (mem_toList.mp hb)).reach y hy)

theorem Spread.available (h : S.Spread v H) {w : V} (hw : w ∈ H)
    (hl : l ∈ S.any d w) : l ∈ S.candidates (S.internal d) v := by
  rcases mem_union.mp hl with hl|hl
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact mem_union_left _ (single_mem (h.direct w hw hx))
  · exact mem_union_right _ (mem_biUnion.mpr ⟨w,h.names hw,hl⟩)


theorem Spread.prune (h : S.Spread v H)
    (hw : ∀ w ∈ H, ∃ k l, l ∈ S.any d w ∧ S.Testifies w ω k l) :
    ∃ k l, l ∈ S.internal (d+1) v ∧ S.Testifies v ω k l := by
  have hne : H.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt h.many)
  obtain ⟨a,ha⟩ := hne
  have : Nonempty κ := ⟨(hw a ha).choose⟩
  choose! kind label hlabel using hw
  have hkind : ∀ w ∈ H, kind w ∈ S.kinds v := by
    intro w hW
    have hh := (hlabel w hW).2
    obtain ⟨x,hx⟩ := hh.nonempty
    rw [← hh.single x hx]
    exact S.type_ok _ _ (h.lift w hW x (hh.reach x hx))
  obtain ⟨a,_,hfreq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hkind h.many
  obtain ⟨P,hp,hcard⟩ := exists_subset_card_eq hfreq.le
  have hs : P ⊆ H := hp.trans (filter_subset _ _)
  have hp' : P.Nonempty := card_pos.mp (hcard.symm ▸ h.pos)
  refine ⟨a,P.toList.flatMap label,?_,h.merge hs hp' label ?_⟩
  · rw [Menu.internal,← hcard,← length_toList]
    apply mem_pack
    intro w hW
    have he := hs (mem_toList.mp hW)
    exact h.available he (hlabel w he).1
  · intro w hW
    rw [← (mem_filter.mp (hp hW)).2]
    exact (hlabel w (hs hW)).2

theorem certificate (h : S.fails d v ω) :
    ∃ k l, l ∈ S.any d v ∧ S.Testifies v ω k l := by
  induction d generalizing v with
  | zero =>
    rcases h with ⟨x,hx,he⟩|h
    · exact ⟨_,[x],mem_union_left _ (single_mem hx),Testifies.one hx he⟩
    · simp [internalFail] at h
  | succ d ih =>
    rcases h with ⟨x,hx,he⟩|h
    · exact ⟨_,[x],mem_union_left _ (single_mem hx),Testifies.one hx he⟩
    · rw [internalFail] at h
      obtain ⟨H,hh,hfail⟩ := h
      obtain ⟨k,l,hl,hproof⟩ := hh.prune (d := d) (ω := ω)
        (fun w hw => ih (v := w) (hfail w hw))
      exact ⟨k,l,mem_union_right _ hl,hproof⟩

theorem passed (h : ¬ S.fails (d+1) v ω) (hs : S.Spread v H) :
    ∃ w ∈ H, ¬ S.fails d w ω := by
  by_contra! hn
  exact h (.inr (by rw [internalFail]; exact ⟨H,hs,hn⟩))

end System
end Erdos1183.Tree.Words


