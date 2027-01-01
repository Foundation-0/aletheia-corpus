import Erdos1183.TreeHeavy
import Erdos1183.TerminalConcentration
import Erdos1183.TerminalPeaksLift
import Erdos1183.TerminalBox

/-! A large block of incoming ideals becomes an induced incoming
poset. All moving maxima survive literally, and each ideal in the
induced poset, including those outside the selected family, gives a
genuine rank in the original support. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α β : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [PartialOrder β] {wt : α → ℕ} {cw : β → ℕ}
    {b Q h g p s d n v k D a : ℕ} {ok : ℕ → Prop}
    {W : Finset (Finset α)} {S : Finset ℕ} {I : Finset α}

structure Block (wt : α → ℕ) (W : Finset (Finset α)) (ok : ℕ → Prop) (b : ℕ) where
  C : Finset α
  U : Finset α
  valid : Terminal.Valid C U
  within : W ⊆ box C U
  peaks : ∀ I ∈ W, ∃ d, 0 < d ∧ ok d ∧ ∃ H ⊆ U \ C, Peaks wt d I H ∧ b ≤ H.card

namespace Block
variable (H : Block wt W ok b)

def live := H.U \ H.C

def incoming := inducedWeight wt H.live

def family := Terminal.project W H.live

theorem live_size : Fintype.card ↥H.live ≤ Fintype.card α := by
  simpa only [Fintype.card_coe] using card_le_univ H.live

theorem positive (hw : ∀ x, 0 < wt x) : ∀ x, 0 < H.incoming x := fun _ => hw _

theorem up {J : Finset ↥H.live} (hj : IsIdeal J) : H.C ∪ extend J ∈ box H.C H.U := by
  have hh := Tree.mem_traces.mp (extend_ideal hj)
  exact H.valid.add_down ⟨hh.1,fun _ _ hx hy hxy => hh.2 hx hy hxy⟩

theorem add_rank {J : Finset ↥H.live} (_hj : IsIdeal J) :
    weight wt (H.C ∪ extend J) = weight wt H.C + weight H.incoming J := by
  have hd : Disjoint H.C (extend J) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (extend_sub _ hy)).2 hx
  exact (Terminal.weight_union _ hd).trans (congrArg (weight wt H.C + ·) (extend_weight wt J))

theorem support
    (hs : ∀ I J, IsIdeal I → IsIdeal J → a+weight wt J+weight cw I ∈ S) :
    ∀ I J, IsIdeal I → IsIdeal J → a+weight wt H.C+weight H.incoming J+weight cw I ∈ S := by
  intro I J hi hj
  have he := hs I _ hi (mem_box.mp (H.up hj)).1
  rw [H.add_rank hj,← Nat.add_assoc] at he
  exact he

theorem recover (hi : I ∈ W) : H.C ∪ extend (restrict H.live I) = I := by
  obtain ⟨_,hc,hu⟩ := mem_box.mp (H.within hi)
  apply Subset.antisymm
  · refine union_subset hc ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_restrict.mp hy
  · intro x hx
    by_cases h : x ∈ H.C
    · exact mem_union_left _ h
    let y : ↥H.live := ⟨x,mem_sdiff.mpr ⟨hu hx,h⟩⟩
    exact mem_union_right _ (mem_extend.mpr (mem_restrict.mpr hx : y ∈ _))

theorem count : H.family.card = W.card := by
  refine card_image_iff.mpr ?_
  intro I hi J hj he
  rw [← H.recover hi,← H.recover hj,he]

theorem visible {J : Finset ↥H.live} (hj : J ∈ H.family) :
    ∃ d, 0 < d ∧ ok d ∧ Rich H.incoming d b J := by
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨d,hd,ho,G,hg,hp,hc⟩ := H.peaks I hi
  have he : (restrict H.live G).card = G.card := by
    rw [← extend_card,extend_restrict (show G ⊆ H.live from hg)]
  exact ⟨d,hd,ho,_,hp.project,he.symm ▸ hc⟩

theorem legal : H.family ⊆ ideals ↥H.live := by
  intro J hj
  obtain ⟨_,_,_,_,hp,_⟩ := H.visible hj
  exact mem_ideals.mpr hp.ideal

theorem total : weight H.incoming univ = weight wt H.live :=
  extend_weight_full _ _

end Block
end Erdos1183.Tree.Incoming


