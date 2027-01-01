import Erdos1183.TerminalPruneRows
import Erdos1183.TerminalJointWins

/-! A primary and two possibly coinciding extras use a fixed offset
pool, regardless of the diameter or step ratios. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {β γ Ω : Type*} {G : ℤ → β} {W : ℤ → γ} {A : Finset ℕ}
variable {X : Ω → Finset ℕ} {g w j b : ℕ} {v p q : RunRow} {ω : Ω}

def jointRequest (v p q : RunRow) (j : ℕ) (_ : Unit) :=
  v.sites j ∪ (p.sites j ∪ q.sites j)

def jointSize (v p q : RunRow) := v.gaps+1 + ((p.gaps+1)+(q.gaps+1))

def jointOffsets (v p q : RunRow) :=
  offsets v ∪ (offsets p ∪ offsets q)

theorem jointOffsets_card (v p q : RunRow) :
    (jointOffsets v p q).card ≤ jointSize v p q :=
  (card_union_le _ _).trans (Nat.add_le_add (offsets_card v)
    ((card_union_le _ _).trans (Nat.add_le_add (offsets_card p) (offsets_card q))))

theorem jointOffsets_bits (hv : Bits v.gaps b) (hp : Bits p.gaps b)
    (hq : Bits q.gaps b) : Bits (jointOffsets v p q).card (b+3) :=
  (((hv.succ.mono (Nat.le_succ _)).add (hp.succ.add hq.succ))).sub
    (jointOffsets_card v p q)

theorem realizes_joint (hA : X ω ⊆ A) (hv : v.sites j ⊆ X ω)
    (hp : p.sites j ⊆ X ω) (hq : q.sites j ⊆ X ω)
    (hg : g ≤ keyCount G (v.sites j)) (hw : Many W p q w j) :
    ∃ u ∈ ({()} : Finset Unit), Realizes G W A (jointSize v p q) g w
      (jointOffsets v p q) (jointRequest v p q) X ω j u := by
  have hs : jointRequest v p q j () ⊆ X ω := union_subset hv (union_subset hp hq)
  refine ⟨(),mem_singleton_self _,(covered_row v j).union
    ((covered_row p j).union (covered_row q j)),⟨hs.trans hA,?_,?_,?_⟩,hs⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add (sites_le v j)
      ((card_union_le _ _).trans (Nat.add_le_add (sites_le p j) (sites_le q j))))
  · exact hg.trans (card_le_card (image_mono (fun x : ℕ => G x) subset_union_left))
  unfold keyCount jointRequest
  rw [image_union,image_union]
  unfold Many at hw
  rw [Angle.letters_eq,Angle.letters_eq] at hw
  exact hw.trans (card_le_card subset_union_right)

end
end Erdos1183.Terminal.Run
