import Erdos1183.TerminalGainMain
import Erdos1183.TerminalShortFibre

/-! Apply the conic count to three actual runs, measuring the
middle row with any coarsening of the full symbol. -/

namespace Erdos1183.Terminal.Run
open Finset Angle Word Conic
open scoped Classical
noncomputable section

variable {γ β ι : Type*} [Fintype ι] {N : ℕ} {M : ℤ} {key : ℤ → γ}
variable {v : RunRow} {j t : ℕ} {G : ℕ → β} {W : ℕ → γ}

def trip (v : RunRow) (j t : ℕ) :=
  v.sites (j-t) ∪ v.sites j ∪ v.sites (j+t)

theorem image_refined (h : ∀ x y, W x = W y → G x = G y) (S : Finset ℕ) :
    (S.image G).card ≤ (S.image W).card := by
  have hG : ∀ z ∈ S.image G, ∃ x ∈ S, G x = z := fun _ hz => mem_image.mp hz
  choose! f hf hg using hG
  refine card_le_card_of_injOn (fun z => W (f z)) ?_ ?_
  · exact fun z hz => mem_image.mpr ⟨_,hf z hz,rfl⟩
  exact fun z hz u hu he => (hg z hz).symm.trans ((h _ _ he).trans (hg u hu))

theorem trip_gain (H : Broad v.gaps N M) (U : Frame ι M key)
    (h : ∀ x y : ℕ, key x = key y → G x = G y)
    (hs : 2^64 ≤ v.gaps) (ht : 0 < t) (hj : t ≤ j) (hd : 2*t < v.step) :
    5*((v.sites j).image G).card+2*(v.gaps+1) ≤
      5*((trip v j t).image fun x : ℕ => key x).card := by
  let a := v.base+(j-t)
  let Z := symbols key a t v.step v.gaps
  have he : a+1*t = v.base+j := by unfold a; omega
  have hm : ((v.sites j).image G).card ≤ (Z 1).card := by
    unfold Z symbols column
    rw [he]
    exact image_refined (W := fun x : ℕ => key x) h _
  have hu : (range 3).biUnion Z ⊆ (trip v j t).image fun x : ℕ => key x := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨y,?_,rfl⟩
    have hi' := mem_range.mp hi
    unfold column at hy
    unfold trip
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · rw [zero_mul,add_zero] at hy
      exact mem_union_left _ (mem_union_left _ hy)
    · rw [he] at hy
      exact mem_union_left _ (mem_union_right _ hy)
    rw [show a+2*t = v.base+(j+t) by omega] at hy
    exact mem_union_right _ hy
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hm) _).trans
    ((gain_fifth (a := a) H U hs ht hd).trans (Nat.mul_le_mul_left _ (card_le_card hu)))

end
end Erdos1183.Terminal.Run
