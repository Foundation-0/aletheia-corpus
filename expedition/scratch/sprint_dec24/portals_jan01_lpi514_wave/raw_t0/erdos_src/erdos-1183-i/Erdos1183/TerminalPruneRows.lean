import Erdos1183.TerminalPruneTest

/-! Fixed choices for ordinary rows and adaptive choices for the
guarded centres both fit the same pruned moments. -/

namespace Erdos1183.Terminal.Run
open Finset Angle Conic
open scoped Classical
noncomputable section

variable {β γ Ω ι : Type*} [Fintype ι]
variable {G : ℤ → β} {W : ℤ → γ} {A : Finset ℕ} {X : Ω → Finset ℕ}
variable {g w j k s i q N M : ℕ} {v : RunRow} {D : Neighbourhood} {ω : Ω} {L : ℤ}

theorem sites_le (v : RunRow) (j : ℕ) : (v.sites j).card ≤ v.gaps+1 :=
  card_image_le.trans_eq (card_range _)

theorem trip_le (v : RunRow) (j t : ℕ) : (trip v j t).card ≤ 3*(v.gaps+1) := by
  unfold trip
  have h := (card_union_le _ (v.sites (j+t))).trans
    (Nat.add_le_add ((card_union_le (v.sites (j-t)) (v.sites j)).trans
      (Nat.add_le_add (sites_le _ _) (sites_le _ _))) (sites_le _ _))
  omega

def singleRequest (v : RunRow) (j : ℕ) (_ : Unit) := v.sites j

theorem realizes_single (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hA : X ω ⊆ A)
    (hs : v.sites j ⊆ X ω) (hg : g ≤ keyCount G (v.sites j)) :
    ∃ u ∈ ({()} : Finset Unit),
      Realizes G W A (v.gaps+1) g g (offsets v) (singleRequest v) X ω j u := by
  have hW : g ≤ keyCount W (v.sites j) :=
    hg.trans (image_refined (G := fun x : ℕ => G x) (W := fun x : ℕ => W x) hr _)
  exact ⟨(),mem_singleton_self _,covered_row v j,
    ⟨hs.trans hA,sites_le _ _,hg,hW⟩,hs⟩

theorem realizes_trip (B : Broad v.gaps N L) (U : Frame ι L W)
    (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hA : X ω ⊆ A)
    (hs : 2^64 ≤ v.gaps) (hd : M < v.step)
    (hj : j ∈ centerStarts D (X ω) M v q i)
    (hg : g ≤ keyCount G (v.sites j)) (hw : 5*w ≤ 5*g+2*(v.gaps+1)) :
    ∃ u ∈ choices D M q i,
      Realizes G W A (3*(v.gaps+1)) g w (tripOffsets v (choices D M q i))
        (trip v) X ω j u := by
  obtain ⟨t,ht,hj,_,hS⟩ := center_trip hj
  have hm := mem_choices.mp ht
  have hG : g ≤ keyCount G (trip v j t) := by
    apply hg.trans
    exact card_le_card (image_mono (fun x : ℕ => G x) ((subset_union_right).trans subset_union_left))
  have hW : w ≤ keyCount W (trip v j t) := by
    have h := trip_gain (G := fun x : ℕ => G x) (j := j)
      B U hr hs hm.1 hj (hm.2.1.trans_lt hd)
    unfold keyCount at hg ⊢
    omega
  exact ⟨t,ht,covered_trip v ht hj,⟨hS.trans hA,trip_le _ _ _,hG,hW⟩,hS⟩

end
end Erdos1183.Terminal.Run
