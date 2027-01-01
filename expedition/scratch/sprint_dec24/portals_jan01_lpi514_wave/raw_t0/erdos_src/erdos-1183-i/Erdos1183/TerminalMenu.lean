import Erdos1183.TerminalGainSites

/-! A rare centre in the guard lemma produces a three-run witness
from a prescribed finite menu, independent of the accepted set. -/

namespace Erdos1183.Terminal.Run
open Finset Angle Word Conic Neighbourhood
open scoped Classical
noncomputable section

variable {D : Neighbourhood} {U : Layout} {v : RunRow} {S : Finset ℕ}
variable {ι : Type*} [Fintype ι] {L : ℤ}
variable {M q i j t k H N e a l : ℕ}

def choices (D : Neighbourhood) (M q i : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun t => 0 < t ∧ 2*t ≤ M ∧ D.Near q i t

theorem mem_choices :
    t ∈ choices D M q i ↔ 0 < t ∧ 2*t ≤ M ∧ D.Near q i t := by
  rw [choices,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩

theorem choices_count (D : Neighbourhood) (M i : ℕ) (hq : 0 < q) :
    (choices D M q i).card ≤ (D.sets (q*i)).card := by
  refine card_le_card_of_injOn (fun t : ℕ => (q:ℤ)*t) ?_ ?_
  · exact fun t ht => (mem_choices.mp ht).2.2
  intro u _ v _ he
  exact Int.ofNat_injective (mul_left_cancel₀
    (Int.ofNat_ne_zero.mpr hq.ne') he)

theorem center_trip (hj : j ∈ centerStarts D S M v q i) :
    ∃ t ∈ choices D M q i, t ≤ j ∧ j+t ≤ M ∧ trip v j t ⊆ S := by
  obtain ⟨h₀,t,ht,hj,hM,hD,h₁,h₂⟩ := mem_filter.mp hj
  have hh {r : ℕ} (hr : r ∈ success S M [v]) : v.sites r ⊆ S :=
    (mem_success.mp hr).2 v (by simp)
  exact ⟨t,mem_choices.mpr ⟨ht,by omega,hD⟩,hj,hM,
    union_subset (union_subset (hh h₁) (hh h₀)) (hh h₂)⟩

def ShortFibre.options (f : ShortFibre U S M H a l k v) :=
  let D := U.remoteBox a f.c v.step v.gaps
  choices D M f.q (pairRadius (D.errorSize k))

def keyCount {γ : Type*} (K : ℤ → γ) (Y : Finset ℕ) :=
  (Y.image fun x : ℕ => K x).card

theorem ShortFibre.gain (f : ShortFibre U S M H a l k v)
    (B : Broad v.gaps N L) (A : Frame ι L (U.W H e))
    (hs : 2^64 ≤ v.gaps) (hd : M < v.step) (hj : j ∈ f.centers) :
    ∃ t ∈ f.options, t ≤ j ∧ j+t ≤ M ∧ trip v j t ⊆ S ∧
      5*keyCount (U.plus H a l) (v.sites j) + 2*(v.gaps+1) ≤
        5*keyCount (U.W H e) (trip v j t) := by
  let D := U.remoteBox a f.c v.step v.gaps
  change j ∈ centerStarts D S M v f.q (pairRadius (D.errorSize k)) at hj
  obtain ⟨t,ht,hj,hM,hS⟩ := center_trip hj
  have hm := mem_choices.mp ht
  exact ⟨t,ht,hj,hM,hS,trip_gain (G := fun x : ℕ => U.plus H a l x) (v := v) (j := j) (t := t)
    B A (fun _ _ h => Layout.w_plus h a l)
    hs hm.1 hj (hm.2.1.trans_lt hd)⟩

end
end Erdos1183.Terminal.Run
