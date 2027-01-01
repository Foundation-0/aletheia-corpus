import Erdos1183.AuxWitness
import Erdos1183.WordTrack
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


namespace Layout
variable {U : Layout} {a i j H M : ℕ} {X d : ℤ} {s r t : Finset ℕ} {u : ℕ → ℕ}

open Auxiliary

theorem Moving.saved (h : U.Moving H i M) (hs : U.Smooth a i M)
    (ha : a ≤ i) (hd : U.Band i d) (hm : ∀ j ∈ s, j ≤ M) {b : ℕ}
    (he : (s.image (fun j => U.V H a i (posAt X d j))).card + b ≤ s.card) :
    2*(s.image (fun j => U.V H a i (posAt X d j))).card + b ≤
    2*(s.image (fun j => U.plus H a i (posAt X d j))).card + 4*(U.variation a i+1) := by
  apply Auxiliary.saved he (fun _ _ _ _ => plus_V)
  · apply dup_inj
    intro x _ y _ z hz hxy hyz
    have := hm z hz
    exact h.no_three (x := X) (r := x) (t := y) (u := z) ha hd
      (by omega) (by omega) (by omega) (by omega)
  let G := fun j => U.plus H a i (posAt X d j)
  have hp : ∀ j ∈ dup s G, ∃ k, k < j ∧ G j = G k := by
    intro j hj
    obtain ⟨_,k,_,hlt,he⟩ := mem_filter.mp hj
    exact ⟨k,hlt,he⟩
  choose! u hu using hp
  have hr : U.Endpoints H a i M X d (dup s G) u :=
    ⟨ha,hd,h,fun j hj => hm j (dup_sub _ _ hj),hu⟩
  exact hr.count hs

end Layout
end
end Erdos1183.Word
