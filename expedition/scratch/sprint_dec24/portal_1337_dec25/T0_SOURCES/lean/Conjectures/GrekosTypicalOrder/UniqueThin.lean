import Conjectures.GrekosTypicalOrder.Modular
import Mathlib.Data.Finset.Basic

/-!
# Uniqueness for a finite set together with a thinned tail
-/

namespace GrekosTypicalOrder

open Finset

/-- If the tail `W` lies in the class `d` modulo `m` and `x` does not, then uniqueness at `x` in
`F ∪ W` follows from uniqueness in `F` and the absence of the displayed single-vertex and
two-vertex coincidences. -/
theorem uniqueAt_thin {F : Finset ℕ} {W : Set ℕ} {x d m : ℕ}
    (hF : UniqueAt (F : Set ℕ) x) (hxd : ¬ x ≡ d [MOD m]) (hW : ∀ w ∈ W, w ≡ d [MOD m])
    (H1 : ∀ w ∈ W, ∀ f ∈ F, ∀ g ∈ F, x + f ≠ w + g)
    (H2 : ∀ w ∈ W, ∀ f ∈ F, ∀ g ∈ F, w + x ≠ f + g)
    (H3 : ∀ w ∈ W, ∀ w' ∈ W, ∀ f ∈ F, f ≠ x → w + x ≠ w' + f)
    (H4 : ∀ w ∈ W, ∀ w' ∈ W, ∀ f ∈ F, x + f ≠ w + w') :
    UniqueAt ((F : Set ℕ) ∪ W) x := by
  intro a ha u hu v hv heq
  rcases ha with ha | ha <;> rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hF a ha u hu v hv heq
  · exact absurd (by omega) (H1 v hv a (Finset.mem_coe.1 ha) u (Finset.mem_coe.1 hu))
  · exact absurd (by omega) (H1 u hu a (Finset.mem_coe.1 ha) v (Finset.mem_coe.1 hv))
  · exact absurd (by omega) (H4 u hu v hv a (Finset.mem_coe.1 ha))
  · exact absurd (by omega) (H2 a ha u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv))
  · by_cases hux : u = x
    · exact Or.inl hux.symm
    · exact absurd (by omega) (H3 a ha v hv u (Finset.mem_coe.1 hu) hux)
  · by_cases hvx : v = x
    · exact Or.inr hvx.symm
    · exact absurd (by omega) (H3 a ha u hu v (Finset.mem_coe.1 hv) hvx)
  · exfalso
    have h1 : x + a ≡ u + v [MOD m] := by rw [heq]
    have h2 : x + d ≡ d + d [MOD m] :=
      (Nat.ModEq.add_left x (hW a ha).symm).trans (h1.trans ((hW u hu).add (hW v hv)))
    exact hxd (Nat.ModEq.add_right_cancel' d h2)

end GrekosTypicalOrder
