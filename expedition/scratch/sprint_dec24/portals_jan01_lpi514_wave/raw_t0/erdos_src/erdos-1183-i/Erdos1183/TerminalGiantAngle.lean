import Erdos1183.AngleSparse

/-! Geometric interface for GIANT. The ordering makes the total
giant difference a natural number. A local estimate for fixed
slot and giant difference is sufficient. The numerator of the
density allowance is the length bound for the first sites.
The set in this estimate consists of actual first coordinates,
with no density assumption on realised horizontal ranks. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {M : ℤ}
variable {U : Angle.Frame ι M key} {d E W X N Z w z : ℕ} {i : ι}

/-- A long positive displacement with the chosen leading slot,
at the actual measured first coordinate. -/
def Signal (U : Angle.Frame ι M key) (d : ℕ) (i : ι) (z w : ℕ) : Prop :=
  let a : Angle.Pair := ⟨z,w⟩
  key z = key w ∧ U.ok d a ∧ Angle.Highest U a i ∧ 3*M^2*(d:ℤ) < a.offset

/-- The omitted terms have total error at most E. -/
def Close (W E z w : ℕ) : Prop := w ≤ z + W + E ∧ z + W ≤ w + E

/-- Local slot estimate at fixed candidate displacement W.
The slack Q in W ≤ Q*X is the extended activity cap.
In applications E = Q*T, with T the largest non-giant weight.
N is the unexpanded length of the active node. -/
def Local (U : Angle.Frame ι M key) (d Q E N Z : ℕ) (i : ι) : Prop :=
  ∀ X W L : ℕ, 0 < X → X ≤ W → W ≤ Q*X → min X N ≤ L →
    ∀ S : Finset ℕ, (∀ x ∈ S, ∀ y ∈ S, x < y+L) →
      (∀ z ∈ S, ∃ w, Signal U d i z w ∧ Close W E z w) → S.card * Z ≤ L

/-- A large slot can only occur through a changed incoming top
trace. We will use top cutoffs covering all remaining errors. -/
def Beyond (U : Angle.Frame ι M key) (d R : ℕ) (i : ι) : Prop :=
  ∀ z w, Signal U d i z w → z + R < w

theorem signal_of_long {u v : RunRow} {j n t l : ℕ}
    (ht : t ≤ u.gaps) (hl : l ≤ v.gaps)
    (hj : j ∈ Angle.long U u v d n t l i)
    (hoff : 3*M^2*(d:ℤ) < (Angle.columns u v 0 t l).offset) :
    Signal U d i (Angle.point u j t) (Angle.point v j l) := by
  obtain ⟨-,he,hs,hh⟩ := mem_filter.mp hj
  refine ⟨he,Angle.menu_safe ht hl hs,hh,?_⟩
  change 3*M^2*(d:ℤ) < (Angle.point v j l:ℤ)-Angle.point u j t
  rw [Angle.shifted_mem ht,Angle.shifted_mem hl,add_sub_add_left_eq_sub]
  exact hoff

end Erdos1183.Terminal.Giant
