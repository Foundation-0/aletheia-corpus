import Erdos1183.WordTwice

/-! All pairs of coincident fine labels in the same row have one
common midpoint. For the coarser labels on the right endpoints,
the track costs add across digits. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


namespace Layout
variable {U : Layout} {a i j H M : ℕ} {X d : ℤ} {s r t : Finset ℕ} {u : ℕ → ℕ}


def posAt (X d : ℤ) (j : ℕ) := X+j*d
def distance (u : ℕ → ℕ) (j : ℕ) := (j:ℤ)-u j

structure Endpoints (U : Layout) (H a i M : ℕ) (X d : ℤ)
    (s : Finset ℕ) (u : ℕ → ℕ) : Prop where
  ha : a ≤ i
  hd : U.Band i d
  move : U.Moving H i M
  bound : ∀ j ∈ s, j ≤ M
  paired : ∀ j ∈ s, u j < j ∧
    U.plus H a i (posAt X d j) = U.plus H a i (posAt X d (u j))

namespace Endpoints
variable (h : U.Endpoints H a i M X d s u)

include h

theorem site (hj : j ∈ s) : U.Alias i (posAt X d j) (posAt X d (u j)) := by
  have he := h.paired j hj
  have h1 : (u j:ℤ) < j := by exact_mod_cast he.1
  have h2 : (j:ℤ) ≤ M := by exact_mod_cast h.bound j hj
  obtain ⟨hl,hu⟩ := h.hd.dist (Int.natCast_nonneg _) h1 h2 X
  exact h.move.detect h.ha hl hu (plus_V he.2)

theorem common {k : ℕ} (hj : j ∈ s) (hk : k ∈ s) : j + u j = k + u k := by
  have hD : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  have fit (m : ℕ) (hm : m ∈ s) :=
    Edge.fits_floor (X := X) (Y := d) (t := m) (r := u m) (M := M) hD
      (by omega) (by exact_mod_cast (h.paired m hm).1) (by exact_mod_cast h.bound m hm)
  have he (m : ℕ) (hm : m ∈ s) :=
    joint_aux ((key_eq.mp (h.paired _ hm).2).fine i h.ha
      (Nat.lt_of_succ_lt h.move.room) le_rfl)
  have hv := h.site hj
  have hh := Regular.common (h.move.valid hv.active) (fit j hj) (fit k hk)
    (fit j hj) (he j hj) (he k hk) hv.rough hv.nonwrap
  change (j:ℤ)+u j = (k:ℤ)+u k at hh
  exact_mod_cast hh

theorem lengths : Lengths s (distance u) M := by
  constructor
  · intro j hj
    have := (h.paired j hj).1
    unfold distance
    omega
  · intro j hj
    have := h.bound j hj
    unfold distance
    omega
  · intro j hj k hk hlt
    have := h.common hj hk
    unfold distance
    omega

theorem carrier {D : ℕ} (hD : 0 < D) :
    Carrier s (distance u) (fun j => posAt X d j / D) (fun j => posAt X d (u j)/D) M := by
  have fit (m : ℕ) (hm : m ∈ s) :=
    Edge.fits_floor (X := X) (Y := d) (t := m) (r := u m) (M := M)
      (by exact_mod_cast hD : (0:ℤ) < D)
      (by omega) (by exact_mod_cast (h.paired m hm).1) (by exact_mod_cast h.bound m hm)
  constructor
  · intro j hj k hk
    have hs := (fit j hj).slope (fit k hk)
    simpa only [Edge.h,Edge.g,Edge.fromFloor,cross,distance,Row.diff,posAt] using hs
  · intro j hj k hk
    have hc := (fit j hj).center (fit k hk) (by
      change (j:ℤ)+u j = (k:ℤ)+u k
      exact_mod_cast h.common hj hk)
    simpa only [Edge.w,Edge.fromFloor,mid,posAt] using hc

theorem upper {k : ℕ} (hj : j ∈ s) (hk : k ∈ s) :
    U.Q (i+1) (posAt X d j) = U.Q (i+1) (posAt X d k) := by
  have h1 := (h.paired j hj).1
  have h2 := (h.paired k hk).1
  have h3 := h.common hj hk
  have hm : Monotone (fun n => U.Q (i+1) (posAt X d n)) := by
    intro n m hnm
    apply Int.ediv_le_ediv (by exact_mod_cast U.pos (i+1))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) h.hd.pos.le)
  apply le_antisymm
  · rw [(h.site hj).upper]
    exact hm (show u j ≤ k by omega)
  · rw [(h.site hk).upper]
    exact hm (show u k ≤ j by omega)

end Endpoints
end Layout
end
end Erdos1183.Word
