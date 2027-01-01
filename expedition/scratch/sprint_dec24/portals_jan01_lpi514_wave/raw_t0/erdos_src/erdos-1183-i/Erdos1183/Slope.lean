import Erdos1183.Chart

/-! Choosing linear slopes from either a second prescribed observation or
a repeat at two arbitrary sites of the row. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι : Type*} {M : ℕ}


namespace Chart
variable {U V : α → ℤ} {r : Chart ι M} {P : ℕ} {W J : ℤ}


theorem tdiff (r : Chart ι M) (i j : ι) : |r.t i-r.t j| ≤ (↑(2*M:ℕ) : ℤ) :=
  (abs_sub _ _).trans (by push_cast; linarith only [r.tb i,r.tb j])

theorem cdiff (r : Chart ι M) (i j : ι) : |r.c i-r.c j| ≤ (↑(2*M:ℕ) : ℤ) :=
  (abs_sub _ _).trans (by push_cast; linarith only [r.cb i,r.cb j])

def slopeCost (M : ℕ) := divCost (2*M) 2

theorem slope_from_next (hw : 0 < W) (hl : W ≤ P)
    (hu : Fixed s (fun x => modBin P W (J*U x))) {i : ι} (ht : r.t i ≠ 0)
    (he : Fixed s (fun x => r.lin P W J U V x i)) :
    Few s (fun x => modBin P W (J*V x)) (slopeCost M) := by
  have hi : |r.t i| ≤ (↑(2*M:ℕ):ℤ) := by have := r.tb i; omega
  apply few_divide hw hl ht hi
  intro x hx y hy
  have h := (ShortMod.of_bin hw (he x hx y hy)).sub (ShortMod.of_bin hw (hu x hx y hy))
  have hh : r.t i * (J*V x - J*V y) =
      J*r.atSite U V x i-J*r.atSite U V y i - (J*U x-J*U y) := by
    unfold atSite; ring
  rw [hh]
  exact h.mono (by push_cast; omega)

theorem slope_from_pair (hw : 0 < W) (hl : W ≤ P)
    {i j : ι} (ht : r.t i ≠ r.t j)
    (he : ∀ x ∈ s, r.lin P W J U V x i = r.lin P W J U V x j) :
    Few s (fun x => modBin P W (J*V x)) (slopeCost M) := by
  apply few_divide hw hl (sub_ne_zero.mpr ht) (r.tdiff i j)
  intro x hx y hy
  have h := (ShortMod.of_bin hw (he x hx)).sub (ShortMod.of_bin hw (he y hy))
  have hh : (r.t i-r.t j)*(J*V x-J*V y) =
      J*r.atSite U V x i-J*r.atSite U V x j -
      (J*r.atSite U V y i-J*r.atSite U V y j) := by unfold atSite; ring
  rw [hh]
  exact h.mono (by push_cast; omega)

variable [Fintype ι]

theorem linear_words (r : Chart ι M) (hw : 0 < W) (hl : W ≤ P)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (hv : Few s (fun x => modBin P W (J*V x)) k) :
    Few s (r.lin P W J U V) (k * linCost (Fintype.card ι) M) :=
  hv.after (fun _ hr he => r.linear hw hl (hu.restrict hr) he)

end Chart

end
end Erdos1183.Row
