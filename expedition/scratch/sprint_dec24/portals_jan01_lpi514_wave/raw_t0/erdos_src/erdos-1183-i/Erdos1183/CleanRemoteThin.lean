import Erdos1183.CleanRemoteCross
import Erdos1183.CleanRemoteScale

/-! One list of exceptional starts suffices before any of the
tested colours, shifts or successful words are fixed. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal Compare.Clock Filter
open scoped Classical
noncomputable section

variable {H H₀ B c n m e x y j : ℕ} {p : Kit H} {v u : RunRow}

def thinList (p : Kit H) (m e B n : ℕ) (v u : RunRow) : Finset ℕ :=
  (zone p m e B (n-1)).thinStarts n v u

theorem thinList_mem (hj : j < n) (hx : x ∈ v.sites j) (hy : y ∈ u.sites j)
    (ht : ((zone p m e B (n-1)).slots n).thin x y) :
    j ∈ thinList p m e B n v u :=
  (zone p m e B (n-1)).thinStarts_mem hj hx hy ht

theorem thinList_card (h : Good H₀ B c n (uAt n) (wAt n) e (padAt n))
    (hv : v.gaps ≤ lg n) (hu : u.gaps ≤ lg n) (p : Kit H) (m : ℕ) :
    (thinList p m e B n v u).card*(2^wAt n)^24 ≤ n := by
  let T := zone p m e B (n-1)
  let D := limit B n * ((lg n+1)*(lg n+1)*128)
  have hd : 0 < D := by unfold D limit; positivity
  have hn : 1 ≤ n := by
    by_contra! hn
    have := h.epoch
    simp [show n = 0 by omega,lg] at this
  have ht : T.near.card ≤ limit B n := by
    change (middle p m e B (n-1+1)).card ≤ limit B n
    rw [Nat.sub_add_cancel hn]
    exact middle_card ..
  have hw := T.thinStarts_count (Z := D*(2^wAt n)^24)
    (fun _ hi => thin_scale h hi) n v u
  refine Nat.le_of_mul_le_mul_left ?_ hd
  calc
    _ = (T.thinStarts n v u).card*(D*(2^wAt n)^24) := by unfold thinList T; ring
    _ ≤ _ := hw
    _ ≤ limit B n*((lg n+1)*(lg n+1)*(128*n)) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.succ_le_succ hv) (Nat.succ_le_succ hu)))
    _ = D*n := by unfold D; ring

theorem thinList_late (B : ℕ) : ∀ᶠ n in atTop, ∀ J, idx n ≤ 2*J → J ≤ idx n →
    ∀ {H : ℕ} (p : Kit H) (m : ℕ) {v u : RunRow}, v.gaps ≤ lg n → u.gaps ≤ lg n →
      (thinList p m (Time.exacted J) B n v u).card*(2^wAt n)^24 ≤ n := by
  filter_upwards [Compare.Clock.good 0 B 1] with n hn
  intro J hj hj' H p m v u hv hu
  exact thinList_card (hn J hj hj') hv hu p m

end
end Erdos1183.Tree.Remote
