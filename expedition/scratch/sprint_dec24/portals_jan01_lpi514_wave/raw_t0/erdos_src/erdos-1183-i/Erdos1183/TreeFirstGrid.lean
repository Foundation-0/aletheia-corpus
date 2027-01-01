import Erdos1183.TreeFirstKey

/-! The coarse clock suffices also for the incoming grid, without
lifting the label threshold to the later clock. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {H d B e n m k L Q τ J K z r t : ℕ} {v : Kit H} {A : Address} {S : Finset ℕ}
open Terminal.Conic

theorem early_grid {u w l : ℕ} {a₀ : Recipe.Tuning} (h : a₀.Large n u w l)
    (he : Reach e (gridReach (idx n)))
    (ht : ∀ d, 0 < d → RowBound (s.P.shifts R.wt) d (a₀.B*lg n))
    (hh : Few v.book m e s.P R.wt (u*lg n)) :
    GridTests (s.P.shifts R.wt) (side u (lg n)) (depth u (lg n)) (a₀.B*lg n) := by
  refine ⟨ht,?_⟩
  intro a d x hd _ hr
  obtain ⟨j,_,hj⟩ := hh
  let A := s.P.base+j
  let X := (s.P.shifts R.wt).image (A+·)
  let T := depth u (lg n)
  have hg : 2 ≤ gridReach (idx n) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ 256*(idx n+10))
  have hR := v.ready m (show 0 < gridReach (idx n) by omega) hg he he
  have hm := Clock.broad (M := side u (lg n)) (n := n) (Nat.div_le_self _ _)
  have hu : side u (lg n) ≤ T := Nat.le_mul_of_pos_left _ (by decide)
  have hl : Rectangle X (A+a) d x T T := by
    intro i hi
    rw [Nat.add_assoc]
    exact row_shift (fun _ hy => mem_image_of_mem _ hy) (hr i hi)
  refine collide hR.frame hm (side_room h) hu hd hl ?_ (hj.trans (labels h))
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨r,hr,?_⟩
  unfold Remote.labels A
  congr 1
  omega

end
end Erdos1183.Tree.Compare.Clock

