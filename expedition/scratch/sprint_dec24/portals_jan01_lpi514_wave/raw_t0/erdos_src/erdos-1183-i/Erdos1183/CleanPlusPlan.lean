import Erdos1183.CleanPlusRows
import Erdos1183.CleanPlusBits
import Erdos1183.CleanPlusMotion

/-! The usual layout and the first sign projection share a
single threshold beyond which both supply the row geometry.
The ordinary word itself has the smaller of the two loads. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

structure PlusRoom (v : Kit H) (τ : ℕ) (A : Setup F) (n : ℕ) : Prop where
  moved : Travel H (back (τ+1)) (τ+1) A.denom n
  load : Layout.signLoad v.book (back (τ+1)) (idx n+1) ≤ 2^units (lg n) F.R

theorem plus_room (v : Kit H) (τ : ℕ) (A : Setup F) :
    ∀ᶠ n in atTop, PlusRoom v τ A n := by
  filter_upwards [travel H (back (τ+1)) (τ+1) (show 0 < A.denom by have := A.early; omega),
    raw_bits v (back (τ+1)) F.positive.2.2.2.2.2.1] with n h h'
  exact ⟨h,h'⟩

namespace PlusRoom
variable (h : PlusRoom v τ A n)
include h

theorem height (ht : border (idx (N+1)) ≤ m) (hn : n ≤ N+1) :
    idx n+2 ≤ m := by
  have hh := h.moved.first
  have hi : idx n ≤ idx (N+1) := lg_mono (lg_mono hn)
  have hd : idx n+2 ≤ idx n*2 := by omega
  exact hd.trans ((Nat.mul_le_mul_left _ (by omega : 2 ≤ lg (idx n)+2)).trans
    ((border_mono hi).trans ht))

theorem layout (ht : border (idx (N+1)) ≤ m) (hn : n ≤ N+1) :
    F.LayoutFits v.book m (idx n+1) (2^A.lower n) n := by
  have hh := h.height ht hn
  refine ⟨by omega,place_local v le_rfl,(first_bits _ _ _).trans h.load,?_⟩
  intro d hd he hu
  obtain ⟨j,_,_,hb,hm⟩ := h.moved.band v hh d hd he hu
  exact ⟨j,hb,hm⟩

theorem geometry (ht : border (idx (N+1)) ≤ m) (hn : n ≤ N+1) (s : ℤ) (x : ℕ) :
    Profile.Geometry F (fun y : ℕ => v.book.plus m (back (τ+1)) (τ+1) (s+y))
      (interval x n) n (2^A.lower n) (Layout.signLoad v.book (back (τ+1)) (idx n+1)) := by
  have hh := h.height ht hn
  exact Layout.sign_geometry (by omega) (place_local v le_rfl) h.load
    (h.moved.band v hh) s x

end PlusRoom

end
end Erdos1183.World.Scan
