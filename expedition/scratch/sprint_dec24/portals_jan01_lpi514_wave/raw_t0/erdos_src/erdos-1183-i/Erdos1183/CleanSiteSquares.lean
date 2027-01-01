import Erdos1183.CleanSiteRequest
import Erdos1183.TreePieceSquares

/-! The square estimate covers every list of disjoint small
squares simultaneously, and the single square in a padded patch. -/

namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open scoped Classical
noncomputable section

variable {P : World} {S Y : Finset ℕ} {t C H J N B L x n i k d : ℕ}
    {v : Kit H} {w : ℕ → Bool} {b : Bool}

open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Erdos1183.Terminal.Run.Recipe.Tuning
variable {τ : ℕ}

theorem square_charge (hc : Y.card = k*(Rect.side d * Rect.side d)) :
    2^squareTime d * (Rect.cost d*k) ≤ 2*Y.card := by
  have ht : 2^squareTime d ≤ Rect.width d := Nat.pow_le_pow_right
    (by decide) (show d^2/64 ≤ d^2/16 by omega)
  have hh : Rect.width d * Rect.cost d ≤ Rect.side d * Rect.side d :=
    Nat.mul_div_le _ _
  calc
    _ = k*(2^squareTime d * Rect.cost d) := by ring
    _ ≤ k*(Rect.side d * Rect.side d) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ ht).trans hh)
    _ ≤ _ := by omega

theorem square (z : P.State S C (t+1)) (hf : Solvent P.B) (hz : P.shift = 0)
    (hr : SquareStep P.B d) (ht : squareTime d < P.day (t+1))
    (hs : Y ⊆ S) (hc : Y.card = k*(Rect.side d * Rect.side d))
    (hy : ∀ a ∈ Y, ∀ b ∈ Y, |(a:ℤ)-b| ≤ 4*(P.book.D d:ℤ)) :
    z.law.P {a | ∀ x ∈ Y, (z.read a).output P (P.day t) x = w x} *
      2^(Rect.cost d*k) ≤ 1 :=
  site_quote z hf hz hr.active ht hs
    (hr.distinct P.large P.kit P.top hy) (square_charge hc)

variable (z : P.State S C (t+1)) (hf : Solvent P.B) (hz : P.shift = 0)
    (hs : range (N+1) ⊆ S) (ht : endSites N < P.day (t+1))
    (hr : ∀ n ≥ L, SiteRoom P.B B n)

include hf hz hs ht hr

theorem localSets :
    Pieces.LocalSets z.law (fun a => (z.read a).output P (P.day t)) N L := by
  intro n hn x hx b k _ _ Y hy hc
  have hp := before_end (show n ≤ N+1 by omega) ht
  have ha : ∀ a ∈ Y, ∀ b ∈ Y, |(a:ℤ)-b| ≤ 4*(P.book.D (idx n+1):ℤ) := by
    have hd : n ≤ P.book.D (idx n+1) := place_local P.kit le_rfl
    intro a va c vc
    have h₁ := diameter x n a (hy va) c (hy vc)
    have h₂ := diameter x n c (hy vc) a (hy va)
    exact abs_le.mpr (by omega)
  have h := square z hf hz (hr n hn).localStep hp.1
    (hy.trans ((window_sub hx).trans hs)) hc ha (w := fun _ => b)
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right (z.law.P_mono ?_) (by positivity)
  exact fun ω hω y hy => (mem_filter.mp (hω hy)).2

theorem quoted (hv : P.book = v.book) :
    Rect.quoted v N L (fun a => (z.read a).output P (P.day t)) z.law := by
  intro n hn x hx b Y hy hc
  rw [← hv] at hy
  have hp := before_end (show n ≤ N+1 by omega) ht
  have ha : ∀ a ∈ Y, ∀ b ∈ Y, |(a:ℤ)-b| ≤ 4*(P.book.D (padAt n):ℤ) := by
    have hd : n ≤ P.book.D (padAt n) := place_local P.kit (hr n hn).reach
    intro a va c vc
    have h₁ := abs_le.mp (mem_filter.mp (hy va)).2
    have h₂ := abs_le.mp (mem_filter.mp (hy vc)).2
    exact abs_le.mpr (by omega)
  have hu : Y ⊆ S := fun _ hm => hs (mem_filter.mp (hy hm)).1
  have h := square z hf hz (hr n hn).padStep hp.2.1 hu
    (k := 1) (by rw [one_mul,hc]) ha (w := fun _ => b)
  rw [mul_one] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right (z.law.P_mono ?_) (by positivity)
  exact fun ω hω y hy => (mem_filter.mp (hω hy)).2

end
end Erdos1183.World.Scan
