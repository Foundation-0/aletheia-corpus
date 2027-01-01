import Erdos1183.TerminalRemoteWord
import Erdos1183.TerminalWordFibre
import Erdos1183.TreeVertical

/-! Horizontal rank counts with arbitrary vertical step.
The extra term sees exactly the same filter on its central start. -/

namespace Erdos1183.Word.Layout

open Finset Erdos1183.Terminal Erdos1183.Terminal.Neighbourhood Erdos1183.Trajectory
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {Y : Finset α}
variable {U : Layout} {a b c e H k j q i l bits step z w : ℕ}
variable {S : Finset ℕ} {v : RunRow} {D : Neighbourhood}

theorem Spaced.remote (T : Spaced U c e z v.gaps (projectionCost (j+1) v.gaps))
    (hs : AllStarts S wt Y v) (hpos : ∀ x, 0 < wt x) (hw : WidthLE ↥Y w)
    (hD : D = U.remoteBox a c v.step v.gaps)
    (ha : a ≤ c) (hc : c ≤ H) (hwidth : weight wt Y ≤ U.D c)
    (hk : 0 < k) (hq : ∀ n, 0 < n → n ≤ k*k*k → n ∣ q)
    (hguard : SquareLaw (U.key H a b i) (verticalPositions S (weight wt Y) v) k v.gaps v.step)
    (hm : 0 < v.gaps) (hl : T.family.height (weight wt Y) ≤ 2^l)
    (hb : PaletteBits (j+1) (Fintype.card T.family.Vector) (T.family.remoteCount j) l bits)
    (hh : D.Hits (verticalPositions S (weight wt Y) v) q
      (latticeRadius w (D.errorSize k)) (U.W H e) v.gaps v.step j step) :
    LightCap wt Y (fibreCost k (trajectoryCost T bits step)) ∧
      ∀ X : Finset ℕ, ((Tree.traces Y).filter fun I => weight wt I ∈ X).card ≤
        X.card*fibreCost k 1 +
        (rareCenters D S (weight wt Y) v q (pairRadius (D.errorSize k)) ∩ X).card*
          fibreCost k (trajectoryCost T bits step) := by
  have hdiam : ∀ x ∈ verticalPositions S (weight wt Y) v,
      ∀ y ∈ verticalPositions S (weight wt Y) v, ((x:ℤ)-y).natAbs ≤ weight wt Y :=
    fun _ hx _ hy => verticalPositions_diameter hx hy
  have hsq := guard_remote ha hc
    (fun x hx y hy => (hdiam x hx y hy).trans hwidth) hguard
  rw [← hD] at hsq
  have htr := hh.remote (α := ↥Y) (T.cut hc) hm hwidth hdiam hl hb
  exact ⟨(hs.main_count hsq hk hpos hq hw htr).1,hs.filtered_count hsq hk hpos hq hw htr⟩

end
end Erdos1183.Word.Layout
