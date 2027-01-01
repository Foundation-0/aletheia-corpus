import Erdos1183.TerminalWordGuard
import Erdos1183.TerminalMainSites

/-! Concrete FIBRE assembly at a slow-key cutoff for the fair law
and a separately chosen early epoch for the trajectory law. -/

namespace Erdos1183.Word.Layout

open Finset Erdos1183.Terminal Erdos1183.Terminal.Neighbourhood Erdos1183.Trajectory
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {Y : Finset α}
variable {U : Layout} {a b c e H k j q i l bits step z w : ℕ}
variable {S : Finset ℕ} {v : RunRow} {D : Neighbourhood}

def trajectoryCost {M N : ℕ} (T : Spaced U H e z M N)
    (bits step : ℕ) :=
  2^(bits * bundleSize (Fintype.card T.family.Vector) bits (step+1))

theorem Spaced.fibre (T : Spaced U H e z v.gaps (projectionCost (j+1) v.gaps))
    (hs : AllStarts S wt Y v) (hpos : ∀ x, 0 < wt x) (hw : WidthLE ↥Y w)
    (hD : D = U.differenceBox a c v.step v.gaps)
    (ha : a ≤ c) (hc : c < H) (hr : v.gaps+1+1 < U.R c)
    (hg : U.P c ≠ 1 → (U.slot c).Separate (v.gaps+1+1)) (hd : v.step ≤ U.D c)
    (hwidth : weight wt Y ≤ v.step)
    (hk : 0 < k) (hq : ∀ n, 0 < n → n ≤ k*k*k → n ∣ q)
    (hguard : SquareLaw (U.key H a b i) (verticalPositions S (weight wt Y) v) k v.gaps v.step)
    (hm : 0 < v.gaps) (hl : T.family.height (weight wt Y) ≤ 2^l)
    (hb : PaletteBits (j+1) (Fintype.card T.family.Vector) (T.family.count j) l bits)
    (hh : D.Hits (verticalPositions S (weight wt Y) v) q
      (latticeRadius w (D.errorSize k)) (U.W H e) v.gaps v.step j step) :
    LightCap wt Y (fibreCost k (trajectoryCost T bits step)) ∧
      (Tree.traces Y).card ≤ (success S (weight wt Y) [v]).card*fibreCost k 1 +
        (rareCenters D S (weight wt Y) v q (pairRadius (D.errorSize k))).card*
          fibreCost k (trajectoryCost T bits step) := by
  have hdiam : ∀ x ∈ verticalPositions S (weight wt Y) v,
      ∀ y ∈ verticalPositions S (weight wt Y) v, ((x:ℤ)-y).natAbs ≤ weight wt Y :=
    fun _ hx _ hy => verticalPositions_diameter hx hy
  have hsq := guard_square ha hc hr hg hd
    (fun x hx y hy => (hdiam x hx y hy).trans hwidth) hguard
  rw [← hD] at hsq
  exact hs.main_count hsq hk hpos hq hw (hh.input T.covers hm hdiam hl hb)

end
end Erdos1183.Word.Layout
