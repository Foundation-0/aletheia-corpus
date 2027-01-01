import Erdos1183.TerminalShortFibre
import Erdos1183.TerminalPlan

/-! Single tests use a fixed ordinary coefficient and an explicit
rare fee. The light rank cap is supplied independently. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Word Neighbourhood
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {S X : Finset ℕ} {Y : Finset α}
variable {R : Plan} {σ : Scope} {U : Layout} {v : RunRow}
variable {M H a l k C : ℕ}

structure ShortSingle (U : Layout) (S : Finset ℕ) (M H a l k C : ℕ) (v : RunRow)
    (R : Plan) (σ : Scope) where
  F : ShortFibre U S M H a l k v
  ordinary : (success S M [v]).card * 2^v.gaps ≤ C * max M σ.L
  rare : F.centers.card * 2^v.gaps * R.rank ≤ C * max M σ.L
  base : C * (fibreCost k 1 + 1) ≤ R.base

def ShortTests (U : Layout) (S : Finset ℕ) (H a l k C : ℕ) (R : Plan) (σ : Scope) :=
  ∀ v, R.Main v → ∀ M, M < σ.M → Nonempty (ShortSingle U S M H a l k C v R σ)

theorem ShortSingle.count (h : ShortSingle U S (weight wt Y) H a l k C v R σ)
    (hx : X ⊆ S) (hs : AllStarts X wt Y v) (hp : ∀ x, 0 < wt x)
    (hr : LightCap wt Y R.rank) :
    (Tree.traces Y).card * 2^v.gaps ≤ R.base * max (weight wt Y) σ.L := by
  let W := success S (weight wt Y) [v]
  have hh : ((Tree.traces Y).filter fun I => weight wt I ∈ W) = Tree.traces Y := by
    apply filter_eq_self.mpr
    intro I hi
    refine mem_success.mpr ⟨weight_mono _ (Tree.mem_traces.mp hi).1,?_⟩
    intro u hu
    rw [show u = v by simpa using hu]
    exact (hs I hi).trans hx
  have ht := h.F.count hs hx hp hr W
  rw [hh] at ht
  have ht' : (Tree.traces Y).card ≤ W.card*fibreCost k 1 + h.F.centers.card*R.rank :=
    ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inter_subset_left)) _)
  refine (Nat.mul_le_mul_right _ ht').trans ?_
  rw [add_mul,mul_right_comm W.card,mul_right_comm h.F.centers.card]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ h.ordinary) h.rare).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ h.base)
  exact le_of_eq (by ring)

end
end Erdos1183.Terminal.Run
