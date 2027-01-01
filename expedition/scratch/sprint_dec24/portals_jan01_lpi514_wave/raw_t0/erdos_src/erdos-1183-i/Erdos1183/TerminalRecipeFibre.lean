import Erdos1183.TerminalPlan
import Erdos1183.TreeWordTests

/-! The single test of a local band counts all traces, including
duplicated ranks. Only the rare term pays for the full fibre cost. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Tree.Remote Word Neighbourhood
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {S X : Finset ℕ} {Y : Finset α}
variable {R : Plan} {σ : Scope} {U : Layout} {v : RunRow}
variable {M H e a l w k C : ℕ}

structure Single (U : Layout) (S : Finset ℕ) (M H e a l w k C : ℕ) (v : RunRow)
    (R : Plan) (σ : Scope) where
  F : Fibre U S M H e a l w k v
  small : F.fee ≤ R.rank
  ordinary : (success S M [v]).card * 2^v.gaps ≤ C * max M σ.L
  rare : F.centers.card * 2^v.gaps * F.fee ≤ C * max M σ.L
  base : C * (fibreCost k 1 + 1) ≤ R.base

theorem Single.count (h : Single U S (weight wt Y) H e a l w k C v R σ)
    (hx : X ⊆ S) (hs : AllStarts X wt Y v) (hp : ∀ x, 0 < wt x) (hw : WidthLE ↥Y w) :
    LightCap wt Y R.rank ∧
    (Tree.traces Y).card * 2^v.gaps ≤ R.base * max (weight wt Y) σ.L := by
  have hs' : AllStarts S wt Y v := fun Z hz => (hs Z hz).trans hx
  obtain ⟨hcap,hcount⟩ := h.F.scale.remote (b := l) (i := 0) hs' hp hw rfl h.F.ha h.F.hc
    h.F.width h.F.positive h.F.divides h.F.guards h.F.long h.F.upper h.F.palette h.F.hits
  refine ⟨fun j => (hcap j).trans h.small,?_⟩
  let W := success S (weight wt Y) [v]
  have hh : ((Tree.traces Y).filter fun I => weight wt I ∈ W) = Tree.traces Y := by
    apply filter_eq_self.mpr
    intro I hi
    refine mem_success.mpr ⟨weight_mono _ (Tree.mem_traces.mp hi).1,?_⟩
    intro u hu
    rw [show u = v by simpa using hu]
    exact hs' I hi
  have ht := hcount W
  rw [hh] at ht
  have ht' : (Tree.traces Y).card ≤ W.card*fibreCost k 1 + h.F.centers.card*h.F.fee :=
    ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inter_subset_left)) _)
  refine (Nat.mul_le_mul_right _ ht').trans ?_
  rw [add_mul,mul_right_comm W.card,mul_right_comm h.F.centers.card]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ h.ordinary) h.rare).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ h.base)
  exact le_of_eq (by ring)

def SingleTests (U : Layout) (S : Finset ℕ) (H e a l w k C : ℕ) (R : Plan) (σ : Scope) :=
  ∀ v, R.Main v → ∀ M, M < σ.M → Nonempty (Single U S M H e a l w k C v R σ)

theorem SingleTests.inputs (h : SingleTests U S H e a l w k C R σ)
    (hx : X ⊆ S) (hp : ∀ x, 0 < wt x) (hw : WidthLE α w)
    (ha : ∀ d, R.Allowed d → AntichainBound wt d R.Q R.h σ.h σ.p) :
    R.Inputs σ wt X := by
  refine ⟨hp,ha,?_⟩
  intro Y v hv hm hs
  obtain ⟨t⟩ := h v hv _ hm
  refine t.count hx hs hp ?_
  intro Z hz
  have hu : Anti (Tree.extend Z) := by
    intro x y hx' hy' hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
    exact congrArg Subtype.val (hz hu hv hxy)
  rw [← Terminal.extend_card]
  exact hw _ hu

end
end Erdos1183.Terminal.Run
