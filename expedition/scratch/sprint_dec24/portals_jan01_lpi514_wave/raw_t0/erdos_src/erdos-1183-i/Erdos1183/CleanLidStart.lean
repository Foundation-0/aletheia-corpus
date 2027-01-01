import Erdos1183.CleanLidEntry
import Erdos1183.CleanLidEarly
import Erdos1183.CleanLidReport

/-!
Actual physical opening. The same law admits each new row and
limits the supermask hits on every early auxiliary witness.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n : ℕ} {G Ω β Ξ Y ι : Type*}
    [Fintype G] [DecidableEq G] [Fintype Ω]
    (v : Setup P S L J n G) {k : v.First Ω} {R : Ω → Record} {μ : Law Ω}

abbrev Passed (k : v.First Ω) (R : Ω → Record) (μ : Law Ω) (ρ : Law (Ω × v.Draws)) :=
  k.Success (v.path R) names μ (earlyTest P S J n) ρ

theorem start [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (k : v.First Ω) (fees : Fees P) (hn : n ≤ 32*(lg J+1))
    (a : ∀ w, ∀ h : List (Sample P S L J), h.length = moment J → (v.grid k R).present w h →
      Nonempty (Lid.Prior P S L J R μ h β Ξ Y ι)) :
    ∃ ρ, v.Passed k R μ ρ :=
  v.execute k (fees.witnesses S v.batch.tested hn) a

variable {v} {ρ : Law (Ω × v.Draws)} {a : Ω × v.Draws}

theorem Passed.legal (h : v.Passed k R μ ρ)
    (hw : ∀ x, 0 < μ.mass x → (R x).Legal P S)
    (ha : 0 < ρ.mass a) : (v.next R a).Legal P S := by
  have he := Remote.Plane.Kernel.Success.support h (x := a.1) (y := a.2) ha
  exact v.legal _ _ (hw _ he.1)

theorem Passed.early (h : v.Passed k R μ ρ)
    (ha : 0 < ρ.mass a) {r : Ray} (hl : Live P J r.i)
    (hr : r.Fits P S) (hd : r.Deficient P) :
    (((r.witness P).filter fun j => (v.next R a).super J (r.point j)).card:ℝ) ≤
      Remote.quota (Remote.witnessBudget r.i) n := by
  have he := Remote.Plane.Kernel.Success.support h (x := a.1) (y := a.2) ha
  have hh := early_kept he.2.2.2 hl hr hd
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hh
  intro j hj
  obtain ⟨ht,hj⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨ht,?_⟩
  have hu := (mem_range.mp (hd.picked_sites.sub ht)).le.trans hr.bound
  rw [hr.name_at hu]
  exact v.test _ _ (hr.legal j hu) hj none

end
end Erdos1183.World.Lid.Setup
