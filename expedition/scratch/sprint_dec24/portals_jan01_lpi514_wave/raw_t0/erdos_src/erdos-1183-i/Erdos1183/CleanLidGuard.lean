import Erdos1183.CleanLidBipart
import Erdos1183.CleanLidStart

/-!
The physical one-epoch conclusion. A cap only needs its record
on each slab which the row actually meets. A late witness uses
no cap-record hypothesis at all.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n m : ℕ} {G Ω : Type*}
    [Fintype G] [DecidableEq G] [Fintype Ω]
    {v : Setup P S L J n G} {R : Ω → Record} {μ : Law Ω}
    {s : v.Shelf Ω} {hf : Funded P} {ρ : Law (Ω × v.Draws)}
    {a : Ω × v.Draws} {r : Ray}

def Shelf.Covers (s : v.Shelf Ω) (x : Ω) (g : G) {r : Ray} (hr : r.Fits P S) (m : ℕ) :=
  ∀ b : v.slab g, (hr.piece J (range r.n) (v.zone g b)).Nonempty →
    r ∈ (s.old x g b).rows r.i r.n m

namespace Passed
variable (h : v.Passed (s.kernel hf) R μ ρ) (ha : 0 < ρ.mass a)
include h ha

theorem side (g : G) (b : v.slab g) :
    (s.old a.1 g b).Safe J n (v.zone g b) (a.2 (.inr ⟨g,b⟩)) := by
  have he := Remote.Plane.Kernel.Success.support h (x := a.1) (y := a.2) ha
  exact s.safe hf (z := ⟨g,b⟩) (he.2.1 ⟨g,b⟩)

theorem witness (g : G) (hi : v.groups.band g ≤ r.i) (hu : r.i < 2*v.groups.band g)
    (hr : r.Fits P S) (hd : r.Deficient P) :
    ((damage (v.next R a) J r (r.witness P)).card:ℝ) ≤
      2*Remote.quota (Remote.witnessBudget r.i) n := by
  refine v.halves g hr hu _ hd.picked_sites.sub (R a.1) a.2
    (Remote.quota_nn (by unfold Remote.witnessBudget; positivity) _) ?_
  exact fun b _ => (h.side ha g b).witness hi hu hr hd

theorem cap (g : G) (hu : r.i < 2*v.groups.band g) (hr : r.Fits P S)
    (hc : s.Covers a.1 g hr m) :
    ((damage (v.next R a) J r (range r.n)).card:ℝ) ≤ 2*Remote.quota m n := by
  refine v.halves g hr hu _ Subset.rfl (R a.1) a.2
    (Remote.quota_nn (Nat.cast_nonneg m) _) ?_
  exact fun b hb => (h.side ha g b).cap (hc b hb)

end Passed
end
end Erdos1183.World.Lid.Setup
