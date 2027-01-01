import Erdos1183.WorldRenew
import Erdos1183.WorldOpen
import Erdos1183.WorldModel

/-! The retained and newly generated variables give a post-opening
reference with the same exterior. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable [Fintype Ω] {R : Ω → Record} {μ ν : Law Ω} {k : v.First Ω}
namespace Division
variable {v} (d : v.Division k R μ A B)
    {a b : Ω} {c : ℝ} {ρ : Law (Ω × v.Draws)}

def advance (d : v.Division k R μ A B) (hb : B ≤ J) (hl : P.B < B)
    (m : P.Model S A B D J J R μ c) (h : v.Passed k R μ ρ) :
    P.Model S A B D J (nextEpoch J) (v.next R) ρ (c + openFee B J) where
  ext := m.ext
  old := m.old × v.History
  addr := m.addr ⊕ v.Extra
  display := v.opening d.fresh d.saved m.display hb hl
  against := by
    have he := v.feed_law d.fresh d.saved m.display
    have hh := d.renew hb h m.against
    change P.Against S A B (v.next R) ρ (v.feed d.fresh d.saved m.display).law _
    rw [he]
    exact hh

end Division
end
end Erdos1183.World.Lid.Setup
