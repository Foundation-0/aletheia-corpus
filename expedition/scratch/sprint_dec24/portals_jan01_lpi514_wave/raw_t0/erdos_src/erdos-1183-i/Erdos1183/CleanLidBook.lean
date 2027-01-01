import Erdos1183.CleanLidCells
import Erdos1183.CleanLidSetup

/-!
For each legal W key the charged opening candidates satisfy exactly
the encoded incidence requirements of the supermask grid.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J i n d m k : ℕ} {c : Cut} {f : Role}
    {x y : Sample P S L J} {w : P.KeysAt S J 0} {G Ω : Type*}
    [Fintype G] [DecidableEq G]
    (v : Setup P S L J n G) (r : v.First Ω) (R : Ω → Record)

set_option maxHeartbeats 650000 in
def track (hd : (i,d,(m,c),k,f) ∈ classes w L) :
    (v.grid r R).Track w (cell w L (i,d,(m,c),k,f)) (moment J) i Label := by
  have hs := slice v.batch hd
  let y := (witness hd).choose
  have hy := (witness hd).choose_spec
  have ht : i ≤ 2*J := (describe hy).1 ▸ v.short y
  have hu : J ≤ i := (describe hy).1 ▸ y.fresh
  refine {
    pos := hs.prepared.pos
    active := fun _ hx => active hx
    band := fun _ hx => (describe hx).1
    value := fun _ hx => congrArg (fun u => (budget u:ℝ)) (describe hx).1
    signs := ?_
    U := P.book
    H := P.top
    a := back i
    e := exacted J
    g := border i
    M := pad i
    n := m
    d := 2^(d+1)
    inc := burst i
    X := P.center ticket k
    Y := step ticket
    tag := fun _ => (0,0)
    t := tick k
    z := P.pair ticket
    test := hs.prepared.thresholds _ _ ht le_rfl (hu.trans (horizon_ge i))
    rows := hs.direct le_rfl (inventory_pos ..)
    m := P.mains ticket i m
    align := fun x hx => main_align (F := ticket) (x := x) (hs.height _ hx) (hs.size _ hx)
    same := fun _ _ _ _ _ _ h => main_match h
    nonzero := hs.positive
    step := hs.tier_step
    fit := ?_ }
  · intro x
    rw [← (describe hy).1]
    exact v.signs y x
  intro x hx
  change (_:ℝ) ≤ (2:ℝ)^(ticket x).1.n * _
  rw [hs.size x hx]
  exact hs.cost

def book (w : P.KeysAt S J 0) : (v.grid r R).Book w Header Label where
  classes := classes w L
  candidates := cell w L
  cover _ h := includes h
  bound := price v.batch w
  track := by
    rintro ⟨i,d,⟨m,c⟩,k,f⟩ hd
    let y := (witness hd).choose
    have hy := (witness hd).choose_spec
    exact Or.inr ⟨i,(describe hy).1 ▸ y.fresh,⟨v.track r R hd⟩⟩

end
end Erdos1183.World.Lid.Setup
