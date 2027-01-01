import HarnessLisp.UnaryProtocol

/-! A variant of the protocol with a fixed snapshot numbering. An input
    snapshot selects a stream position. The output snapshot counts steps
    of self-application up to the first stationary point. -/
namespace HarnessLisp.Unary.Stream
open DataFlow RichTree RichTree.X TreeOrder Protocol

inductive At (U : Graph) : X → X → X → Prop where
  | zero {z k m w} : Split U z k m → U k k w → At U z nil w
  | step {z k m s w} : Split U z k m → At U m s w → At U z (next s) w

inductive Count (U : Graph) : X → X → Prop where
  | zero {q} : U q q q → Count U q nil
  | step {q b t} : U q q b → b ≠ q → Count U b t → Count U q (next t)

def run (U : Graph) : Run :=
  fun s p x y t => ∃ z w q, U p x z ∧ At U z s w ∧ Split U w y q ∧ Count U q t

end HarnessLisp.Unary.Stream
