import HarnessLisp.UnaryPadding

/-! A stateful interpretation by several unary applications. A pair
    can be observed without naming any distinguished unary index. -/
namespace HarnessLisp.Unary.Protocol
open DataFlow RichTree RichTree.X TreeOrder

def Split (U : Graph) (z a b : X) : Prop :=
  ∃ r, U z z r ∧ U r z a ∧ U r r b

structure Builder (U : Graph) where
  join : X → X
  total : Total join
  split : ∀ a b, Split U (join (cell a b)) a b

def packet (U : Graph) (p x s w : X) : Prop :=
  ∃ z k m, U p x z ∧ Split U z k m ∧ (if s = nil then U k k w else U m (prev s) w)

def unpack (U : Graph) (w y t : X) : Prop :=
  ∃ d a b, Split U w y d ∧ Split U d a b ∧ (if a = b then nil else next b) = t

def run (U : Graph) : Run :=
  fun s p x y t => ∃ w, packet U p x s w ∧ unpack U w y t

variable {U : Graph}

theorem unique (u : Godel U) {p x y z : X} (a : U p x y) (b : U p x z) : y = z := by
  obtain ⟨_, hf, e⟩ := u.1
  exact DataFresh.unique_output hf ((e ..).mp a) ((e ..).mp b)

theorem split_unique (u : Godel U) {z a b c d : X}
    (l : Split U z a b) (r : Split U z c d) : a = c ∧ b = d := by
  obtain ⟨_, f, g, h⟩ := l
  obtain ⟨_, i, j, k⟩ := r
  cases unique u f i
  exact ⟨unique u g j, unique u h k⟩

end HarnessLisp.Unary.Protocol
