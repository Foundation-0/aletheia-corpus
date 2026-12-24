import Init

/- Integer interface to the two restrictions in the report. The divisibility
   input and the pole bound are hypotheses here. -/
namespace WittBounds

def Strip (V : Nat → Nat → Nat → Prop) : Prop :=
  ∀ g t d, V g t d → 2*t < 3*g →
    3 ≤ g ∧ 4 ≤ t ∧ 8 ≤ d ∧ V (g-3) (t-4) (d-8)

theorem lower (V : Nat → Nat → Nat → Prop) (s : Strip V)
    (pole : ∀ g t d, V g t d → 2*g ≤ d)
    (g t d : Nat) (ok : V g t d) : 4*g ≤ 3*t ∧ 8*g ≤ 4*t + d := by
  by_cases h : 2*t < 3*g
  · obtain ⟨_,_,_,v⟩ := s g t d ok h
    have := lower V s pole (g-3) (t-4) (d-8) v
    omega
  · have := pole g t d ok
    omega
termination_by g

theorem poleWall (V : Nat → Nat → Nat → Prop) (s : Strip V)
    (pole : ∀ g t d, V g t d → 2*g ≤ d)
    (g t d : Nat) (ok : V g t d) (support : d ≤ t+g) :
    (7*g + 4)/5 ≤ t := by
  have := lower V s pole g t d ok
  omega

/-- Exponents of G,H,X with the desired bounds. -/
theorem realize (g : Nat) :
    ∃ a b c : Nat, 3*a + 2*b + c = g ∧
      4*a + 3*b + 2*c = (7*g + 4)/5 ∧
      8*a + 4*b + 2*c ≤ (7*g + 4)/5 + g := by
  let q := g / 5
  have : g%5=0 ∨ g%5=1 ∨ g%5=2 ∨ g%5=3 ∨ g%5=4 := by omega
  rcases this with h|h|h|h|h
  · exact ⟨q,q,0,by unfold q; omega⟩
  · exact ⟨q,q,1,by unfold q; omega⟩
  · exact ⟨q,q+1,0,by unfold q; omega⟩
  · exact ⟨q,q+1,1,by unfold q; omega⟩
  · exact ⟨q,q+2,0,by unfold q; omega⟩

theorem realizeFinite (g : Nat) :
    ∃ a b c : Nat, 3*a + 2*b + c = g ∧ 4*a + 3*b + 2*c = (4*g+2)/3 := by
  have : g%3=0 ∨ g%3=1 ∨ g%3=2 := by omega
  rcases this with h|h|h
  · exact ⟨g/3,0,0,by omega⟩
  · exact ⟨g/3,0,1,by omega⟩
  · exact ⟨g/3,1,0,by omega⟩

/-- Complete cap region, with integer witnesses. -/
theorem region (g t d : Nat) :
    (4*g ≤ 3*t ∧ 2*g ≤ d ∧ 8*g ≤ 4*t + d) ↔
      ∃ a b c : Nat, 3*a + 2*b + c = g ∧
        4*a + 3*b + 2*c ≤ t ∧ 8*a + 4*b + 2*c ≤ d := by
  constructor
  · intro h
    by_cases k : 2*t < 3*g
    · exact ⟨3*g-2*t,3*t-4*g,0,by omega⟩
    · exact ⟨0,g/2,g%2,by omega⟩
  · rintro ⟨a,b,c,h⟩
    omega

end WittBounds
#print axioms WittBounds.region
#print axioms WittBounds.lower
#print axioms WittBounds.poleWall
#print axioms WittBounds.realize
#print axioms WittBounds.realizeFinite
