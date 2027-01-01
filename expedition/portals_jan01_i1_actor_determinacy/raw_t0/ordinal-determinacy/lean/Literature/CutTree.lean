import Literature.Table
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback
namespace CutTree
variable {E S O : Z}


/-- One legal continuation retains exactly one side of a cut.
The possible states may include multiple codes for the same history. -/
def side (K E s t A : Z) :=
  ∀ a ∈ K, pair t a ∈ E ↔ pair s a ∈ E ∧ a ∈ A

def other (K E s t A : Z) :=
  ∀ a ∈ K, pair t a ∈ E ↔ pair s a ∈ E ∧ a ∉ A

def moves (K C X R E : Z) :=
  ∀ s ∈ C, ∀ A ∈ X, ∃ t ∈ C, pair s t ∈ R ∧ (side K E s t A ∨ other K E s t A)

def wins (D K C O R E : Z) :=
  ∀ a ∈ K, ∀ q ∈ D, IsFunc O C q →
    ¬ ∀ i ∈ O, ∀ j ∈ O, Search.Code.Succ i j → ∀ s ∈ C, ∀ t ∈ C,
      pair i s ∈ q → pair j t ∈ q → pair s t ∈ R ∧ pair s a ∈ E

def game (D K C X O R E : Z) :=
  (∃ s ∈ C, ∀ a ∈ K, pair s a ∈ E) ∧ moves K C X R E ∧ wins D K C O R E

def Available (D K : Z) :=
  ∃ R ∈ D, ∃ E ∈ D, game D K (Cantor D) (powers D K) omegaZ R E

theorem code {α : Type} (k c z o r e : α) :
    Expressible (fun D v => game D (v k) (v c) (v z) (v o) (v r) (v e)) := by
  unfold game
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · unfold moves side other
    firstOrder
  unfold wins Search.Code.Succ
  firstOrder

theorem into (h : Hull H D) (k : K ∈ H) (c : Cantor D ∈ H)
    (l : powers D K ∈ H) (o : omegaZ ∈ H) (a : Available D K) :
    ∃ R ∈ H, ∃ E ∈ H, game D K (Cantor D) (powers D K) omegaZ R E := by
  have p : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ E ∈ W, game W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) E) := by
    apply Expressible.bound
    exact code _ _ _ _ _ _
  obtain ⟨R,r,t⟩ := h.reflect p ![K,Cantor D,powers D K,omegaZ]
    (by intro i; fin_cases i; exact k; exact c; exact l; exact o) a
  refine ⟨R,r,?_⟩
  exact h.reflect (code (some (0 : Fin 5)) (some 1) (some 2) (some 3) (some 4) none)
    ![K,Cantor D,powers D K,omegaZ,R]
    (by intro i; fin_cases i; exact k; exact c; exact l; exact o; exact r) t

end CutTree

end Pullback

end
end UniversalDet.Literature
