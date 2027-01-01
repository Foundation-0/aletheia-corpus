import Goldberg.LayerLaw

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

def gameRules (U w o X B I P E G : Z) :=
  adjoinLaw X I P E G ∧
  ∀ F ∈ U, IsFunc B w F →
    (∃ c ∈ X, firstLaw U w o X I E G F c) ∧
    ∃ S ∈ U, IsFunc X X S ∧ ∃ c ∈ X, secondLaw U w o X I P E G F S c

theorem gameRules_code (w o x b i p e g : α) :
    Expressible (fun U v => gameRules U (v w) (v o) (v x) (v b) (v i) (v p) (v e) (v g)) := by
  unfold gameRules
  apply Expressible.conj
  · unfold adjoinLaw indicates; firstOrder
  apply Expressible.univ
  apply Expressible.impl (Expressible.mapping _ _ _)
  apply Expressible.conj
  · apply Expressible.bounded
    exact firstLaw_code _ _ _ _ _ _ _ _
  apply Expressible.bound
  apply Expressible.conj (Expressible.mapping _ _ _)
  apply Expressible.bounded
  exact secondLaw_code _ _ _ _ _ _ _ _ _ _

def directs (U w o X I P E G : Z) :=
  IsFunc X I P ∧ (∀ i ∈ I, ∃ x ∈ X, pair x i ∈ P) ∧
  IsFunc X E G ∧ (∀ A ∈ E, ∀ i ∈ A, i ∈ I) ∧
  ∃ B ∈ U, hasBoard U X w B ∧ gameRules U w o X B I P E G

theorem directs_code (w o x i p e g : α) :
    Expressible (fun U v => directs U (v w) (v o) (v x) (v i) (v p) (v e) (v g)) := by
  unfold directs
  apply Expressible.conj (Expressible.mapping _ _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj (Expressible.mapping _ _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  exact (hasBoard_code _ _ _).conj (gameRules_code _ _ _ _ _ _ _ _)

theorem Window.reading (d : Window D U) (r : I.IsOrdinal) (p : P ∈ U) (g : G ∈ U)
    (q : directs U omegaZ ∅ (Cantor D) I P E G) : ReadingLaws D I P (ev G) := by
  obtain ⟨a,t,b,s,B,c,k,l,h⟩ := q
  obtain rfl := d.position_eq c k
  have m := d.model
  have y := d.old g
  refine ⟨m,r,⟨d.old p,a,?_⟩,by model,fun _ i _ j => s _ (value b i) _ j,
    (adjoinLaw_iff a b).mp l,?_,?_⟩
  · intro i u
    obtain ⟨_,v,z⟩ := t _ u
    exact im_iff.mpr ⟨_,v,ev_eq (isFunc_iff.mp a).2.1 z⟩
  · intro σ u
    have f := strategy_graph m σ
    obtain ⟨_,i,j⟩ := (h _ (d.strategy_in k u f) f).1
    exact ⟨_,i,(d.firstLaw_iff k b i).mp j⟩
  intro σ u
  have f := strategy_graph m σ
  obtain ⟨S,_,v,_,i,j⟩ := (h _ (d.strategy_in k u f) f).2
  exact ⟨ev S,_,i,fun _ z => value v z,(d.secondLaw_iff k a b v i).mp j⟩

theorem Window.power (d : Window D U) (ad : AD D) (r : I.IsOrdinal)
    (p : P ∈ U) (g : G ∈ U) (e : E ∈ U)
    (q : directs U omegaZ ∅ (Cantor D) I P E G) : E = powers D I := by
  have k := d.reading r p g q
  ext A
  constructor
  · exact fun b => mem_powers.mpr ⟨d.old (d.trans _ e b),fun _ h => q.2.2.2.1 _ b _ h⟩
  intro b
  obtain ⟨x,i,rfl⟩ := k.complete ad b
  exact value q.2.2.1 i

end
end VerificationMaster.Goldberg
