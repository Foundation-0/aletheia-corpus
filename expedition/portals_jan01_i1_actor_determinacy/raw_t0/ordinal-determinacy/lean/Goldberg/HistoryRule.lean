import Goldberg.HistoryCheck

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}
open Foundations Construct OrdinalDefinition
variable {n : ℕ} {P₀ : Z → Prop}

def ChartRecipe (U w z X I H : Z) :=
  ∀ i ∈ I, ∀ A ∈ U, pair i A ∈ H →
    ∀ x ∈ U, x ∈ A ↔ x ∈ X ∨ ∃ j ∈ i, ∃ B ∈ U, pair j B ∈ H ∧ Construct.Test U w B z x

theorem recipe_code (w z x i h : α) :
    Expressible (fun W v => ChartRecipe W (v w) (v z) (v x) (v i) (v h)) := by
  unfold ChartRecipe
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (Expressible.link _ _ _)
  apply Expressible.univ
  apply Expressible.iff (Expressible.member _ _)
  apply Expressible.disj (Expressible.member _ _)
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj (Expressible.link _ _ _)
  apply Construct.test_code

theorem recipe_iff (d : TestDomain U) (r : M ∈ U) (l : Ledger M X I H) :
    ChartRecipe U omegaZ ∅ X I H ↔ Chronicle M X I H := by
  have y (i) (j : i ∈ I) := d.trans _ r (l.old j)
  constructor
  · intro t
    apply l.build
    intro i j x
    have k := t _ j _ (y _ j) (l.lines _ j)
    constructor
    · intro e
      have a := d.trans _ (y _ j) e
      rcases (k _ a).mp e with b|⟨_,q,_,u,w,z⟩
      · exact .inl b
      exact .inr ⟨_,q,by rw [ev_eq l.unique w]; exact (d.defines _ u _ a).mp z⟩
    rintro (b|⟨_,q,v⟩)
    · exact (k _ (d.trans _ (d.trans _ r l.seed) b)).mpr (.inl b)
    have s := l.ord.mem_trans q j
    have h := y _ s
    have a := d.subsets _ h _ v
    exact (k _ a).mpr (.inr ⟨_,q,_,h,l.lines _ s,(d.defines _ h _ a).mpr v⟩)
  intro h i j A _ b x a
  rw [←ev_eq l.unique b,h.rule j]
  apply or_congr_right
  constructor
  · rintro ⟨_,q,v⟩
    have s := l.ord.mem_trans q j
    exact ⟨_,q,_,y _ s,l.lines _ s,(d.defines _ (y _ s) _ a).mpr v⟩
  rintro ⟨_,q,_,u,w,z⟩
  exact ⟨_,q,by rw [ev_eq l.unique w]; exact (d.defines _ u _ a).mp z⟩

end
end VerificationMaster.Goldberg
