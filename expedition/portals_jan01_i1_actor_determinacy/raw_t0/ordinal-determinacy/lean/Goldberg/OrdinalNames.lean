import Goldberg.WindowTree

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

def ordinalScore (D M z T I H x : Z) :=
  if ev (assignment D M (Cantor D) z T I H) x ∈ I
  then ev (assignment D M (Cantor D) z T I H) x else ∅

def scores (D M z T I H : Z) := graphOn (Cantor D) (ordinalScore D M z T I H)

theorem Origin.cover_scores (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D) (a : M ∈ D) :
    RealCover D I (scores D M z T I H) := by
  have c := o.assignment_old m a
  have d := m.trans _ a o.time
  have e := m.empty
  refine ⟨graph_mem m (cantor_mem m) ?_,graph_fn ?_,?_⟩
  · unfold ordinalScore
    model
  · intro x _
    unfold ordinalScore
    split
    · assumption
    exact void_type o.ord ⟨_,o.top⟩
  intro y b
  obtain ⟨x,k,r⟩ := o.speaks m a (o.unpack m) (o.display b)
  exact im_iff.mpr ⟨_,k,by rw [scores,ev_graph k,ordinalScore,r,ite_eq_left b]⟩

def pointAt (U w o M X z T I H x y : Z) :=
  ∃ b ∈ M, localName U w o M X z T I H x b ∧ ((b ∈ I ∧ y = b) ∨ (b ∉ I ∧ y = o))

theorem pointAt_code (w o m u z t i h x y : α) :
    Expressible (fun U v => pointAt U (v w) (v o) (v m) (v u) (v z)
      (v t) (v i) (v h) (v x) (v y)) := by
  unfold pointAt
  apply Expressible.bounded
  apply Expressible.conj (localName_code _ _ _ _ _ _ _ _ _ _)
  firstOrder

theorem Window.point_iff (d : Window D U) (o : Origin φ M (Cantor D) z T I H)
    (a : M ∈ U) (b : x ∈ Cantor D) :
    pointAt U omegaZ ∅ M (Cantor D) z T I H x y ↔
      y = ev (scores D M z T I H) x := by
  have r := o.assignment_value d.model (d.old a) b
  rw [scores,ev_graph b,ordinalScore]
  unfold pointAt
  simp only [d.names o a b]
  constructor
  · rintro ⟨_,_,rfl,⟨i,h⟩|⟨i,h⟩⟩
    · rwa [ite_eq_left i]
    rwa [ite_eq_right i]
  rintro rfl
  refine ⟨_,r.2.1,rfl,?_⟩
  split
  · exact .inl ⟨by assumption,rfl⟩
  exact .inr ⟨by assumption,rfl⟩

theorem Window.col (d : Window D U) (n : ℕ) :
    columnAt n U x y ↔ y = col D (natZ n) x :=
  column_iff d.model d.graphs d.omega n

end
end VerificationMaster.Goldberg
