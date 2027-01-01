import Goldberg.OrdinalNames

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

def signTest (ε : Bool) (P : Prop) := if ε then P else ¬P

theorem signTest_code {P : Z → (α → Z) → Prop} (ε : Bool) (h : Expressible P) :
    Expressible (fun U v => signTest ε (P U v)) := by
  cases ε
  · exact h.neg
  exact h

def scoresTest (ε : Bool) (U w o M X z T I H v : Z) :=
  ∃ x ∈ X, columnAt 1 U v x ∧ ∃ y ∈ X, columnAt 2 U v y ∧
    ∃ i ∈ I, pointAt U w o M X z T I H x i ∧ ∃ j ∈ I, pointAt U w o M X z T I H y j ∧
      signTest ε (i ∈ j)

theorem scoresTest_code (ε : Bool) (w o m u z t i h v : α) :
    Expressible (fun U r => scoresTest ε U (r w) (r o) (r m) (r u) (r z)
      (r t) (r i) (r h) (r v)) := by
  unfold scoresTest
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (pointAt_code _ _ _ _ _ _ _ _ _ _)
  exact signTest_code _ (Expressible.member _ _)

theorem Window.scoresTest_iff (d : Window D U) (o : Origin φ M (Cantor D) z T I H)
    (a : M ∈ U) (b : v ∈ Cantor D) :
    scoresTest ε U omegaZ ∅ M (Cantor D) z T I H v ↔
    signTest ε (ev (scores D M z T I H) (arg D v) ∈ ev (scores D M z T I H) (param D v)) := by
  have p := (o.cover_scores d.model (d.old a)).2.1
  have x : arg D v ∈ Cantor D := col_mem d.model 1 b
  have y : param D v ∈ Cantor D := col_mem d.model 2 b
  unfold scoresTest
  simp only [d.col]
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,i,_,c,j,_,e,k⟩
    rw [(d.point_iff o a x).mp c,(d.point_iff o a y).mp e] at k
    exact k
  exact fun h => ⟨_,x,rfl,_,y,rfl,_,value p x,(d.point_iff o a x).mpr rfl,
    _,value p y,(d.point_iff o a y).mpr rfl,h⟩

def hasScores (φ : Form (Fin 2)) (ε : Bool) (U w o X z v : Z) :=
  ∃ M ∈ U, ∃ T ∈ U, ∃ I ∈ U, ∃ H ∈ U,
    CheckOrigin φ U w o M X z T I H ∧ scoresTest ε U w o M X z T I H v

theorem hasScores_code (φ : Form (Fin 2)) (ε : Bool) (w o x z v : α) :
    Expressible (fun U r => hasScores φ ε U (r w) (r o) (r x) (r z) (r v)) := by
  unfold hasScores
  iterate 4 apply Expressible.bound
  exact (check_origin_code φ _ _ _ _ _ _ _ _).conj (scoresTest_code _ _ _ _ _ _ _ _ _ _)

end
end VerificationMaster.Goldberg
