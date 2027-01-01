import Goldberg.HCLink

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

def cited (D M X z T I H G : Z) :=
  ∀ x ∈ X, ∃ y ∈ M, ev G x = y ∧ writes D (hereditary D) M X z T I H x y

def traces (X R M G : Z) :=
  (∀ y ∈ M, ∃ x ∈ X, ev G x = y) ∧
    ∀ x ∈ X, ∀ y ∈ X, pair x y ∈ R ↔ ev G y ∈ ev G x

def brief (D : Z) (φ : Form (Fin 2)) (z X R : Z) :=
  NameClosed D X ∧ omegaZ ∈ X ∧
    ∃ M ∈ hereditary D, ∃ T ∈ hereditary D, ∃ I ∈ hereditary D, ∃ H ∈ hereditary D,
    ∃ G ∈ hereditary D, HasDoublets X ∧ CheckOrigin φ (hereditary D) omegaZ ∅ M X z T I H ∧
    traces X R M G ∧ cited D M X z T I H G

def examine (D : Z) (φ : Form (Fin 2)) (z N R : Z) := brief D φ z (roster N) R

theorem Desk.origin_rel (d : Desk D U) (ψ : Form (Fin 2)) (j x z t i h : α) :
    Boundary.Rel U (fun v => CheckOrigin ψ U omegaZ ∅ (v j) (v x) (v z) (v t) (v i) (v h)) :=
  (d.express (shape_code _ _ _ _)).conj ((d.structured _ _ _).conj
    ((d.express (rooted_code _ _ _)).conj (d.express (first_code _ _ _ _ _ _))))

theorem ht_brief [Fintype α] (m : ModelsZF D) (dc : DC D) (ψ : Form (Fin 2)) (z x r : α) :
    Boundary.Rel (hereditary D) (fun v => brief D ψ (v z) (v x) (v r)) := by
  have d := desk_hc m dc
  have w := d.omega
  unfold brief traces cited HasDoublets
  repeat' first | apply ht_closed m dc | apply d.origin_rel | apply d.writes_rel (index_hc m dc) | apply Rel.ex | apply ht_ex d.transitive | apply ht_all d.transitive | apply d.applied | apply d.paired | apply d.two | modelStep

theorem local_examine (m : ModelsZF D) (dc : DC D) (ψ : Form (Fin 2)) :
    LocalRel D (examine D ψ) := by
  apply ((ht_roster m dc).use (Tm.var (1 : Fin 3))).subst
    (P := fun v x => brief D ψ (v 0) x (v 2))
  exact ht_brief m dc ψ _ _ _
end
end VerificationMaster.Goldberg
