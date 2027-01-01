import Goldberg.WordTest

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

theorem Desk.legal7 [Fintype α] (d : Desk D U) (p : α) :
    Boundary.Rel U (fun v => legal D U (v p) (natZ 7)) := by
  apply (Tm.const (d.home.numbers 7)).subst (P := fun v n => legal D U (v p) n)
  exact d.legal_rel _ _

theorem Desk.tests7 [Fintype α] (d : Desk D U) (x p a : α) :
    Boundary.Rel U (fun v => Proved D U (v x) (v p) (natZ 7) (v a)) := by
  apply (Tm.const (d.home.numbers 7)).subst (P := fun v n => Proved D U (v x) (v p) n (v a))
  exact d.proves _ _ _ _

theorem Desk.word_rel [Fintype α] (d : Desk D U) (x p t b y : α) :
    Boundary.Rel U (fun v => wordTest D U (v x) (v p) (v t) (v b) (v y)) := by
  have s := d.home.numbers 6
  unfold wordTest tested Construct.Extract
  repeat' first | apply d.legal7 | apply d.tests7 | apply Rel.ex | apply ht_ex d.transitive | apply ht_all d.transitive | apply d.paired | modelStep

def document (D U M p t b y : Z) :=
  y ∈ M ∧ assignOne M (wordTest D U M p t b) b y

theorem Desk.document_rel [Fintype α] (d : Desk D U) (x p t b y : α) :
    Boundary.Rel U (fun v => document D U (v x) (v p) (v t) (v b) (v y)) := by
  unfold document assignOne uniqueAt
  repeat' first | apply d.word_rel | apply ht_ex d.transitive | apply ht_all d.transitive | modelStep

theorem Desk.document_iff (d : Desk D U) (m : ModelsZF D) (a : M ∈ U) (v : InModel M v₆) :
    document D U M (indexAt D x) (Language.tuple v₆) (v₆ 0) y ↔
      NamesOne M ((alphabet D).naming x) v₆ y := by
  have e (b) (i : b ∈ M) :
      uniqueAt M (wordTest D U M (indexAt D x) (Language.tuple v₆) (v₆ 0)) b ↔
        uniqueAt M (fun c => Holds M (wording D x) (bindVar c v₆)) b := by
    unfold uniqueAt
    refine and_congr (d.word_iff m a v i) (forall_congr' fun c => forall_congr' fun h => ?_)
    rw [d.word_iff m a v h]
  obtain ⟨u,h⟩ := guaranteed_total (wording D x) v
  unfold document assignOne
  have f : (∃ b ∈ M, uniqueAt M (wordTest D U M (indexAt D x) (Language.tuple v₆) (v₆ 0)) b)
      ↔ ∃ b ∈ M, uniqueAt M (fun c => Holds M (wording D x) (bindVar c v₆)) b :=
    exists_congr fun _ => and_congr_right (e _)
  rw [f]

  constructor
  · rintro ⟨i,l⟩
    rw [e _ i] at l
    have g := (h.2.2 _ i).mp (guaranteed_iff.mpr l)
    rw [g]
    exact h
  intro r
  have i := r.2.1
  refine ⟨i,?_⟩
  rw [e _ i]
  exact guaranteed_iff.mp ((r.2.2 _ i).mpr rfl)
end
end VerificationMaster.Goldberg
