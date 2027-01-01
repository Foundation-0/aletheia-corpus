import Goldberg.ExpressionsOnto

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

def flagText (ψ : Form (Fin n)) : MatrixForm n :=
  let r : MatrixForm n := rename (some ∘ Sum.inr) ψ
  .neg (.conj (.neg (.conj r (.eq none (some (.inl 0)))))
    (.neg (.conj (.neg r) (.eq none (some (.inl 1))))))

theorem flag_iff (ψ : Form (Fin n)) :
    Holds M (flagText ψ) (bindVar y (Sum.elim v₆ vₙ)) ↔
      y = if Holds M ψ vₙ then v₆ 0 else v₆ 1 := by
  let r : MatrixForm n := rename (some ∘ Sum.inr) ψ
  have g : Holds M r (bindVar y (Sum.elim v₆ vₙ)) ↔ Holds M ψ vₙ := by
    unfold Holds r
    rw [sat_rename]
    rfl
  change (¬ ((¬ (Holds M r (bindVar y (Sum.elim v₆ vₙ)) ∧ y = v₆ 0)) ∧
    ¬ ((¬ Holds M r (bindVar y (Sum.elim v₆ vₙ))) ∧ y = v₆ 1))) ↔ _
  rw [g,←not_or,not_not]
  split <;> simp_all only [true_and,not_true_eq_false,false_and,false_or,or_false,
    not_false_eq_true]

def flagWord (D : Z) (ψ : Form (Fin n)) (u : Fin n → Z) :=
  combineText ((alphabet D).naming ∘ u) (flagText ψ)

def flagKey (D : Z) : TruthKey := fun _ ψ u =>
  pair (markedName D (flagWord D ψ u) (stack D u)) (signet D 1)

theorem flag_simple (D : Z) : SimpleKeys D (flagKey D) := by
  intro I _ t n u h ψ
  simp only [flagKey,left_pair,right_pair]
  exact ⟨marked_in t _ (stack_in t h),signet_in t _⟩

theorem Reading.alphabet_seed {g : Z → Z} (h : Reading φ z (alphabet D) M X g) :
    g (alphabet D).base = X := by
  ext x
  constructor
  · intro i
    obtain ⟨_,j,rfl⟩ := h.onto _ i
    exact j
  exact h.inside _

theorem Reading.alphabet_definition {g : Z → Z} (h : Reading φ z (alphabet D) M X g)
    (a : x ∈ X) :
    NamesOne M ((alphabet D).naming x)
      (frame X z (g (alphabet D).top) (g (alphabet D).extent) (g (alphabet D).list) x) (g x) := by
  have b := h.define _ a
  rw [contextOf,h.alphabet_seed] at b
  exact b
end
end VerificationMaster.Goldberg
