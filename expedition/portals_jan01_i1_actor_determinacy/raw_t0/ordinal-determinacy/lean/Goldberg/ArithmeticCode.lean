import Goldberg.Arithmetic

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

theorem add_test_code (w o a b c : α) :
    Expressible (fun M v => addTest M (v w) (v o) (v a) (v b) (v c)) := by
  unfold addTest routine Succ cell
  firstOrder

theorem mul_test_code (w o a b c : α) :
    Expressible (fun M v => mulTest M (v w) (v o) (v a) (v b) (v c)) := by
  unfold mulTest routine
  apply Expressible.disj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · unfold cell
    firstOrder
  apply Expressible.conj (cell_code _ _ _)
  apply Expressible.conj (cell_code _ _ _)
  apply Expressible.boundedAll
  apply Expressible.bounded
  apply Expressible.conj
  · unfold Succ
    firstOrder
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (cell_code _ _ _)
  apply Expressible.conj (cell_code _ _ _)
  apply add_test_code

def cantorIndex (U w o i j k : Z) :=
  (i ∈ j ∧ ∃ p ∈ w, mulTest U w o j j p ∧ addTest U w o p i k) ∨
  (i ∉ j ∧ ∃ p ∈ w, mulTest U w o i i p ∧ ∃ q ∈ w, addTest U w o p i q ∧ addTest U w o q j k)

theorem cantor_index_code (w o i j k : α) :
    Expressible (fun M v => cantorIndex M (v w) (v o) (v i) (v j) (v k)) := by
  unfold cantorIndex
  apply Expressible.disj
  · apply Expressible.conj (Expressible.member _ _)
    apply Expressible.bounded
    exact (mul_test_code _ _ _ _ _).conj (add_test_code _ _ _ _ _)
  apply Expressible.conj (Expressible.neg (Expressible.member _ _))
  apply Expressible.bounded
  apply Expressible.conj (mul_test_code _ _ _ _ _)
  apply Expressible.bounded
  exact (add_test_code _ _ _ _ _).conj (add_test_code _ _ _ _ _)

theorem cantor_index_iff (r : FiniteGraphs M) (a b : ℕ) (h : c ∈ omegaZ) :
    cantorIndex M omegaZ (natZ 0) (natZ a) (natZ b) c ↔ c = natZ (Nat.pair a b) := by
  unfold cantorIndex
  simp only [natZ_lt,Nat.pair]
  split
  · rename_i l
    simp only [l,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · rintro ⟨_,w,k,u⟩
      obtain rfl := (mul_test_iff r b b w).mp k
      exact (add_test_iff r _ _ h).mp u
    exact fun e => ⟨_,natZ_in_omega _,(mul_test_iff r _ _ (natZ_in_omega _)).mpr rfl,
      (add_test_iff r _ _ h).mpr e⟩
  rename_i l
  simp only [l,false_and,not_false_eq_true,true_and,false_or]
  constructor
  · rintro ⟨_,w,k,_,i,j,u⟩
    obtain rfl := (mul_test_iff r a a w).mp k
    obtain rfl := (add_test_iff r _ _ i).mp j
    exact (add_test_iff r _ _ h).mp u
  exact fun e => ⟨_,natZ_in_omega _,(mul_test_iff r _ _ (natZ_in_omega _)).mpr rfl,
    _,natZ_in_omega _,(add_test_iff r _ _ (natZ_in_omega _)).mpr rfl,
    (add_test_iff r _ _ h).mpr e⟩
end
end VerificationMaster.Goldberg
