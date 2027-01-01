import Goldberg.ArithmeticCode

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

def columnAt (n : ℕ) (M x y : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ o ∈ w, Join.Numeral 0 o ∧ ∃ i ∈ w, Join.Numeral n i ∧
    (∀ j ∈ y, j ∈ w) ∧ ∀ j ∈ w, j ∈ y ↔ ∃ k ∈ w, cantorIndex M w o i j k ∧ k ∈ x

theorem column_code (n : ℕ) (x y : α) :
    Expressible (fun M v => columnAt n M (v x) (v y)) := by
  unfold columnAt
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff (Expressible.member _ _)
  apply Expressible.bounded
  exact (cantor_index_code _ _ _ _ _).conj (Expressible.member _ _)

theorem column_iff (m : ModelsZF D) (h : FiniteGraphs M) (w : omegaZ ∈ M) (n : ℕ) :
    columnAt n M x y ↔ y = col D (natZ n) x := by
  have eq {j : Z} (b : j ∈ omegaZ) :
      (∃ k ∈ omegaZ, cantorIndex M omegaZ (natZ 0) (natZ n) j k ∧ k ∈ x) ↔
        num D (natZ n) j ∈ x := by
    obtain ⟨i,rfl⟩ := omegaZ_cases b
    rw [num_eq m]
    exact ⟨fun ⟨_,c,r,j⟩ => ((cantor_index_iff h n i c).mp r) ▸ j,
      fun j => ⟨_,natZ_in_omega _,(cantor_index_iff h n i (natZ_in_omega _)).mpr rfl,j⟩⟩
  constructor
  · rintro ⟨_,_,u,_,_,o,_,_,g,d,k⟩
    obtain rfl := Seed.omega_iff.mp u
    obtain rfl := Join.numeral_iff.mp o
    obtain rfl := Join.numeral_iff.mp g
    ext j
    rw [col,mem_sep]
    exact ⟨fun i => ⟨d _ i,(eq (d _ i)).mp ((k _ (d _ i)).mp i)⟩,
      fun ⟨b,i⟩ => (k _ b).mpr ((eq b).mpr i)⟩
  rintro rfl
  refine ⟨_,w,Seed.omega_iff.mpr rfl,_,natZ_in_omega _,Join.numeral_iff.mpr rfl,
    _,natZ_in_omega _,Join.numeral_iff.mpr rfl,fun _ i => (mem_sep.mp i).1,?_⟩
  intro j b
  rw [col,mem_sep,and_iff_right b,eq b]

def Unpacks (D M I : Z) :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ M,
    (columnAt 1 M (stitch D x y) z ↔ z = x) ∧ (columnAt 2 M (stitch D x y) z ↔ z = y)

theorem unpacks (m : ModelsZF D) (r : FiniteGraphs M) (w : omegaZ ∈ M)
    (s : I ⊆ Cantor D) : Unpacks D M I := by
  intro x a y b z _
  obtain ⟨_,_,g,f⟩ := links m 0 (s a) (s b)
  rw [column_iff m r w,column_iff m r w,stitch,g,f]
  exact ⟨Iff.rfl,Iff.rfl⟩
end
end VerificationMaster.Goldberg
