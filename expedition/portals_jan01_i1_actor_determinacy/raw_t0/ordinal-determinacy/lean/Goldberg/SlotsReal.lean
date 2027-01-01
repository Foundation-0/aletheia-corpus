import Goldberg.RealReading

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

def cell (F i j : Z) := (i = j ∨ i ∈ j) ∧
  ∃ x ∈ F, i ∈ x ∧ j ∈ x ∧ ∀ y ∈ x, y = i ∨ y = j

theorem cell_code (f i j : α) :
    Expressible (fun _ v => cell (v f) (v i) (v j)) := by
  unfold cell
  firstOrder

theorem cell_iff (f : ℕ → ℕ) (g : ∀ i, i ≤ f i) (b i j : ℕ) :
    cell (ZFSet.range (fun r : Fin (b+1) => ({natZ r.val,natZ (f r.val)} : Z))) (natZ i) (natZ j) ↔
      i ≤ b ∧ j = f i := by
  constructor
  · rintro ⟨l,x,h,p,q,v⟩
    obtain ⟨r,rfl⟩ := mem_range.mp h
    have k := v (natZ r.val) (mem_pair.mpr (.inl rfl))
    have z := v (natZ (f r.val)) (mem_pair.mpr (.inr rfl))
    simp only [natZ_inj,natZ_lt,mem_pair] at l p q k z
    have u := g r.val
    have w := r.isLt
    have e : i = r.val := by omega
    rw [e]
    exact ⟨Nat.le_of_lt_succ w,by omega⟩
  rintro ⟨h,rfl⟩
  have l : natZ i = natZ (f i) ∨ natZ i ∈ natZ (f i) := by
    rw [natZ_inj,natZ_lt]; exact (g i).eq_or_lt
  refine ⟨l,_,mem_range.mpr ⟨⟨i,Nat.lt_succ_of_le h⟩,rfl⟩,mem_pair.mpr (.inl rfl),
    mem_pair.mpr (.inr rfl),fun _ a => mem_pair.mp a⟩

def HasDoublets (X : Z) := ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, ({i,j} : Z) ∈ X

theorem real_doublets (m : ModelsZF D) : HasDoublets (Cantor D) := by
  intro i a j b
  exact mem_powers.mpr ⟨m.pair _ (m.trans _ m.omega_mem a) _ (m.trans _ m.omega_mem b),
    fun _ h => (mem_pair.mp h).elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)⟩
end
end VerificationMaster.Goldberg
