import Goldberg.Projection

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

theorem finite_disjunction {P : β → Z → (α → Z) → Prop}
    (s : Finset β) (i : α) (p : ∀ j, Expressible (P j)) :
    Expressible (fun U v => ∃ j ∈ s, P j U v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.neg (.eq i i),?_⟩
    intro U _ _ v _
    exact ⟨fun h => (h rfl).elim,fun ⟨j,h,_⟩ => (Finset.notMem_empty _ h).elim⟩
  | @insert j s _ ih =>
    simp only [Finset.mem_insert,exists_eq_or_imp]
    exact (p j).disj ih

theorem finite_expression [Fintype β] {P : β → Z → (α → Z) → Prop}
    (i : α) (p : ∀ j, Expressible (P j)) :
    Expressible (fun U v => ∃ j, P j U v) := by
  simpa only [Finset.mem_univ,true_and] using finite_disjunction Finset.univ i p

theorem range_def (t : X.IsTransitive) {f : Fin n → Z} (e : InModel X f) :
    Construct.Definable X ∅ (ZFSet.range f) := by
  have k : Expressible (fun _ (v : Option (Fin n) → Z) => ∃ i, v (some i) = v none) :=
    finite_expression (P := fun i _ v => v (some i) = v none) none
      (by intro j; firstOrder)
  obtain ⟨ψ,h⟩ := k
  refine ⟨?_,n,ψ,f,e,fun x b => mem_range.trans (h X t _ _ (Limit.in_bind b e)).symm⟩
  intro x a
  obtain ⟨i,rfl⟩ := mem_range.mp a
  exact e i

theorem twos_in_stage {α : UniversalDet.Ord} (r : X.IsTransitive)
    (i : a ∈ Construct.stage X ∅ α) (j : b ∈ Construct.stage X ∅ α) :
    ({a,b} : Z) ∈ Construct.stage X ∅ (α+1) := by
  have e : ZFSet.range ![a,b] = ({a,b} : Z) := by
    ext x
    rw [mem_range,mem_pair]
    constructor
    · rintro ⟨k,rfl⟩
      fin_cases k
      · exact .inl rfl
      exact .inr rfl
    rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  rw [←e]
  exact mem_stage.mpr (.inr ⟨_,lt_add_one _,range_def (f := ![a,b]) (Construct.trans r _)
    (by intro k; fin_cases k; exact i; exact j)⟩)
end
end VerificationMaster.Goldberg
