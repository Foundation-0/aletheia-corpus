import Goldberg.WordFormula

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

theorem Desk.adjoin (d : Desk D U) {f g : (α → Z) → Z} (h : Tm U f) (k : Tm U g) :
    Tm U (fun v => insert (f v) (g v)) := by
  apply ht_by_mem d.transitive
    (fun v t => d.home.extend _ (h.closed _ t) _ (k.closed _ t))
  exact (h.graph.disj ((Tm.var none).mem (k.lift some))).iff_of
    (fun _ _ => mem_insert_iff.symm)

theorem Desk.range (d : Desk D U) {f : (α → Z) → Fin n → Z}
    (h : ∀ i, Tm U (fun v => f v i)) :
    Tm U (fun v => ZFSet.range (f v)) := by
  induction n with
  | zero =>
    have e (v) : ZFSet.range (f v) = ∅ := by
      ext x
      simp [mem_range]
    simp_rw [e]
    exact Tm.const d.home.empty
  | succ n ih =>
    have e (v) : ZFSet.range (f v) = insert (f v 0) (ZFSet.range (Fin.tail (f v))) := by
      ext x
      rw [mem_insert_iff,mem_range,mem_range]
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact .inl rfl
        exact .inr ⟨j,rfl⟩
      rintro (rfl|⟨j,rfl⟩)
      · exact ⟨0,rfl⟩
      exact ⟨j.succ,rfl⟩
    simp_rw [e]
    exact d.adjoin (h _) (ih (f := fun v => Fin.tail (f v)) (fun i => h i.succ))

theorem Desk.tuple (d : Desk D U) {f : (α → Z) → Fin n → Z}
    (h : ∀ i, Tm U (fun v => f v i)) :
    Tm U (fun v => Language.tuple (f v)) :=
  d.range fun i => d.paired (Tm.const (d.home.numbers i.val)) (h i)

def frame (X z T I H x : Z) : Fin 6 → Z := ![X,z,T,I,H,x]

theorem Desk.frame (d : Desk D U) (u z t i h x : α) :
    Tm U (fun v => Language.tuple (Goldberg.frame (v u) (v z) (v t) (v i) (v h) (v x))) := by
  apply d.tuple
  intro k
  fin_cases k <;> exact Tm.var _
end
end VerificationMaster.Goldberg
