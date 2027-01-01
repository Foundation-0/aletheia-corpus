import Goldberg.NameKey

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

variable [Fintype α]

omit [Fintype α] in
theorem append_term (m : ModelsZF D) (n : α) : Tm D (fun v => insert (v n) (v n)) := by
  apply Tm.byMem m (fun v h => m.adjoin (h n) (h n))
  exact ((Rel.varEq none (some n)).disj (Rel.varMem none (some n))).iff_of
    (fun _ _ => mem_insert_iff.symm)

theorem readsName_rel (m : ModelsZF D) (u p n t y : α) :
    Boundary.Rel D (fun v => readsName D (v u) (v p) (v n) (v t) (v y)) := by
  apply (append_term m n).subst
    (P := fun v k => ∃ A ∈ D, Proved D D (v u) (v p) k A ∧ Construct.Extract A (v t) (v n) (v y))
  apply Rel.ex
  apply Rel.conj ((desk_zf m).proves _ _ _ _)
  unfold Construct.Extract
  model

theorem tupleOf_rel (m : ModelsZF D) (x z t i h n w : α) :
    Tm D (fun v => tupleOf (v n) (v w) (decodeAnchor (v x) (v z) (v t) (v i) (v h))) := by
  have e := m.empty
  have l : Fn D left := by unfold Fn left; model
  have r : Fn D right := by unfold Fn right; model
  unfold tupleOf decodeAnchor addOne id
  repeat' first | apply l.use | apply r.use | modelStep

theorem viaKey_rel (m : ModelsZF D) (r x z t i h u y : α) :
    Boundary.Rel D (fun v => viaKey D (v r) (v x) (v z) (v t) (v i) (v h) (v u) (v y)) := by
  unfold viaKey
  apply Rel.conj (Rel.varMem _ _)
  iterate 3 apply Rel.ex
  apply Rel.conj
  · model
  let j : α → Option (Option (Option α)) := some ∘ some ∘ some
  apply (tupleOf_rel m (j x) (j z) (j t) (j i) (j h) (some (some none)) none).subst
    (P := fun v w => readsName D (v (j r)) (v (some none)) (v (some (some none))) w (v (j y)))
  exact readsName_rel m _ _ _ _ _
end
end VerificationMaster.Goldberg
