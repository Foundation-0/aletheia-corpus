import Goldberg.IndexedOrigin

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

def lastIndex (n : ℕ) : Option (Fin n) → ℕ := fun i => Option.elim i n Fin.val

theorem script_last (m : ModelsZF D) (x : X ∈ D) (a : A ∈ D)
    (ψ : Form (Option (Fin n)))
    (d : Proved D D X (natZ (serial ψ (lastIndex n) (n+1))) (natZ (n+1)) A) :
    Truth D X ∅ ψ (lastIndex n) (n+1) A := by
  obtain ⟨θ,e,h⟩ := script_read m x a d (natZ_in_omega _)
  rw [←serial_last] at e
  have i : Function.Injective (lastIndex n) :=
    option_injection Fin.val Fin.val_injective (fun i => i.isLt)
  have b : ∀ j, lastIndex n j < n+1 := by
    rintro (_|j)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt j.isLt
  rw [serial_injective _ _ _ i b (natZ_inj.mp e)]
  exact last_truth h

def readsName (D M p n t y : Z) :=
  ∃ A ∈ D, Proved D D M p (insert n n) A ∧ Construct.Extract A t n y

theorem readsName_iff (m : ModelsZF D) (a : M ∈ D) {v : Fin n → Z} (b : InModel M v)
    (ψ : Form (Option (Fin n))) (i : y ∈ M) :
    readsName D M (natZ (serial ψ (lastIndex n) (n+1))) (natZ n) (Language.tuple v) y ↔
      Holds M ψ (bindVar y v) := by
  unfold readsName
  rw [← natZ_step]
  have v' := m.trans _ (Companion.positions_in m a) (Language.tuple_in m a b)
  have valid (B) (f : B ∈ D) (r : Truth D M ∅ ψ (lastIndex n) (n+1) B) :
      Construct.Extract B (Language.tuple v) (natZ n) y ↔ Holds M ψ (bindVar y v) := by
    have h := Construct.extract_iff m a f v' (Language.tuple_fn b)
      (v := v) (Language.tuple_at v) r y i
    have e : (fun z : Z => z ∈ (∅ : Z)) = (fun _ => False) :=
      funext fun _ => propext (iff_false_intro (notMem_empty _))
    rwa [e] at h
  constructor
  · rintro ⟨_,f,d,e⟩
    exact (valid _ f (script_last m a f ψ d)).mp e
  intro h
  obtain ⟨_,f,d,t⟩ := script_truth m a ψ (lastIndex n) (n+1)
    (by rintro (_|j); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt j.isLt)
  exact ⟨_,f,d,(valid _ f t).mpr h⟩
end
end VerificationMaster.Goldberg
