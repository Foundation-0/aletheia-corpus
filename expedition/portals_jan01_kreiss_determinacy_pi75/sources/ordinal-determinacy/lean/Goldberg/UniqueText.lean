import Goldberg.SupRelative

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

def uniqueAt (M : Z) (P : Z → Prop) (x : Z) := P x ∧ ∀ y ∈ M, P y → y = x

def assignOne (M : Z) (P : Z → Prop) (b x : Z) :=
  uniqueAt M P x ∨ (¬∃ y ∈ M, uniqueAt M P y) ∧ x = b

theorem assignOne_exists (a : b ∈ M) (P : Z → Prop) :
    ∃! x, x ∈ M ∧ assignOne M P b x := by
  by_cases h : ∃ y ∈ M, uniqueAt M P y
  · obtain ⟨y,i,t⟩ := h
    refine ⟨y,⟨i,.inl t⟩,?_⟩
    rintro x ⟨j,u|u⟩
    · exact t.2 _ j u.1
    exact (u.1 ⟨_,i,t⟩).elim
  refine ⟨b,⟨a,.inr ⟨h,rfl⟩⟩,?_⟩
  rintro x ⟨i,u|u⟩
  · exact (h ⟨_,i,u⟩).elim
  exact u.2

def guaranteed (ψ : Form (Option (Fin 6))) :=
  let q := Form.conj ψ (alone ψ)
  Form.neg (.conj (.neg q)
    (.neg (.conj (.neg (rename some (.ex q))) (.eq none (some 0)))))

theorem guaranteed_iff :
    Holds M (guaranteed p₆) (bindVar x v₆) ↔
      assignOne M (fun y => Holds M p₆ (bindVar y v₆)) (v₆ 0) x := by
  let q := Form.conj p₆ (alone p₆)
  have e (y) : Holds M q (bindVar y v₆) ↔ uniqueAt M (fun y => Holds M p₆ (bindVar y v₆)) y :=
    and_congr_right (fun _ => alone_iff _)
  have t : Holds M (rename some (.ex q)) (bindVar x v₆) ↔
      ∃ y ∈ M, uniqueAt M (fun y => Holds M p₆ (bindVar y v₆)) y := by
    have h : bindVar x v₆ ∘ some = v₆ := rfl
    unfold Holds
    rw [sat_rename,h]
    exact exists_congr fun y => and_congr_right fun _ => e y
  change (¬ ((¬ Holds M q (bindVar x v₆)) ∧
    ¬ ((¬ Holds M (rename some (.ex q)) (bindVar x v₆)) ∧ x = v₆ 0))) ↔ _
  rw [e,t]
  unfold assignOne
  rw [← not_or, not_not]

theorem guaranteed_total (ψ : Form (Option (Fin 6))) (v : InModel M v₆) :
    ∃ x, NamesOne M (guaranteed ψ) v₆ x := by
  obtain ⟨x,⟨i,h⟩,t⟩ := assignOne_exists (v 0) (fun y => Holds M ψ (bindVar y v₆))
  refine ⟨x,v,i,fun y j => guaranteed_iff.trans ?_⟩
  exact ⟨fun u => t _ ⟨j,u⟩,fun e => e.symm ▸ h⟩

theorem NamesOne.guaranteed (h : NamesOne M p₆ v₆ x) :
    NamesOne M (Goldberg.guaranteed p₆) v₆ x := by
  obtain ⟨y,u⟩ := guaranteed_total p₆ h.1
  have t := (u.2.2 x h.2.1).mp (guaranteed_iff.mpr
    (.inl ⟨(h.2.2 _ h.2.1).mpr rfl,fun _ i => (h.2.2 _ i).mp⟩))
  rwa [t]
end
end VerificationMaster.Goldberg
