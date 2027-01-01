import Goldberg.ScriptRules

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

def accepts (D U X p n t : Z) := ∃ A ∈ U, Proved D U X p n A ∧ t ∈ A

theorem Desk.accepts_rel [Fintype α] (d : Desk D U) (x p n t : α) :
    Boundary.Rel U (fun v => accepts D U (v x) (v p) (v n) (v t)) := by
  unfold accepts
  apply Rel.ex
  exact (d.proves _ _ _ _).conj (Rel.varMem _ _)

theorem Desk.accepts_zf (d : Desk D U) (m : ModelsZF D) (a : X ∈ U) (b : p ∈ omegaZ) :
    accepts D U X p (natZ n) t ↔ accepts D D X p (natZ n) t := by
  constructor
  · rintro ⟨A,h,q,i⟩
    have e := (d.up _ a).script d.transitive d.home (home_zf m) h q b
    exact ⟨_,e.1,e.2,i⟩
  rintro ⟨A,h,q,i⟩
  have e := (d.down _ a).script m.trans (home_zf m) d.home h q b
  exact ⟨_,e.1,e.2,i⟩

theorem Desk.interpret (d : Desk D U) (m : ModelsZF D) (a : X ∈ U)
    {v : Fin n → Z} (b : InModel X v) (ψ : Form (Fin n)) :
    accepts D U X (natZ (serial ψ Fin.val n)) (natZ n) (Language.tuple v) ↔ Holds X ψ v := by
  rw [d.accepts_zf m a (natZ_in_omega _)]
  have x := d.old a
  have y := m.trans _ (Companion.positions_in m x) (Language.tuple_in m x b)
  have eq : (fun z : Z => z ∈ (∅ : Z)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (notMem_empty _))
  have iffTruth (A) (t : Truth D X ∅ ψ Fin.val n A) :
      Language.tuple v ∈ A ↔ Holds X ψ v := by
    have r := t.2 _ y (Language.tuple_fn b) _ (Language.tuple_at v)
    rwa [eq] at r
  constructor
  · rintro ⟨_,r,k,i⟩
    exact (iffTruth _ (script_sound m x r ψ k)).mp i
  intro h
  obtain ⟨_,e,q,t⟩ := script_truth m x ψ Fin.val n (fun i => i.isLt)
  exact ⟨_,e,q,(iffTruth _ t).mpr h⟩
end
end VerificationMaster.Goldberg
