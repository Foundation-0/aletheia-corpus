import Goldberg.KeyRule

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

def firstCode (D X p z M T I H : Z) :=
  legal D D p (natZ 2) ∧ detected D D p M X z T I H

theorem firstCode_rel [Fintype α] (m : ModelsZF D) (x p z r t i h : α) :
    Boundary.Rel D (fun v => firstCode D (v x) (v p) (v z) (v r) (v t) (v i) (v h)) := by
  have d := desk_zf m
  apply Rel.conj _ (d.detects _ _ _ _ _ _ _)
  apply (Tm.const (natZ_mem m 2)).subst (P := fun v n => legal D D (v p) n)
  exact d.legal_rel _ _

theorem firstCode_iff (m : ModelsZF D) (a : M ∈ D) :
    firstCode D X p z M T I H ↔
      ∃ φ : Form (Fin 2), p = natZ (serial φ Fin.val 2) ∧ Origin φ M X z T I H := by
  have d := desk_zf m
  rw [firstCode,d.legal_iff m]
  constructor
  · rintro ⟨⟨ψ,rfl⟩,h⟩
    exact ⟨_,rfl,(d.detected_iff m (test_zf m) a).mp h⟩
  rintro ⟨ψ,rfl,h⟩
  exact ⟨⟨_,rfl⟩,(d.detected_iff m (test_zf m) a).mpr h⟩

theorem firstCode_at (m : ModelsZF D) (a : M ∈ D) :
    firstCode D X (natZ (serial φ Fin.val 2)) z M T I H ↔ Origin φ M X z T I H := by
  rw [firstCode_iff m a]
  constructor
  · rintro ⟨ψ,e,h⟩
    rwa [serial_injective _ _ _ Fin.val_injective (fun i => i.isLt) (natZ_inj.mp e)]
  exact fun h => ⟨φ,rfl,h⟩

def appears (D X x : Z) := ∃ p ∈ D, ∃ z ∈ D, ∃ M ∈ D, ∃ T ∈ D, ∃ I ∈ D, ∃ H ∈ D,
  firstCode D X p z M T I H ∧ x ∈ I

theorem appears_rel [Fintype α] (m : ModelsZF D) (x a : α) :
    Boundary.Rel D (fun v => appears D (v x) (v a)) := by
  unfold appears
  iterate 6 apply Rel.ex
  exact (firstCode_rel m _ _ _ _ _ _ _).conj (Rel.varMem _ _)

theorem appears_iff (m : ModelsZF D) :
    appears D X x ↔
      ∃ (φ : Form (Fin 2)) (z : Z), ∃ M ∈ D, ∃ T I H, Origin φ M X z T I H ∧ x ∈ I := by
  constructor
  · rintro ⟨_,_,z,_,M,b,T,_,I,_,H,_,q,i⟩
    obtain ⟨_,_,o⟩ := (firstCode_iff m b).mp q
    exact ⟨_,_,_,b,_,_,_,o,i⟩
  rintro ⟨φ,z,M,b,T,I,H,o,i⟩
  have a := m.trans _ b
  exact ⟨_,natZ_mem m _,z,m.trans _ (a o.seed) o.input,M,b,T,a (o.display o.top),
    I,a o.time,H,a o.book,(firstCode_at m b).mpr o,i⟩
end
end VerificationMaster.Goldberg
