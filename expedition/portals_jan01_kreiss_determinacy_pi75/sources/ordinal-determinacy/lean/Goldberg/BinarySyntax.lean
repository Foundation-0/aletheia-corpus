import Goldberg.Interpreter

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

def legal (D U p r : Z) := p ∈ omegaZ ∧ ∃ A ∈ U, Proved D U ∅ p r A

theorem Desk.legal_rel [Fintype α] (d : Desk D U) (p n : α) :
    Boundary.Rel U (fun v => legal D U (v p) (v n)) := by
  have w := d.omega
  apply Rel.conj ((Tm.var p).mem (Tm.const w))
  apply Rel.ex
  apply (Tm.const d.home.empty).subst
    (P := fun v x => Proved D U x (v (some p)) (v (some n)) (v none))
  exact d.proves _ _ _ _

theorem Desk.legal_iff (d : Desk D U) (m : ModelsZF D) :
    legal D U p (natZ n) ↔ ∃ ψ : Form (Fin n), p = natZ (serial ψ Fin.val n) := by
  constructor
  · rintro ⟨h,_,j,t⟩
    obtain ⟨b,r⟩ := (d.up _ d.home.empty).script d.transitive d.home (home_zf m) j t h
    obtain ⟨ψ,o,_⟩ := script_read m m.empty b r h
    exact ⟨ψ,o⟩
  rintro ⟨ψ,rfl⟩
  obtain ⟨_,b,r,_⟩ := script_truth m m.empty ψ Fin.val n (fun i => i.isLt)
  obtain ⟨i,h⟩ := (d.down _ d.home.empty).script m.trans (home_zf m) d.home b r (natZ_in_omega _)
  exact ⟨natZ_in_omega _,_,i,h⟩

theorem tuple_two : Language.tuple ![X,z] = ({pair (natZ 0) X,pair (natZ 1) z} : Z) := by
  ext x
  rw [mem_pair,Language.tuple,mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem Desk.two (d : Desk D U) {f g : (α → Z) → Z} (h : Tm U f) (k : Tm U g) :
    Tm U (fun v => ({f v,g v} : Z)) := by
  apply ht_by_mem d.transitive
    (fun v hv => d.home.pairs _ (h.closed _ hv) _ (k.closed _ hv))
  exact (h.graph.disj k.graph).iff_of (fun _ _ => mem_pair.symm)

theorem Desk.binary (d : Desk D U) (x z : α) :
    Tm U (fun v => Language.tuple ![v x,v z]) := by
  simp only [tuple_two]
  exact d.two (d.paired (Tm.const (d.home.numbers _)) (Tm.var _))
    (d.paired (Tm.const (d.home.numbers _)) (Tm.var _))

def hit (D U p X z A : Z) := X ∈ A ∧ z ∈ A ∧ accepts D U A p (natZ 2) (Language.tuple ![X,z])

theorem Desk.hit_iff (d : Desk D U) (m : ModelsZF D) (a : A ∈ U) :
    hit D U (natZ (serial φ Fin.val 2)) X z A ↔ entryAt φ X z A := by
  unfold hit entryAt
  apply and_congr_right
  intro x
  apply and_congr_right
  intro y
  exact d.interpret m a (by intro i; fin_cases i; exact x; exact y) _

theorem Desk.hit_rel [Fintype α] (d : Desk D U) (p x z a : α) :
    Boundary.Rel U (fun v => hit D U (v p) (v x) (v z) (v a)) := by
  apply Rel.conj (Rel.varMem x a)
  apply Rel.conj (Rel.varMem z a)
  apply (d.binary x z).subst
    (P := fun v t => accepts D U (v a) (v p) (natZ 2) t)
  apply (Tm.const (d.home.numbers 2)).subst
    (P := fun v n => accepts D U (v (some a)) (v (some p)) n (v none))
  exact d.accepts_rel _ _ _ _
end
end VerificationMaster.Goldberg
