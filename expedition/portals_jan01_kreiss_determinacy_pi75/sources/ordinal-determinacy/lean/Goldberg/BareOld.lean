import Goldberg.OriginBound

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

def reachesRoot (D I H x : Z) := ∃ S ∈ D, (I ∈ S ∨ H ∈ S) ∧ PathTo x S

theorem bare_old (m : ModelsZF D) (i : I ∈ D) (h : H ∈ D) :
    ∃ M ∈ D, M.IsTransitive ∧ I ∈ M ∧ H ∈ M ∧ Bare M I H := by
  obtain ⟨Y,y,tr,a,b⟩ := m.bound i h
  let M := Y.sep (reachesRoot D I H)
  have p : Expressible (fun U (v : Option (Fin 2) → Z) =>
      reachesRoot U (v (some 0)) (v (some 1)) (v none)) := by
    unfold reachesRoot PathTo
    firstOrder
  have e : M ∈ D := p.sep m y ![I,H] (by intro j; fin_cases j; exact i; exact h)
  have r : RootedIn D M I H := fun _ k => (mem_sep.mp k).2
  have one (x : Z) : PathTo x ({x} : Z) := fun _ l => .inl (mem_singleton.mp l)
  refine ⟨_,e,?_,mem_sep.mpr ⟨a,_,m.sing i,.inl (mem_singleton.mpr rfl),one _⟩,
    mem_sep.mpr ⟨b,_,m.sing h,.inr (mem_singleton.mpr rfl),one _⟩,r.bare⟩
  intro x j t l
  obtain ⟨S,s,d,f⟩ := r _ j
  have v := tr _ (mem_sep.mp j).1 l
  refine mem_sep.mpr ⟨v,_,m.adjoin (m.trans _ y v) s,
    d.imp (mem_insert_of_mem _) (mem_insert_of_mem _),?_⟩
  intro w k
  rcases mem_insert_iff.mp k with q|q
  · exact .inl q
  right
  rcases f _ q with rfl|⟨_,u,g⟩
  · exact ⟨_,l,mem_insert _ _⟩
  exact ⟨_,u,mem_insert_of_mem _ g⟩
end
end VerificationMaster.Goldberg
