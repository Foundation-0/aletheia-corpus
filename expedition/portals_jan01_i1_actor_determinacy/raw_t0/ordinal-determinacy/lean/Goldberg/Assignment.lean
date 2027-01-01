import Goldberg.EntryTest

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

def assigned (D M X z T I H u : Z) :=
  ∃ x ∈ X, ∃ y ∈ M, u = pair x y ∧ writes D D M X z T I H x y

def assignment (D M X z T I H : Z) :=
  (prod X M).sep (assigned D M X z T I H)

theorem assigned_rel [Fintype α] (m : ModelsZF D) (j x z t i h r : α) :
    Boundary.Rel D (fun v => assigned D (v j) (v x) (v z) (v t) (v i) (v h) (v r)) := by
  unfold assigned
  repeat' first | apply (desk_zf m).writes_rel (index_zf m) | modelStep

theorem Origin.assignment_old (o : Origin φ M X z T I H) (m : ModelsZF D) (a : M ∈ D) :
    assignment D M X z T I H ∈ D := by
  have j := m.trans _ a
  apply Rel.sep m (m.product (j o.seed) a)
  apply Rel.fixed (P := fun v u => assigned D (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) u)
    (w := ![M,X,z,T,I,H])
  · exact assigned_rel m _ _ _ _ _ _ _
  intro p
  fin_cases p
  · exact a
  · exact j o.seed
  · exact j (o.trans _ o.seed o.input)
  · exact j (o.display o.top)
  · exact j o.time
  exact j o.book

theorem Origin.assignment_iff (o : Origin φ M X z T I H) (m : ModelsZF D)
    (a : M ∈ D) :
    pair x y ∈ assignment D M X z T I H ↔
      x ∈ X ∧ NamesOne M ((alphabet D).naming x) (frame X z T I H x) y := by
  constructor
  · intro u
    obtain ⟨_,_,b,_,_,e,t⟩ := mem_sep.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨b,(o.writes_iff m (desk_zf m) a b).mp t⟩
  rintro ⟨b,h⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,h.2.1⟩,_,b,_,h.2.1,rfl,
    (o.writes_iff m (desk_zf m) a b).mpr h⟩

theorem Origin.assignment_value (o : Origin φ M X z T I H) (m : ModelsZF D)
    (a : M ∈ D) (b : x ∈ X) :
    NamesOne M ((alphabet D).naming x) (frame X z T I H x) (ev (assignment D M X z T I H) x) := by
  obtain ⟨y,h⟩ := guaranteed_total (wording D x) (o.frame_in b)
  have u : UniqueValues (assignment D M X z T I H) := by
    intro i r s j k
    exact ((o.assignment_iff m a).mp j).2.identical ((o.assignment_iff m a).mp k).2
  rw [ev_eq u ((o.assignment_iff m a).mpr ⟨b,h⟩)]
  exact h
end
end VerificationMaster.Goldberg
