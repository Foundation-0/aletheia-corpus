import Goldberg.Dense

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

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

def listValue (D x : Z) :=
  if Game.col D (natZ 0) x = ∅ then ∅ else
    im omegaZ (fun i => Game.col D i (Game.col D (natZ 1) x))

theorem list_fn (m : ModelsZF D) : Fn D (listValue D) := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have g := table_mem m
  have w := m.omega_mem
  have e := m.empty
  unfold listValue Game.col num
  uniform

theorem list_small (m : ModelsZF D) (a : x ∈ Cantor D) :
    listValue D x ∈ CountableIn D (Cantor D) := by
  unfold listValue
  split
  · exact empty_small m
  have b := natZ_mem m 1
  have g := table_mem m
  have w := m.omega_mem
  have e := (mem_powers.mp a).1
  have z := im_count (s := omegaZ) m (omega_small m (X := omegaZ) (fun _ k => k))
    (f := fun i => Game.col D i (Game.col D (natZ 1) x)) (by unfold Game.col num; model)
  apply subset_count m z (countable_parts z).1 (fun _ k => k)
  intro _ u
  obtain ⟨i,h,rfl⟩ := im_iff.mp u
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  exact col_mem m _ (col_mem m _ a)

theorem join_three (m : ModelsZF D) (a : x ∈ Cantor D) (b : y ∈ Cantor D) (c : z ∈ Cantor D) :
    ∃ t ∈ Cantor D, Game.col D (natZ 0) t = x ∧ Game.col D (natZ 1) t = y ∧
      Game.col D (natZ 2) t = z :=
  ⟨_,triple_old m (mem_powers.mp a).1 (mem_powers.mp b).1 (mem_powers.mp c).1,find_cols m a b c⟩

theorem list_onto (m : ModelsZF D) (a : s ∈ CountableIn D (Cantor D)) :
    ∃ x ∈ Cantor D, listValue D x = s := by
  have r := (countable_parts a).2
  rcases (mem_sep.mp a).2 with no|⟨g,hg,fn,t⟩
  · have b : s = ∅ := by
      ext x
      exact iff_of_false (fun h => no ⟨_,h,rfl⟩) (notMem_empty _)
    obtain ⟨_,j,k,_⟩ := join_three m (empty_real m) (empty_real m) (empty_real m)
    exact ⟨_,j,by rw [listValue,k,ite_eq_left rfl,b]⟩
  have e : natZ 1 ∈ Cantor D := mem_powers.mpr ⟨natZ_mem m _,
    (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).subset_of_mem (natZ_in_omega _)⟩
  have u : natZ 1 ≠ ∅ := by
    rw [natZ_step]
    intro h
    have i := mem_insert (natZ 0) (natZ 0)
    rw [h] at i
    exact notMem_empty _ i
  obtain ⟨_,j,k,l,_⟩ := join_three m e (join_real m hg) (empty_real m)
  refine ⟨_,j,?_⟩
  rw [listValue,k,l,ite_eq_right u]
  ext y
  rw [im_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    rw [unjoin m h (r (value fn h))]
    exact value fn h
  intro b
  obtain ⟨i,h,v⟩ := t _ b
  exact ⟨_,h,(unjoin m h (r (value fn h))).trans (ev_eq (isFunc_iff.mp fn).2.1 v)⟩

end
end VerificationMaster.Goldberg
