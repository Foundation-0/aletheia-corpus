import Goldberg.Inscribed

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

def boundedArgs (mask : Fin n → Bool) (u : Fin n → Z) (K : Z) (v : Fin n → Z) :=
  ∀ i, if mask i then v i = u i else v i ∈ K

theorem Window.fetch_args (d : Window D U) (e : Cantor D ∈ U) (b : InModel (Cantor D) uₙ)
    (a : y ∈ U) (i : Fin n) : fetch i.val U (stack D uₙ) y ↔ y = uₙ i :=
  fetch_iff (cantor_names d.model) (d.trans _ e)
    (unpacks d.model d.graphs d.omega (fun _ x => x)) b i a

theorem pin_arguments (m : ModelsZF D) (c : InModel D vₙ)
    (a : ∀ i, Admits (Cantor D) (vₙ i)) :
    ∃ mask : Fin n → Bool, ∃ u : Fin n → Z, InModel (Cantor D) u ∧
      pinnedArgs mask D (stack D u) vₙ := by
  let u := fun i => if vₙ i ∈ Cantor D then vₙ i else ∅
  have b : InModel (Cantor D) u := by
    intro i
    unfold u
    split
    · assumption
    exact empty_real m
  refine ⟨fun i => decide (vₙ i ∈ Cantor D),u,b,?_⟩
  intro i
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    exact ((window_self m).fetch_args (cantor_mem m) b (c i) i).mpr
      (by unfold u; rw [ite_eq_left h])
  rename_i h
  exact Listing.ordinal_iff.mpr ((a i).resolve_right h)

theorem Early.bound_args (d : Early D K U) (b : InModel (Cantor D) uₙ) (c : InModel U vₙ)
    (p : pinnedArgs mask U (stack D uₙ) vₙ) :
    boundedArgs mask uₙ (firstSup D K) vₙ := by
  intro i
  have y := p i
  split at y <;> rename_i k
  · rw [ite_eq_left k]
    exact (d.fetch_args d.seed b (c i) i).mp y
  rw [ite_eq_right k]
  exact d.bound _ (c i) (Listing.ordinal_iff.mp y)

theorem boundedArgs.pinned (m : ModelsZF D) (o : K.IsOrdinal) (b : InModel (Cantor D) uₙ)
    (c : InModel D vₙ) (p : boundedArgs mask uₙ K vₙ) :
    pinnedArgs mask D (stack D uₙ) vₙ := by
  intro i
  have y := p i
  split at y <;> rename_i k
  · rw [ite_eq_left k]
    exact ((window_self m).fetch_args (cantor_mem m) b (c i) i).mpr y
  rw [ite_eq_right k]
  exact Listing.ordinal_iff.mpr (o.mem y)

end
end VerificationMaster.Goldberg
