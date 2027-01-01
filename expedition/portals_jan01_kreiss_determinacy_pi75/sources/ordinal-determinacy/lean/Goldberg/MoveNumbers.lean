import Goldberg.FirstPresentation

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

def moveAddress (D p i : Z) :=
  ∃ n ∈ omegaZ, IsFunc n omegaZ p ∧ ∃ H ∈ D, certificate D p n H ∧ ev H n = i

theorem moveAddress_iff (m : ModelsZF D) (l : Pos) :
    moveAddress D (posZ l) i ↔ i = natZ (Stronger.Cone.code l) := by
  constructor
  · rintro ⟨n,b,a,H,_,t,rfl⟩
    obtain ⟨k,rfl⟩ := omegaZ_cases b
    obtain ⟨r,u,f⟩ := posZ_onto a
    obtain rfl := posZ_injective f
    subst k
    rw [cert_codes m _ t _ le_rfl,List.take_length]
  rintro rfl
  obtain ⟨_,a,c⟩ := certificate_exists m l
  exact ⟨_,natZ_in_omega _,posZ_isFunc _,_,a,c,
    by rw [cert_codes m l c _ le_rfl,List.take_length]⟩

def moveNumber (D p : Z) := pickValue D (moveAddress D p)

theorem move_unique (m : ModelsZF D) (a : moveAddress D p i) (b : moveAddress D p j) :
    i = j := by
  have h := a
  obtain ⟨_,q,l,_⟩ := h
  obtain ⟨n,rfl⟩ := omegaZ_cases q
  obtain ⟨s,_,rfl⟩ := posZ_onto l
  exact ((moveAddress_iff m s).mp a).trans ((moveAddress_iff m s).mp b).symm

theorem moveNumber_fn (m : ModelsZF D) : Fn D (moveNumber D) := by
  have a := m.omega_mem
  have b := natZ_mem m 0
  have z := m.empty
  have c := table_mem m
  apply Tm.pickValueOf (p := fun v x => moveAddress D (v ()) x) m
  · unfold moveAddress certificate num
    uniform
  exact fun _ _ _ _ _ _ => move_unique m

theorem move_number (m : ModelsZF D) (l : Pos) :
    moveNumber D (posZ l) = natZ (Stronger.Cone.code l) :=
  pickValue_eq (p := moveAddress D (posZ l)) (fun _ _ _ _ => move_unique m)
    (natZ_mem m _) ((moveAddress_iff m _).mpr rfl)

theorem play_box_small (m : ModelsZF D) :
    Emb D (prod (Positions D omegaZ) omegaZ) omegaZ := by
  apply emb_of_fn m (m.product (positions_in m m.omega_mem) m.omega_mem)
    (q := fun x => num D (moveNumber D (left x)) (right x))
  · have h := moveNumber_fn m
    have g := table_mem m
    unfold num left right
    model
  · intro _ a
    obtain ⟨p,i,_,j,rfl⟩ := mem_prod.mp a
    obtain ⟨l,rfl⟩ := as_list i
    rw [left_pair,right_pair,move_number m]
    exact num_mem m (natZ_in_omega _) j
  intro _ a _ b
  obtain ⟨p,i,_,j,rfl⟩ := mem_prod.mp a
  obtain ⟨q,r,_,s,rfl⟩ := mem_prod.mp b
  obtain ⟨l,rfl⟩ := as_list i
  obtain ⟨k,rfl⟩ := as_list r
  rw [left_pair,right_pair,left_pair,right_pair,move_number m,move_number m,
    num_inj m (natZ_in_omega _) j (natZ_in_omega _) s]
  rintro ⟨e,rfl⟩
  rw [code_inj (natZ_inj.mp e)]

end
end VerificationMaster.Goldberg
