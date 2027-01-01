import Goldberg.CountableParts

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

def hasBoard (U X w B : Z) :=
  (∀ p ∈ U, p ∈ B ↔ ∃ n ∈ w, IsFunc n w p) ∧
  (∃ A ∈ U, productSet B w A ∧ hasParts U X w A) ∧
  ∃ C ∈ U, productSet w w C ∧ hasParts U X w C

theorem hasBoard_code (x w b : α) :
    Expressible (fun U v => hasBoard U (v x) (v w) (v b)) := by
  unfold hasBoard productSet hasParts
  firstOrder

theorem board_zf (m : ModelsZF D) : hasBoard D (Cantor D) omegaZ (Positions D omegaZ) := by
  have w := m.omega_mem
  have a := m.product (positions_in m w) w
  have b := m.product w w
  refine ⟨?_,⟨_,a,productSet_iff.mpr rfl,hasParts_zf m a (play_box_small m)⟩,
    _,b,productSet_iff.mpr rfl,hasParts_zf m b (naturals m)⟩
  intro p h
  refine ⟨fun i => (mem_sep.mp i).2,?_⟩
  rintro ⟨n,j,r⟩
  obtain ⟨k,rfl⟩ := omegaZ_cases j
  obtain ⟨_,_,rfl⟩ := posZ_onto r
  exact Companion.position m w _

theorem Window.position_eq (d : Window D U) (b : B ∈ U) (k : hasBoard U (Cantor D) omegaZ B) :
    B = Positions D omegaZ := by
  ext p
  constructor
  · intro r
    have h := d.trans _ b r
    exact ((board_zf d.model).1 _ (d.old h)).mpr ((k.1 _ h).mp r)
  intro r
  obtain ⟨n,j,t⟩ := (mem_sep.mp r).2
  obtain ⟨_,rfl⟩ := omegaZ_cases j
  exact (k.1 _ (d.home.functions d.trans d.omega t)).mpr ⟨_,j,t⟩

theorem Window.strategy_in (d : Window D U) (k : hasBoard U (Cantor D) omegaZ B)
    (a : F ∈ D) (r : IsFunc B omegaZ F) : F ∈ U := by
  obtain ⟨_,_,e,p⟩ := k.2.1
  rw [productSet_iff.mp e] at p
  exact d.parts p a r.1

theorem Window.play_in (d : Window D U) (k : hasBoard U (Cantor D) omegaZ B)
    (a : F ∈ D) (r : IsFunc omegaZ omegaZ F) : F ∈ U := by
  obtain ⟨_,_,e,p⟩ := k.2.2
  rw [productSet_iff.mp e] at p
  exact d.parts p a r.1

end
end VerificationMaster.Goldberg
