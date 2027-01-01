import Goldberg.RealQueries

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

theorem numeral_exp (n : ℕ) (j : α) :
    Expressible (fun _ v => v j = natZ n) := by
  obtain ⟨p,h⟩ := Join.numeral_code n j
  exact ⟨p,fun _ a _ v b => (h _ a _ v b).trans (Join.numeral_iff.trans eq_comm)⟩

def rawHit (U F r i : Z) := ∃ y ∈ U, pair r y ∈ F ∧ i ∈ y
def rawPair (U F r i j : Z) := ∃ y ∈ U, pair r y ∈ F ∧ pair i j ∈ y
def rawEval (U F r b : Z) := ∀ i ∈ U, i ∈ b ↔ rawHit U F r i

theorem rawHit_iff (h : U.IsTransitive) (f : F ∈ U) :
    rawHit U F r i ↔ i ∈ ev F r := by
  rw [ev,mem_sUnion]
  constructor
  · rintro ⟨y,_,e,k⟩
    have a : y ∈ ⋃₀ (⋃₀ F) :=
      mem_sUnion.mpr ⟨({r,y} : Z),mem_sUnion.mpr ⟨_,e,by simp [pair]⟩,by simp⟩
    exact ⟨y,mem_sep.mpr ⟨a,e⟩,k⟩
  rintro ⟨y,e,k⟩
  have z := (mem_sep.mp e).2
  exact ⟨y,snd_in h (h _ f z),z,k⟩

theorem rawPair_iff (h : U.IsTransitive) (f : F ∈ U) :
    rawPair U F r i j ↔ pair i j ∈ ev F r := rawHit_iff h f

theorem rawEval_iff (h : U.IsTransitive) (f : F ∈ U) (a : b ∈ U) :
    rawEval U F r b ↔ b = ev F r := by
  constructor
  · intro k
    ext i
    constructor
    · exact fun y => (rawHit_iff h f).mp ((k _ (h _ a y)).mp y)
    intro y
    have t := (rawHit_iff h f).mpr y
    obtain ⟨_,e,_,l⟩ := t
    exact (k _ (h _ e l)).mpr ((rawHit_iff h f).mpr y)
  rintro rfl _ _
  exact (rawHit_iff h f).symm

theorem rawEval_code (f r b : α) :
    Expressible (fun U v => rawEval U (v f) (v r) (v b)) := by
  unfold rawEval rawHit
  firstOrder

end
end VerificationMaster.Goldberg
