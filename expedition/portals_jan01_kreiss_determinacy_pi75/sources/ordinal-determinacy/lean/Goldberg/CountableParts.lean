import Goldberg.MoveNumbers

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

def hasParts (U X w A : Z) :=
  ∃ F ∈ U, (∀ y ∈ A, ∃ i ∈ w, pair i y ∈ F) ∧
    (∀ i ∈ w, ∀ y ∈ A, ∀ z ∈ A, pair i y ∈ F → pair i z ∈ F → y = z) ∧
    ∀ x ∈ X, ∃ B ∈ U, (∀ y ∈ B, y ∈ A) ∧ ∀ y ∈ A, y ∈ B ↔ ∃ i ∈ x, pair i y ∈ F

theorem hasParts_code (x w a : α) :
    Expressible (fun U v => hasParts U (v x) (v w) (v a)) := by
  unfold hasParts
  firstOrder

theorem hasParts_zf (m : ModelsZF D) (a : A ∈ D) (e : Emb D A omegaZ) :
    hasParts D (Cantor D) omegaZ A := by
  obtain ⟨F,h,u,p⟩ := e.lists m a m.omega_mem
  refine ⟨_,h,p,fun _ _ _ _ _ _ c d => u c d,?_⟩
  intro x b
  have y := (mem_powers.mp b).1
  exact ⟨A.sep (fun j => ∃ i ∈ x, pair i j ∈ F),Rel.sep m a (by model),
    fun _ k => (mem_sep.mp k).1,fun _ k => mem_sep.trans (and_iff_right k)⟩

theorem Window.parts (d : Window D U) (h : hasParts U (Cantor D) omegaZ A)
    (b : B ∈ D) (s : B ⊆ A) : B ∈ U := by
  obtain ⟨F,f,u,k,l⟩ := h
  let x := omegaZ.sep fun i => ∃ y ∈ B, pair i y ∈ F
  have r : x ∈ Cantor D := by
    have m := d.model
    have v := d.old f
    exact mem_powers.mpr ⟨Rel.sep m m.omega_mem (by model),sep_subset⟩
  obtain ⟨C,c,p,q⟩ := l x r
  have e : C = B := by
    ext y
    constructor
    · intro t
      obtain ⟨_,j,a⟩ := (q _ (p _ t)).mp t
      obtain ⟨i,_,g,z⟩ := mem_sep.mp j
      exact (k _ i _ (s g) _ (p _ t) z a) ▸ g
    intro t
    obtain ⟨_,j,a⟩ := u _ (s t)
    exact (q _ (s t)).mpr ⟨_,mem_sep.mpr ⟨j,_,t,a⟩,a⟩
  exact e ▸ c

def productSet (A B P : Z) :=
  (∀ p ∈ P, ∃ a ∈ A, ∃ b ∈ B, p = pair a b) ∧ ∀ a ∈ A, ∀ b ∈ B, pair a b ∈ P

theorem productSet_code (a b p : α) :
    Expressible (fun _ v => productSet (v a) (v b) (v p)) := by
  unfold productSet
  firstOrder

theorem productSet_iff : productSet A B P ↔ P = prod A B := by
  constructor
  · rintro ⟨t,u⟩
    ext x
    rw [mem_prod]
    exact ⟨t _,by rintro ⟨_,b,_,c,rfl⟩; exact u _ b _ c⟩
  rintro rfl
  exact ⟨fun _ v => mem_prod.mp v,fun _ b _ c => pair_mem_prod.mpr ⟨b,c⟩⟩

end
end VerificationMaster.Goldberg
