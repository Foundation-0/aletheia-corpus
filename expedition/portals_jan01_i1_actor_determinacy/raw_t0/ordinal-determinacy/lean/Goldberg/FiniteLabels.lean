import Goldberg.ColumnsAt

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

def indexedBy (U K P T : Z) : {n : ℕ} → (Fin n → Bool) → (Fin n → Z) → Z → Prop
  | 0,_,_,i => T = i
  | _+1,b,v,i =>
    if b 0 then indexedBy U K P T (Fin.tail b) (Fin.tail v) i else
      ∃ j ∈ K, cellAt U P (v 0) j i ∧ indexedBy U K P T (Fin.tail b) (Fin.tail v) j

theorem indexedBy_code (mask : Fin n → Bool) (k p t i : α) (j : Fin n → α) :
    Expressible (fun U v => indexedBy U (v k) (v p) (v t) mask (v ∘ j) (v i)) := by
  induction n generalizing α with
  | zero =>
    simp only [indexedBy]
    firstOrder
  | succ n ih =>
    simp only [indexedBy]
    split
    · exact ih _ _ _ _ _ (Fin.tail j)
    apply Expressible.bounded
    apply Expressible.conj
    · unfold cellAt
      firstOrder
    exact ih _ _ _ _ _ (some ∘ Fin.tail j)

theorem Grid.encodes (q : Grid D K P) (h : T ∈ K) (b : boundedArgs mask uₙ K vₙ) :
    ∃ i ∈ K, indexedBy D K P T mask vₙ i := by
  induction n with
  | zero => exact ⟨_,h,rfl⟩
  | succ n ih =>
    obtain ⟨j,a,r⟩ := ih (mask := Fin.tail mask) (uₙ := Fin.tail uₙ) (vₙ := Fin.tail vₙ)
      (fun i => b i.succ)
    have y := b 0
    split at y
    · rename_i c
      exact ⟨_,a,by rw [indexedBy,ite_eq_left c]; exact r⟩
    rename_i c
    obtain ⟨_,f,d⟩ := q.cell y a
    exact ⟨_,f,by rw [indexedBy,ite_eq_right c]; exact ⟨_,a,d,r⟩⟩

theorem Grid.uniqueLabel (q : Grid D K P)
    (a : indexedBy D K P T mask uₙ i) (b : indexedBy D K P S mask vₙ i) :
    T = S ∧ ∀ j, mask j ≠ true → uₙ j = vₙ j := by
  induction n generalizing i with
  | zero => exact ⟨Eq.trans (show T = i from a) (Eq.symm b),fun j => j.elim0⟩
  | succ n ih =>
    rw [indexedBy] at a b
    split at a <;> rename_i c
    · rw [ite_eq_left c] at b
      obtain ⟨e,g⟩ := ih a b
      exact ⟨e,Fin.cases (fun v => (v c).elim) g⟩
    rw [ite_eq_right c] at b
    obtain ⟨_,_,e,r⟩ := a
    obtain ⟨_,_,f,s⟩ := b
    obtain ⟨y,rfl⟩ := q.decode e f
    obtain ⟨z,g⟩ := ih r s
    exact ⟨z,Fin.cases (fun _ => y) g⟩

end
end VerificationMaster.Goldberg
