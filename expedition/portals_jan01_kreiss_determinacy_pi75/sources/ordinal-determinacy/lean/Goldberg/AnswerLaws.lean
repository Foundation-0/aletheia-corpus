import Goldberg.OpenGame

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

def indicates (E G x i : Z) := ∃ A ∈ E, pair x A ∈ G ∧ i ∈ A

theorem indicates_code (e g x i : α) :
    Expressible (fun _ v => indicates (v e) (v g) (v x) (v i)) := by
  unfold indicates
  firstOrder

theorem indicates_iff (h : IsFunc X E G) (b : x ∈ X) : indicates E G x i ↔ i ∈ ev G x := by
  constructor
  · rintro ⟨_,_,l,r⟩
    rwa [ev_eq (isFunc_iff.mp h).2.1 l]
  exact fun t => ⟨_,value h b,Boundary.entry h b,t⟩

def firstLaw (U w o X I E G F c : Z) :=
  ∀ i ∈ I, indicates E G c i ↔ ∃ q ∈ U, playsFor .first U w o F q ∧
    ∃ y ∈ X, digitSide .first U w o q y ∧ indicates E G y i

theorem firstLaw_code (w o x i e g f c : α) :
    Expressible (fun U v => firstLaw U (v w) (v o) (v x) (v i) (v e) (v g) (v f) (v c)) := by
  unfold firstLaw
  apply Expressible.boundedAll
  apply Expressible.iff (indicates_code _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (playsFor_code _ _ _ _ _)
  apply Expressible.bounded
  exact (digitSide_code _ _ _ _ _).conj (indicates_code _ _ _ _)

theorem Window.firstLaw_iff (d : Window D U) (k : hasBoard U (Cantor D) omegaZ B)
    (h : IsFunc (Cantor D) E G) (a : c ∈ Cantor D) :
    firstLaw U omegaZ ∅ (Cantor D) I E G (strategyZ σ) c ↔
      readStart D I (strategyZ σ) c (ev G) := by
  unfold firstLaw readStart
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [indicates_iff h a]
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨q,b,r,_,v,s,l⟩
    obtain rfl := (d.side_iff _ r.1).mp s
    exact ⟨_,(d.plays_iff _ b).mp r,(indicates_iff h v).mp l⟩
  rintro ⟨q,u,l⟩
  have z : q ∈ sequences D omegaZ := (mem_sep.mp u).1
  have r := (mem_sep.mp z).2
  have y := play_old z
  have b := d.play_in k y r
  exact ⟨_,b,(d.plays_iff _ b).mpr u,_,side_real d.model _ y,(d.side_iff _ r).mpr rfl,
    (indicates_iff h (side_real d.model _ y)).mpr l⟩

def secondMove (U w o X E G F S i x : Z) :=
  ∃ q ∈ U, playsFor .second U w o F q ∧
    (∃ y ∈ X, digitSide .first U w o q y ∧ pair x y ∈ S) ∧
    ∃ z ∈ X, digitSide .second U w o q z ∧ indicates E G z i

theorem secondMove_code (w o x e g f s i a : α) :
    Expressible (fun U v => secondMove U (v w) (v o) (v x) (v e) (v g) (v f)
      (v s) (v i) (v a)) := by
  unfold secondMove
  apply Expressible.bound
  apply Expressible.conj (playsFor_code _ _ _ _ _)
  apply Expressible.conj
  · apply Expressible.bounded
    exact (digitSide_code _ _ _ _ _).conj (Expressible.link _ _ _)
  apply Expressible.bounded
  exact (digitSide_code _ _ _ _ _).conj (indicates_code _ _ _ _)

end
end VerificationMaster.Goldberg
