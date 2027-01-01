import Goldberg.AnswerLaws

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

theorem Window.reply_iff (d : Window D U) (k : hasBoard U (Cantor D) omegaZ B)
    (h : IsFunc (Cantor D) E G) (s : IsFunc (Cantor D) (Cantor D) S)
    (a : x ∈ Cantor D) :
    secondMove U omegaZ ∅ (Cantor D) E G (strategyZ σ) S i x ↔
      layer D (strategyZ σ) (ev G) (ev S) i x := by
  constructor
  · rintro ⟨q,b,r,⟨_,_,u,v⟩,_,w,p,l⟩
    obtain rfl := (d.side_iff _ r.1).mp u
    obtain rfl := (d.side_iff _ r.1).mp p
    exact ⟨_,(d.plays_iff _ b).mp r,(ev_eq (isFunc_iff.mp s).2.1 v).symm,
      (indicates_iff h w).mp l⟩
  rintro ⟨q,u,p,l⟩
  have z : q ∈ sequences D omegaZ := (mem_sep.mp u).1
  have r := (mem_sep.mp z).2
  have y := play_old z
  have b := d.play_in k y r
  exact ⟨_,b,(d.plays_iff _ b).mpr u,⟨_,side_real d.model _ y,(d.side_iff _ r).mpr rfl,
    p.symm ▸ Boundary.entry s a⟩,_,side_real d.model _ y,(d.side_iff _ r).mpr rfl,
    (indicates_iff h (side_real d.model _ y)).mpr l⟩

def comesBefore (I P x y : Z) :=
  ∃ i ∈ I, pair x i ∈ P ∧ ∃ j ∈ I, pair y j ∈ P ∧ i ∈ j

theorem comesBefore_iff (h : IsFunc X I P) (a : x ∈ X) (b : y ∈ X) :
    comesBefore I P x y ↔ ev P x ∈ ev P y := by
  constructor
  · rintro ⟨_,_,u,_,_,v,k⟩
    rwa [ev_eq (isFunc_iff.mp h).2.1 u,ev_eq (isFunc_iff.mp h).2.1 v]
  exact fun k => ⟨_,value h a,Boundary.entry h a,_,value h b,Boundary.entry h b,k⟩

def secondLaw (U w o X I P E G F S c : Z) :=
  (∀ x ∈ X, ∀ i ∈ I, (∃ z ∈ X, pair x z ∈ S ∧ indicates E G z i) ↔
    ∃ y ∈ X, comesBefore I P y x ∧ secondMove U w o X E G F S i y) ∧
  ∀ i ∈ I, indicates E G c i ↔ ∃ y ∈ X, secondMove U w o X E G F S i y

theorem secondLaw_code (w o x i p e g f s c : α) :
    Expressible (fun U v => secondLaw U (v w) (v o) (v x) (v i) (v p) (v e) (v g)
      (v f) (v s) (v c)) := by
  unfold secondLaw
  apply Expressible.conj
  · iterate 2 apply Expressible.boundedAll
    apply Expressible.iff
    · unfold indicates; firstOrder
    apply Expressible.bounded
    apply Expressible.conj
    · unfold comesBefore; firstOrder
    exact secondMove_code _ _ _ _ _ _ _ _ _
  apply Expressible.boundedAll
  apply Expressible.iff (indicates_code _ _ _ _)
  apply Expressible.bounded
  exact secondMove_code _ _ _ _ _ _ _ _ _

end
end VerificationMaster.Goldberg
