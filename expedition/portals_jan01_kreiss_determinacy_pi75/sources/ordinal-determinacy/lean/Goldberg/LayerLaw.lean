import Goldberg.ReplyLaw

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

theorem Window.secondLaw_iff (d : Window D U) (k : hasBoard U (Cantor D) omegaZ B)
    (p : IsFunc (Cantor D) I P) (h : IsFunc (Cantor D) E G)
    (s : IsFunc (Cantor D) (Cantor D) S) (a : c ∈ Cantor D) :
    secondLaw U omegaZ ∅ (Cantor D) I P E G (strategyZ σ) S c ↔
      readLayer D I P (strategyZ σ) (ev G) (ev S) ∧
        readFinish D I (strategyZ σ) c (ev G) (ev S) := by
  unfold secondLaw readLayer readFinish
  apply and_congr
  · refine forall_congr' fun x => forall_congr' fun u =>
      forall_congr' fun i => forall_congr' fun _ => ?_
    apply iff_congr
    · constructor
      · rintro ⟨_,b,v,l⟩
        rw [ev_eq (isFunc_iff.mp s).2.1 v]
        exact (indicates_iff h b).mp l
      exact fun r => ⟨_,value s u,Boundary.entry s u,(indicates_iff h (value s u)).mpr r⟩
    exact exists_congr fun _ => and_congr_right fun b =>
      and_congr (comesBefore_iff p b u) (d.reply_iff k h s b)
  exact forall_congr' fun _ => forall_congr' fun _ => iff_congr (indicates_iff h a)
    (exists_congr fun _ => and_congr_right fun b => d.reply_iff k h s b)

def adjoinLaw (X I P E G : Z) :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ c ∈ X,
    ∀ i ∈ I, indicates E G c i ↔ pair y i ∈ P ∨ indicates E G x i

theorem adjoinLaw_iff (p : IsFunc X I P) (h : IsFunc X E G) :
    adjoinLaw X I P E G ↔
      ∀ x ∈ X, ∀ y ∈ X, ∃ c ∈ X, ∀ i ∈ I, i ∈ ev G c ↔ i = ev P y ∨ i ∈ ev G x := by
  unfold adjoinLaw
  refine forall_congr' fun x => forall_congr' fun a =>
    forall_congr' fun y => forall_congr' fun b =>
    exists_congr fun c => and_congr_right fun r =>
    forall_congr' fun i => forall_congr' fun _ => ?_
  rw [indicates_iff h r,indicates_iff h a]
  exact iff_congr Iff.rfl (or_congr
    ⟨fun e => (ev_eq (isFunc_iff.mp p).2.1 e).symm,
      fun e => e.symm ▸ Boundary.entry p b⟩ Iff.rfl)

end
end VerificationMaster.Goldberg
