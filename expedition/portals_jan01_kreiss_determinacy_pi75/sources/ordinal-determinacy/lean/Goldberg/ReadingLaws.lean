import Goldberg.MoveReplies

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

def readStart (D I F c : Z) (f : Z → Z) :=
  ∀ i ∈ I, i ∈ f c ↔ ∃ q ∈ (sequences D omegaZ).sep (fun x =>
      ∀ j ∈ Weak.Device.rounds .first D, pair (graphOn j (ev x)) (ev x j) ∈ F),
    i ∈ f (Game.side .first q)

def layer (D F : Z) (f g : Z → Z) (i x : Z) :=
  ∃ q ∈ (sequences D omegaZ).sep (fun y =>
      ∀ j ∈ Weak.Device.rounds .second D, pair (graphOn j (ev y)) (ev y j) ∈ F),
    Game.side .first q = g x ∧ i ∈ f (Game.side .second q)

def readLayer (D I P F : Z) (f g : Z → Z) :=
  ∀ x ∈ Cantor D, ∀ i ∈ I, i ∈ f (g x) ↔
    ∃ y ∈ Cantor D, ev P y ∈ ev P x ∧ layer D F f g i y

def readFinish (D I F c : Z) (f g : Z → Z) :=
  ∀ i ∈ I, i ∈ f c ↔ ∃ y ∈ Cantor D, layer D F f g i y

structure ReadingLaws (D I P : Z) (f : Z → Z) : Prop where
  model : ModelsZF D
  ordinal : I.IsOrdinal
  cover : RealCover D I P
  internal : Fn D f
  domain : ∀ x ∈ Cantor D, f x ⊆ I
  adjoin : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∃ c ∈ Cantor D,
    ∀ i ∈ I, i ∈ f c ↔ i = ev P y ∨ i ∈ f x
  beginAt : ∀ σ : Strat, strategyZ σ ∈ D → ∃ c ∈ Cantor D, readStart D I (strategyZ σ) c f
  iterate : ∀ σ : Strat, strategyZ σ ∈ D → ∃ g : Z → Z, ∃ c ∈ Cantor D,
    (∀ x ∈ Cantor D, g x ∈ Cantor D) ∧ readLayer D I P (strategyZ σ) f g ∧
      readFinish D I (strategyZ σ) c f g

variable {f g : Z → Z}

theorem ReadingLaws.onto (d : ReadingLaws D I P f) (b : i ∈ I) :
    ∃ x ∈ Cantor D, ev P x = i := im_iff.mp (d.cover.2.2 b)

theorem ReadingLaws.sub (d : ReadingLaws D I P f) (r : Seat) (s : Seat)
    (h : q ∈ Game.replies D r σ) : f (Game.side s q) ⊆ I :=
  d.domain _ (side_real d.model _ (play_old (Game.seq h)))

end
end VerificationMaster.Goldberg
