import Goldberg.MoveBoard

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

def atRound : Seat → Z → Z → Z → Z → Z → Prop
  | .first => fun U w o i j => addTest U w o i i j
  | .second => fun U w o i j => ∃ k ∈ w, addTest U w o i i k ∧ Succ k j

theorem atRound_code (r : Seat) (w o i j : α) :
    Expressible (fun U v => atRound r U (v w) (v o) (v i) (v j)) := by
  cases r
  · exact add_test_code _ _ _ _ _
  unfold atRound
  apply Expressible.bounded
  apply Expressible.conj (add_test_code _ _ _ _ _)
  unfold Succ
  firstOrder

theorem Window.round (d : Window D U) (r : Seat) (n : ℕ) (h : j ∈ omegaZ) :
    atRound r U omegaZ ∅ (natZ n) j ↔ j = natZ (playerIndex r n) := by
  have e : (∅ : Z) = natZ 0 := by simp [natZ]
  cases r
  · rw [e,playerIndex,two_mul]
    exact add_test_iff d.graphs _ _ h
  rw [atRound,e,playerIndex,two_mul]
  constructor
  · rintro ⟨k,b,c,a⟩
    obtain rfl := (add_test_iff d.graphs _ _ b).mp c
    exact ((succ_iff _ _).mp a).symm
  rintro rfl
  exact ⟨_,natZ_in_omega _,(add_test_iff d.graphs _ _ (natZ_in_omega _)).mpr rfl,
    (succ_iff _ _).mpr rfl⟩

theorem Window.turn_iff (d : Window D U) (r : Seat) :
    j ∈ Weak.Device.rounds r D ↔
      j ∈ omegaZ ∧ ∃ i ∈ omegaZ, atRound r U omegaZ ∅ i j := by
  constructor
  · intro b
    obtain ⟨n,rfl⟩ := omegaZ_cases (mem_sep.mp b).1
    exact ⟨natZ_in_omega _,_,natZ_in_omega _,
      (d.round _ _ (natZ_in_omega _)).mpr
        (congrArg natZ (turn_index ((Weak.Device.round_iff d.model _).mp b)))⟩
  rintro ⟨b,_,a,g⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain rfl := (d.round _ _ b).mp g
  exact (Weak.Device.round_iff d.model _).mpr (player_turn _ _)

def digitSide (r : Seat) (U w o q y : Z) :=
  ∃ k ∈ w, Join.Numeral 1 k ∧ (∀ i ∈ y, i ∈ w) ∧
    ∀ i ∈ w, i ∈ y ↔ ∃ j ∈ w, atRound r U w o i j ∧ pair j k ∈ q

theorem digitSide_code (r : Seat) (w o q y : α) :
    Expressible (fun U v => digitSide r U (v w) (v o) (v q) (v y)) := by
  unfold digitSide
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff (Expressible.member _ _)
  apply Expressible.bounded
  exact (atRound_code _ _ _ _ _).conj (Expressible.link _ _ _)

theorem Window.side_iff (d : Window D U) (r : Seat) (e : IsFunc omegaZ omegaZ q) :
    digitSide r U omegaZ ∅ q y ↔ y = Game.side r q := by
  have h (i) (b : i ∈ omegaZ) :
      (∃ j ∈ omegaZ, atRound r U omegaZ ∅ i j ∧ pair j (natZ 1) ∈ q) ↔ i ∈ Game.side r q := by
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    rw [side_nat]
    constructor
    · rintro ⟨_,k,u,a⟩
      obtain rfl := (d.round _ _ k).mp u
      exact ev_eq (isFunc_iff.mp e).2.1 a
    intro a
    exact ⟨_,natZ_in_omega _,(d.round _ _ (natZ_in_omega _)).mpr rfl,
      a ▸ Boundary.entry e (natZ_in_omega (playerIndex r n))⟩
  constructor
  · rintro ⟨k,_,l,s,g⟩
    obtain rfl := Join.numeral_iff.mp l
    ext i
    by_cases b : i ∈ omegaZ
    · exact (g _ b).trans (h _ b)
    exact iff_of_false (fun a => b (s _ a)) (fun a => b (mem_sep.mp a).1)
  rintro rfl
  exact ⟨_,natZ_in_omega _,Join.numeral_iff.mpr rfl,fun _ a => (mem_sep.mp a).1,
    fun _ b => (h _ b).symm⟩

end
end VerificationMaster.Goldberg
