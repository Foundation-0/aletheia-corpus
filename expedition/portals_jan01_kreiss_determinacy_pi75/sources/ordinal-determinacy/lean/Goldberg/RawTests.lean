import Goldberg.RawReads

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

def five (U w o X L G H j a b c t i k : Z) :=
  (j = natZ 0 ∧ i ∈ k) ∨
  (j = natZ 1 ∧ ∀ y ∈ L, rawHit U G b y ↔ ¬ rawHit U G a y) ∨
  (j = natZ 2 ∧ ¬ ∃ y ∈ L, ∀ r ∈ X, listHas U w o X t r → rawHit U G r y) ∨
  (j = natZ 3 ∧ ∀ y ∈ L, rawHit U G b y ↔ rawPair U H c i y) ∨
  (j = natZ 4 ∧ ∀ y ∈ L, rawHit U G b y ↔ rawPair U H c y i)

theorem five_code (w o x l g h j a b c t i k : α) :
    Expressible (fun U v => five U (v w) (v o) (v x) (v l) (v g) (v h)
      (v j) (v a) (v b) (v c) (v t) (v i) (v k)) := by
  unfold five rawHit rawPair
  apply Expressible.disj ((numeral_exp _ _).conj (Expressible.member _ _))
  apply Expressible.disj
  · apply Expressible.conj (numeral_exp _ _)
    firstOrder
  apply Expressible.disj
  · apply Expressible.conj (numeral_exp _ _)
    apply Expressible.neg
    apply Expressible.bounded
    apply Expressible.boundedAll
    apply Expressible.impl (listHas_code _ _ _ _ _)
    firstOrder
  apply Expressible.disj <;> apply Expressible.conj (numeral_exp _ _) <;> firstOrder

theorem Window.five_iff (d : Window D U) (g : G ∈ U) (h : H ∈ U) (e : t ∈ Cantor D) :
    five U omegaZ ∅ (Cantor D) L G H j a b c t (ev F a) (ev F b) ↔
    Sample.check (Sample.pack L F G H) j a b c (listValue D t) := by
  have eq (y) : (∀ r ∈ Cantor D, listHas U omegaZ ∅ (Cantor D) t r → rawHit U G r y) ↔
      ∀ r ∈ listValue D t, y ∈ ev G r := by
    constructor
    · intro p _ q
      have z := (countable_parts (list_small d.model e)).2 q
      exact (rawHit_iff d.trans g).mp (p _ z ((d.listHas_iff e z).mpr q))
    exact fun p _ z q => (rawHit_iff d.trans g).mpr (p _ ((d.listHas_iff e z).mp q))
  simp only [five,eq]
  simp only [rawHit_iff d.trans g,rawPair_iff d.trans h,Sample.check,Sample.lt,Sample.neg,
    Sample.void,Sample.across,Sample.down,Sample.pt,Sample.un,Sample.bin,Sample.pack,
    left_pair,right_pair]

end
end VerificationMaster.Goldberg
