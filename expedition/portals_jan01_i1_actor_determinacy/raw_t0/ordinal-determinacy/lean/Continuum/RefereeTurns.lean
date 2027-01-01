import Continuum.RefereeAdvance
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "Z₀" => Positions M w.state
variable {σ₀ : Letter w.state} {y₀ : Letter K}


def Duo (W K B H V R I A U t s : Z) :=
  ∃ n ∈ W, ∃ i ∈ W, pair n i ∈ I ∧ ∃ j ∈ W, Succ i j ∧ ∃ l ∈ W, Succ j l ∧
  ∃ d ∈ W, Succ l d ∧ ∃ p ∈ U, ∃ q ∈ U, ∃ u ∈ U, ∃ v ∈ U, t = pair p q ∧ s = pair u v ∧
    FitsRow K B H V l d u ∧ FitsRow K B H V l d v ∧
    ∃ a ∈ K, ∃ b ∈ K, ∃ x ∈ K, ∃ y ∈ K,
      Advance K B H V R i j l p u a b ∧ Advance K B H V R i j l q v x y ∧
      ((n ∈ A ∧ b ∈ x) ∨ (n ∉ A ∧ y ∈ a))

def steps (w : Weak.Program M K) (A : Z) :=
  filterPairs (prod (states M K w.state) (states M K w.state))
    (Duo omegaZ K w.state (Positions M K) (Positions M w.state) w.rule
      (rounds .second) A (cell M K w.state))

theorem steps_in (m : ModelsZF M) (k : K ∈ M) (a : A ∈ M) : steps w A ∈ M := by
  let c := fun i : Fin 9 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 9) → Z) =>
      Duo (v (c 0)) (v (c 1)) (v (c 2)) (v (c 3)) (v (c 4)) (v (c 5)) (v (c 6))
        (v (c 7)) (v (c 8)) (v (some none)) (v none)) := by
    unfold Duo Succ FitsRow
    iterate 2 apply Expressible.bounded
    iterate 4
      apply Expressible.conj (by firstOrder)
      apply Expressible.bounded
    iterate 3 apply Expressible.bounded
    iterate 4 apply Expressible.conj (by firstOrder)
    iterate 4 apply Expressible.bounded
    iterate 2 apply Expressible.conj (by apply advance_code)
    firstOrder
  have s := states_in m k w.states
  exact Long.filter_in m (m.product s s) e
    (i := ![omegaZ,K,b₀,H₀,Z₀,r₀,rounds .second,A,cell M K b₀])
    (by
      intro j; fin_cases j
      · exact m.omega_mem
      · exact k
      · exact w.states
      · exact positions_in m k
      · exact positions_in m w.states
      · exact w.instructions
      · exact rounds_mem m _
      · exact a
      exact cell_in m k w.states) (fun _ _ _ => Iff.rfl)

end
end CanonicalContinuum.RefereePlay
