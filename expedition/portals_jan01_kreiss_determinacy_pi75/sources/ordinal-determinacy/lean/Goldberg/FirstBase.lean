import Goldberg.ReflectMeasures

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

theorem first_base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    firstSup D K ∈ K ∧ Initial D (firstSup D K) ∧
    (∀ i ∈ firstSup D K, Pullback.CutTree.Available D i) ∧
    CommonBase.Presentation D (firstSup D K) ∧ ComparisonStep.Total D (firstSup D K) ∧
    Exclusion.SmallOrders D (firstSup D K) ∧ CutRanks.Thin D (firstSup D K) ∧
    TA.Square.UAAt D (firstSup D K) :=
  ⟨firstSup_below lr.1.1 (Sample.dependent w lr) ad t,first_initial w lr ad t,
    (first_segment w lr ad t).1,first_presentation w lr ad t,first_total w lr ad t,
    first_small w lr ad t,first_thin w lr ad t,(first_comparison w lr ad t).2⟩

theorem from_first_fits (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (q : Sample.Fits D K (firstSup D K)) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Sample.from_base w lr ad t (firstSup_below lr.1.1 (Sample.dependent w lr) ad t)
    (first_initial w lr ad t) (first_small w lr ad t) (first_total w lr ad t) q

end
end VerificationMaster.Goldberg
