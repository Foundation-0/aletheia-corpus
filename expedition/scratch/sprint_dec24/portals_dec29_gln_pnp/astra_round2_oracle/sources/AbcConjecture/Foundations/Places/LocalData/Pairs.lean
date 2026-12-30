module

public import AbcConjecture.Foundations.Places.Folner.Defs
import AbcConjecture.Foundations.Places.EnfloCube.RankDegree

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace Full
variable (Z : Full)

theorem pair_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (R : VolumeRealization LeveledPartitionParty.Plus (Z.Δ ℓ)) {x x' : LeveledPartitionParty Name} (hx : x.Plus)
    (hx' : x'.Plus) (ϑ : ℝ) : Z.Δ ℓ (Sys.pair x x' ϑ) = Z.J (Sys.pair x x' ϑ) := by
  rcases le_total 0 ϑ with hϑ | hϑ
  · exact EnfloCube.pair_eq_of_nonneg Z hℓ R hx hx' hϑ
  · rw [EnfloCube.pair_swap (Z.model.towers.laws ℓ hℓ) hx hx', EnfloCube.pair_swap Z.model.laws hx hx',
      EnfloCube.pair_eq_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 hϑ)]
theorem pairLaw {ℓ : ℕ} (hℓ : ℓ.Prime) (R : VolumeRealization LeveledPartitionParty.Plus (Z.Δ ℓ)) : PairLaw LeveledPartitionParty.Plus (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.pair_eq hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem rk_span_ray {ℓ : ℕ} (hℓ : ℓ.Prime) (R : VolumeRealization LeveledPartitionParty.Plus (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → LeveledPartitionParty Name) (b : κ → ℝ) (hx : ∀ i, (x i).Plus) :
    R.T.rk (R.T.sat (PP.Sub.span v fun i => R.ray (x i) (b i))) =
      FiniteLengthSystem.lg (colSpan v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [EnfloCube.rkAt, EnfloCube.shiftedSpanLength, zero_add, colSpan_eq_span] using EnfloCube.rkAt_zero Z hℓ R (Z.pairLaw hℓ R) v hx b

end Full

end AbcFoundations
