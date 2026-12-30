module

public import AbcConjecture.Foundations.Places.LocalData.PlaceZero
public import AbcConjecture.Foundations.Places.LocalData.Pairs
public import AbcConjecture.Foundations.Places.Bars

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

structure Local (ℓ : ℕ) where
  R : VolumeRealization LeveledPartitionParty.Plus (Z.Δ ℓ)
  act : R.T.Act (GG Name)
  act_U : ∀ (g : GG Name) x, x.Plus → act.app g (R.U x) = R.U (x.move g.1)
  bars : Bars Z.M R.T
  bar_step : ∀ x b, x.Plus → bars.bar ((Z.F x).step b) = R.ray x b

theorem range_leveledPartitionPartyStepAtom : Set.range (leveledPartitionPartyStepAtom LeveledPartitionParty.Plus Z.F) = stepsOf LeveledPartitionParty.Plus Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem exists_local {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local ℓ) := by
  have hf := Z.model.under_prime hℓ
  obtain ⟨R⟩ := exists_fReal isLeveledPartitionPartyClass_plus Z.model hf
  obtain ⟨a, ha⟩ := R.exists_act isLeveledPartitionPartyClass_plus hf.laws
  have hp := Z.pairLaw hℓ R
  obtain ⟨b, hb⟩ := exists_bars Z.M Z.rep.mass R.T (leveledPartitionPartyStepAtom LeveledPartitionParty.Plus Z.F) (fun p => R.ray p.1.1 p.2)
    (fun ι _ => by rw [Z.range_leveledPartitionPartyStepAtom]; exact Z.gen ι)
    (fun p => (R.pure_ray isLeveledPartitionPartyClass_plus hf.laws hp p.1.2 p.2).1)
    ⟨(⟨_, isLeveledPartitionPartyClass_plus.zero⟩, 0), by
      change (Z.F LeveledPartitionParty.zero).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.ray_zero isLeveledPartitionPartyClass_plus hf.laws hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.rk_span_ray hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace Local
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local ℓ)
include hℓ
theorem atPrime : D.R.T.AtPrime ℓ := D.R.atPrime hℓ isLeveledPartitionPartyClass_plus Z.model
theorem act_bar (g : GG Name) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.bars.bar S) = D.bars.bar ((Z.partitionPartyModelAtZero.act.hom g).app ι S) := by
  refine D.bars.act_bar Z.rep.mass Z.partitionPartyModelAtZero.act Z.partitionPartyModelAtZero.act_length D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.partitionPartyModelAtZero.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.partitionPartyModelAtZero.act_F g x b hx
  refine Eq.trans ?_ (congrArg D.bars.bar e).symm
  rw [D.bar_step x b hx, D.bar_step _ b (hx.move g.2)]
  exact D.R.act_ray isLeveledPartitionPartyClass_plus (Z.model.under_prime hℓ).laws (Z.pairLaw hℓ D.R) D.act D.act_U g hx b
end Local
end Full

end AbcFoundations
