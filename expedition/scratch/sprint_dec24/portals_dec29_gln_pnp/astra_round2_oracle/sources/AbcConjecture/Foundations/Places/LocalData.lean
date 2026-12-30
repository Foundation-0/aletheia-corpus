module

public import AbcConjecture.Foundations.Places.LocalData.Defs
import AbcConjecture.Foundations.Places.FiltrationJoin.Join
import AbcConjecture.Foundations.Places.JoinSpan.Join
import AbcConjecture.Foundations.Places.ModelTags.Laws
import AbcConjecture.Foundations.Places.NormalRay.TruncationLimits
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace Full

private theorem J_two (Z : Full) {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) (β β' : ℝ) :
    Z.J (Sys.two x β x' β') = ((Z.F x).addConst β ⊔ (Z.F x').addConst β').mean := by
  have units : HasUnits (Sys.two x β x' β').v := (Sys.valid_two hx hx' β β').2
  rw [← Z.rep.deg _ (Sys.valid_two hx hx' β β'), joinDeg_eq, joinDegree_eq_mean Z.rep.mass units]
  refine congrArg _ (Fil.ext (funext fun b => ?_))
  rw [joinFil_step, colSpan_eq_span, PP.Sub.span_bool]
  exact congrArg₂ _ (PP.Sub.col_one _) (PP.Sub.col_one _)

namespace Local
variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local ℓ)
include hℓ

private theorem isJoin_U {x : LeveledPartitionParty Name} (hx : x.Plus) : D.bars.IsJoin (Z.F x) (D.R.U x) := by
  simpa only [Bars.IsJoin, D.bar_step x _ hx] using
    D.R.isCSup_ray isLeveledPartitionPartyClass_plus (Z.model.under_prime hℓ).laws (Z.pairLaw hℓ D.R) hx

private theorem vol_two {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) (β β' : ℝ) :
    D.R.T.toNormSys.vol (D.R.T.pw (-β) (D.R.U x) ⊔ D.R.T.pw (-β') (D.R.U x')) =
      ((Z.F x).addConst β ⊔ (Z.F x').addConst β').mean := by
  rw [← Z.J_two hx hx', Z.model.laws.two_eq_pair hx hx', ← Z.pair_eq hℓ D.R hx hx',
    ← (Z.model.under_prime hℓ).laws.two_eq_pair hx hx', ← D.R.value _ (Sys.valid_two hx hx' β β'), PP.Sub.span_bool]
  exact congrArg _ (congrArg₂ _ (PP.Sub.col_one _).symm (PP.Sub.col_one _).symm)

private theorem bar_sup_le_rayAt {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) (b b' t : ℝ) :
    D.bars.bar ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.rayAt x b t ⊔ D.R.rayAt x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : LeveledPartitionParty Name}, y.Plus → (y.scale (Real.exp t)).Plus := fun hy => isLeveledPartitionPartyClass_plus.scale hy pos
  have step : ∀ {y : LeveledPartitionParty Name}, y.Plus → ∀ a,
      ((Z.F (y.scale (Real.exp t))).addConst (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.scale (Real.exp t)) = _ := Z.rep.F_scale isLeveledPartitionPartyClass_plus Z.model hy ne
    rw [Fil.addConst_step, scale, Fil.smul_step ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.isJoin_U hℓ (plus hx)).addConst (-(Real.exp t * b))).bar_sup_le Z.rep.mass
    ((D.isJoin_U hℓ (plus hx')).addConst (-(Real.exp t * b'))) (D.vol_two hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem near_ray {x : LeveledPartitionParty Name} (hx : x.Plus) (b φ : ℝ) :
    D.R.T.toPreLen.Near atTop (D.R.rayAt x b) fun _ => D.R.T.win φ (D.R.ray x b) := by
  refine (Closed.exists_closed_inf_tendsto_rel_window (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.power_mem_aux _ _ (D.R.mem _ ?_)))
    (D.R.antitone_rayAt isLeveledPartitionPartyClass_plus (Z.model.under_prime hℓ).laws (Z.pairLaw hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ isLeveledPartitionPartyClass_plus.zero
  · exact isLeveledPartitionPartyClass_plus.scale hx (Real.exp_pos t)

theorem bar_sup_step {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) (b b' : ℝ) :
    D.bars.bar ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.bars.bar ((Z.F x).step b) ⊔ D.bars.bar ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.bars.bar S ∈ D.R.T.C Unit := fun S => (D.bars.pure S).1.1
  refine le_antisymm (Closed.le_of_le_window (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.bars.bar.mono.le_map_sup _ _)
  rw [D.bar_step x b hx, D.bar_step x' b' hx', Closed.win, sup_sup_distrib_right]
  exact D.R.T.toLen.le_of_near (((D.near_ray hℓ hx b φ).sup (D.near_ray hℓ hx' b' φ)).mono
    (.of_forall (D.bar_sup_le_rayAt hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem rk_span_pow {m : ℕ} (c : Copies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → LeveledPartitionParty Name) (a : κ → ℝ) (h : ∀ i j, (x i j).IsOn (c.I j)) :
    D.R.T.rk (PP.Sub.span v fun i => D.R.ray (c.pow (x i)) (a i)) =
      D.R.T.rk (PP.Sub.span v fun i => D.R.ray (LeveledPartitionParty.addList (List.ofFn (x i))) (a i)) := by
  have key := D.R.ell_span_congr isLeveledPartitionPartyClass_plus (Z.model.under_prime hℓ).laws (Z.pairLaw hℓ D.R)
    (κ₀ := {y : Fin m → LeveledPartitionParty Name // ∀ j, (y j).IsOn (c.I j)}) (fun y => LeveledPartitionParty.addList (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.plus_pow y.2).2) (fun y => (c.plus_pow y.2).1)
    ⟨⟨fun _ => LeveledPartitionParty.zero, fun _ => LeveledPartitionParty.isOn_zero⟩, c.pow_zero.2, c.pow_zero.1⟩ 1 one_pos
    (fun v y ξ β hξ hv => by
      simpa only [one_mul, (c.pow_scale (hξ _) _).1, (c.pow_scale (hξ _) _).2] using
        Z.powΔ ℓ hℓ c v (fun i j => ((y i).1 j).scale (ξ i)) β hv fun i j => ((y i).2 j).scale (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end Local
end Full

end AbcFoundations
