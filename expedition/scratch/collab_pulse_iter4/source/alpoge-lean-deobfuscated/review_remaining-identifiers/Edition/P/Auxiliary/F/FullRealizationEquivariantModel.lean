/- Reading edition
Builds an equivariant rational model from a full system by choosing a lifted group action,
proving the normal chain condition and a dimension bound for stacked adapted families.
-/

module
public import P.Auxiliary.F.FullLimitConstructionConditionsPart2
public import P.Auxiliary.E.EquivariantModelPermutationAction
import P.Auxiliary.G.GaussianQuadrantGramIdentities

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2
variable (Z : Full2)

theorem chain_of_normal : GaussianStepIntersections PartitionPath.IsFinitelyAdapted Z.F := by
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := Filtration2.norm_gram_of_gaussianQuadrant (x := Z.F x) (y := Z.F x') h
  have e := dist_sq_eq_norm_sq_sub_inner (Z.F x) (Z.F x')
  rw [Z.rep.dist_eq_quantileDist chainClosure_reachable Z.model hx hx' hc, PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1] at e
  rw [(Z.rep.state_comparison_of_same_subset chainClosure_reachable Z.model hx).2, hc.1.norm_sq_eq_pairing] at h₁ e
  rw [(Z.rep.state_comparison_of_same_subset chainClosure_reachable Z.model hx').2, hc.2.1.norm_sq_eq_pairing] at h₃ e
  exact (h a b).trans (gaussianQuadrant_congr_cov (by linarith) (by linarith) (by linarith) a b)
theorem power2 {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ) (h : ∀ i j, (x i j).AdaptedTo (c.I j)) :
    FiniteRankModel.size2 (M := Z.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FiniteRankModel.size2 (M := Z.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        ((Z.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → PartitionPath CoordSlot := fun o => o.elim (fun _ => PartitionPath.zeroPath) x
  have hy : ∀ o j, (y o j).AdaptedTo (c.I j) := fun o j =>
    match o with | none => PartitionPath.topPath_adapted | some i => h i j
  have key := Z.rep.dim_eq_of_functional_eq chainClosure_reachable Z.model (fun o => PartitionPath.listSum2 (List.ofFn (y o)))
    (fun o => c.pow (y o)) (fun o => (c.finite_support_pow_and_list_sum (hy o)).2) (fun o => (c.finite_support_pow_and_list_sum (hy o)).1)
    ⟨none, c.pow_and_list_sum_zero.2, c.pow_and_list_sum_zero.1⟩ (fun o => by
      rw [← (c.finite_support_pow_and_list_sum (hy o)).2.norm_eq_zero_iff2, ← (c.finite_support_pow_and_list_sum (hy o)).1.norm_eq_zero_iff2, c.norm_pow_eq_norm_list_sum (hy o)])
    (fun v' o β hIndex => Z.hPowMem2 c v' (fun i => y (o i)) β hIndex fun i j => hy _ _) v some a
  simp only [SubmoduleModel.Sub.columnImageSpan, Finset.sup_univ_eq_iSup] at key
  exact key

def toEquivariantModel2 : EquivariantModel ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.exists_lifted_group_action chainClosure_reachable Z.model Z.gen).choose
  hActDim := (Z.rep.exists_lifted_group_action chainClosure_reachable Z.model Z.gen).choose_spec.1
  act_filtration_step g x a h := (Z.rep.exists_lifted_group_action chainClosure_reachable Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.chain_of_normal
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.scale_eq_smul chainClosure_reachable Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift := Z.dist_lift
  power := Z.power2

end Full2

end AuxiliaryTheory
