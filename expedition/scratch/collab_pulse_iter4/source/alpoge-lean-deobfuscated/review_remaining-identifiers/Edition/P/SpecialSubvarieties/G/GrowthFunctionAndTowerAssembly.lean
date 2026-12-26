/- Reading edition
Transfers explicit tower growth bounds into optimal subvariety growth statements and
packages many component statements into a bundled distance bound structure for each
sufficiently large index.
-/

import P.SpecialSubvarieties.T.TowerGrowthFromAnalyticInputs
import P.MixedShimura.I.InductiveStepAssemblies
import P.MixedShimura.F.FiniteThetaChartCoversAndMainImplications
import P.MixedShimura.A.AssembledInputPackages
import P.MixedShimura.S.SpecialLocusAndLocalCaseData

set_option autoImplicit false

noncomputable section
namespace ZilberPink3.G
open Siegel2 Siegel2.N GrowthBounds GrowthBounds.G

theorem optimal_growth_of_tower {g M b : ℕ} (h : logT 2 g M) (hRelation3 : GrowthBounds.Good g M b) : MixedShimura2.Good g M (1 / reduce2 g) (admissibleFamilies g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := eight_mul_le_E_one (logT.hundred_le_lam g) hg
  have hFirstBound := (periodRatioHeight_bounds (D := reduce2 g) ((logT.hundred_le_lam g).E 1) (le_E_of_le 1 hg) (by omega)).1
  rw [E_comp] at hFirstBound
  exact ⟨hRelation3.grading_rep, ⟨one_div_pos.2 (Nat.cast_pos.2 (siegelConstant_pos g)), fun τ hτ => (hRelation3.red.1 τ hτ).imp fun γ h => hRelation3.red.2.1 _ h⟩,
    hRelation3.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), Constants3.theta_norm_bounds_of_thresholds (siegelConstant_pos g) (hFirstBound.trans h.le) le_rfl⟩, hRelation3.is_galois_of_algebraic_alg_closed⟩

theorem growthFunctionExists_of_tower (h : TowerGrowthStatement) {k : ℕ} (hk : 5 ≤ k) : MixedShimura2.growthFunctionExists k := fun g M l =>
  ⟨_, _, optimal_growth_of_tower (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem special_lw_of_tower (h : TowerGrowthStatement) (hq : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover T) {g M : ℕ} (l : logT 6 g M)
    (lc : MixedShimura2.Special2.LieSizeBound (g + g) M) : MixedShimura2.Special2.Lw g M := by
  have k : ∀ G, logT 5 G M → ∃ c 𝒯, MixedShimura2.Good G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ uniformHeightOrSubspace.IsCharacteristicCover U := fun G l =>
    ⟨_, _, optimal_growth_of_tower (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.approximable_level_step_sub_inv]

structure DistanceBounds (k : ℕ) : Prop where
  good : MixedShimura2.growthFunctionExists k
  hKappaInput : MixedShimura2.datumExists k
  alg : MixedShimura2.dimensionFormula k
  pair : MixedShimura2.pairRelationEquations k
  as : MixedShimura2.transcendenceLowerBound k
  hInput30 : MixedShimura2.subvarietyMonodromy k
  jump2 : MixedShimura2.curveLiftCriterion k
  aevalTower_aeval_scaled : MixedShimura2.liftInvariance k
  hSpecialParam : MixedShimura2.nonconstantCurveLift k
  hSpecialInput : MixedShimura2.Special2.torsionProductRelations k

theorem normalized_model_identities (h : TowerGrowthStatement) (c : AnalyticUniformization.Core) (m : AnalyticUniformization.ImportedModel) (G : MixedShimura2.GeometricAndArithmeticHypotheses) (l : MixedShimura2.auxiliaryForms) (k : MixedShimura2.Inputs2) (b : MixedShimura2.factorization3) {n : ℕ}
    (hn : 5 ≤ n) : DistanceBounds (n + 1) :=
  have go := growthFunctionExists_of_tower h (hn.trans n.le_succ)
  have al := MixedShimura2.C.dimension_formula_of_inputs G l b.hB1 go b.hMLeB2 b.reductionBound b.hThetaSum b.hBoundInput4 b.hDepth8 b.hBoundInput3
  have fa := MixedShimura2.AnalyticUniformization.lower_bound_and_monodromy MixedShimura2.AnalyticUniformization.jetIndex_package (MixedShimura2.AnalyticUniformization.ext_of_inputs c m G l k b) go
  have ju := MixedShimura2.curve_lift_criterion_of_inputs G l k b (MixedShimura2.AnalyticUniformization.analytic_inputs c m G l k b).1 go al fa.1
  have aevalTower_aeval_scaled := MixedShimura2.lift_invariance_of_inputs G l b go al
  ⟨go, MixedShimura2.C.level_statement_of_inputs G l b.hB1 go b.hMLeB2 b.hDepth8, al, MixedShimura2.C.successor_statement_of_inputs G l b.hB1 (growthFunctionExists_of_tower h hn) b.hMLeB2 b.hThetaSum b.hDepth8, fa.1, fa.2,
    ju, aevalTower_aeval_scaled, MixedShimura2.combined_of_lift_inputs G l b go ju aevalTower_aeval_scaled, MixedShimura2.Special2.K.weight_compatible_statement_holds _⟩

end ZilberPink3.G
