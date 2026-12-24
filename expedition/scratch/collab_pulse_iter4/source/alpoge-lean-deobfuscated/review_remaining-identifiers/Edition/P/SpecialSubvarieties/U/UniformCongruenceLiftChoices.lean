/- Reading edition
Defines uniform liftability of congruence-level intertwiners with bounded level and
combines this with height, wiring and lattice inputs to bound an iterated growth function.
-/

import P.SpecialSubvarieties.L.LevelSubgroupsAndProductOrbitSeparation
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.E.ExplicitBoundAssembly
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.choices
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree
open Matrix PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.ProjectiveVarieties2
open Siegel2 (SubFamily CongruentMod NonzeroScalarProportional intToRat diagonal_equalizer_stable)
open MixedShimura2 (co degree_closure_realization FixesLowVectors)
open GrowthBounds (E le_E_one_of_Le le_E)
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound hxPolar)
open PureShimuraBounds2.B (IsEquivariantLift SiegelReductionBound IsBoundedApproximation)

def uniformCongruenceLiftBound : Prop := PureShimuraBounds2.B.forAllGenerators fun D g _ c R => SiegelReductionBound g R → ∀ τ, PureShimuraBounds2.B.HasCompatibleGaloisLift c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : Siegel2.SubFamily g,
  CongruentMod (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = Siegel2.act2 δ.1 (τ x) → ∃ γ ∈ D.level2 M, IsEquivariantLift τ γ δ
theorem mono {F G : ℕ → ℕ} (h : ThetaSubgroupExists F) (l : ∀ R, F R ≤ G R) : ThetaSubgroupExists G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem choice_bound_of_congruence_lift (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (shiftedVertexProduct : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility) (hRelation3 : ZilberPink3.UniformThetaBoundsAndRelations) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (convex_on : PureShimuraBounds2.B.ApproximableFamilyFromKillingTrace) (defectIdeal : PureShimuraBounds2.B.LatticeIndexBound)
    (mul : PureShimuraBounds2.B.GradingLevelBounds) (sp : uniformCongruenceLiftBound) {F : ℕ → ℕ} (hAck : MonotoneWithAckermannLowerBound F) (gp : CompatibleLevelSubgroup F) : ThetaSubgroupExists (hxPolar F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hFormulaSetEq cs hIgnoreExtra q0 hBoundedPreds hDistLe ⟨M0, _⟩ coordWeight
  have sd := hFormulaSetEq.2.2.1.1
  have b : GrowthBounds.ScaleAtLeast65536 R := sd.1
  have b' : GrowthBounds.ScaleAtLeast65536 (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => iterate_mono_count hAck (Nat.zero_le k) R
  have hFLarge : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have hLPos : 0 < L := hL ▸ Nat.factorial_pos _
  have hgZero2 : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → ZilberPink3.ThetaBoundsAndRelations G M (E 95 M) := fun G l M o d => hRelation3 G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((GrowthBounds.E_mono 6 (le_E_one_of_Le b (.add (.of_le2 l (.add (.pairSub (le_of_add_le_left hFormulaSetEq.2.1)) (.pairSub cs.1))) .discriminant_estimates_le_bound))).trans
      ((GrowthBounds.E_comp 6 1 R).trans_le (iterate_bound_step (m := 0) hAck b le_rfl)))) d⟩
  have hRSuccLe : R + 1 ≤ L := (lt_growth_self hAck R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := hRSuccLe.trans (le_E _ _)
  have r2 : E 95 L ≤ F^[3] R := iterate_bound_step hAck (b.trans (le_of_lt hRSuccLe)) ((hL ▸ le_E_one_of_Le hFLarge (.factorial3 (.pairSub le_rfl))).trans (iterate_bound_step (m := 1) hAck hFLarge le_rfl))
  have n1 : IsBoundedApproximation B.D (E 95 L) := PureShimuraBounds2.B.IsBoundedApproximation.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, EntrywiseAnalyticAt.P.base_point_mem_domain, fun i => by
      obtain ⟨P, p1, p2, hPCond, hPAux⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (algebraic_height_properties R _ ⟨P, p1, p2, hPCond, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ hPAux).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := PureShimuraBounds2.B.hermitianHeight_mono cs (le_of_lt r1)
  have hGoodL := hgZero2 g' (Nat.le_add_left _ _) L hLPos dvd_rfl
  have hLarge : ∀ R', E 95 L ≤ R' → SiegelReductionBound g' R' := fun R' l => ⟨_, hGoodL.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast hGoodL.pure.1.1.red.2.2.trans l, hGoodL.good.red.2⟩
  obtain ⟨auxData, hLeBound, hSpec⟩ := convex_on B.D g' m c _ n1 c1 q τ q0 hDistLe hIgnoreExtra
  obtain ⟨N, hNPos, hNLe, sp⟩ := sp B.D g' m c _ n1 c1 (hLarge _ le_rfl) τ hIgnoreExtra
  have hBMono := b.mono (i0 4 R)
  replace coordWeight : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial hNPos (hNLe.trans (iterate_bound_step hAck n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((le_E_one_of_Le hBMono (.add (.pairSub le_rfl)
      (.pairSub (iterate_mono_count hAck (m := 1) (by norm_num) R)))).trans ((iterate_bound_step hAck hBMono le_rfl).trans (iterate_mono_count hAck (by norm_num) R)))))).trans coordWeight
  have hLDvdM : L ∣ M := dvd_of_mul_left_dvd coordWeight
  have hThreeDvdL : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) hFLarge)
  have G' := (hgZero2 g' (Nat.le_add_left _ _) M M0 hLDvdM).good
  have m0 := a.b.hMLeB2 g r L _ _ (hgZero2 g (Nat.le_add_right _ _) L hLPos dvd_rfl).good
  have m1 := a.b.hMLeB2 g r M _ _ (hgZero2 g (Nat.le_add_right _ _) M M0 hLDvdM).good
  have fx : ∀ v : Vec2 B.D.n ℝ, W.realSquareMatrix 1 *ᵥ v = v := fun v => by rw [show W.realSquareMatrix 1 = 1 from PureShimura2.L.realMatrix_one, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (IntGL B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ diagonal_equalizer_stable g' M, IsEquivariantLift τ γ δ :=
    ⟨(SubdataAndModularForms.R.pairConsistencyIndicator hSpec 1 ⊓ (diagonal_equalizer_stable g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ diagonal_equalizer_stable g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = Siegel2.act2 δ.1 (τ x) → ∃ γ ∈ B.D.level2 L, IsEquivariantLift τ γ δ :=
    fun δ d x hx x' hx' e => by
      have coordWeight : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (coordWeight.mul_left 2)
      obtain k | k := G'.base.hLiftCongr δ d
      · exact sp L hLPos hThreeDvdL δ (fun i j => coordWeight.trans (k i j)) x hx x' hx' e
      have hTopEq := fun x hx => Siegel4.Top.action_neg Siegel2.gram_bounds δ (hIgnoreExtra x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L hLPos hThreeDvdL ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => coordWeight.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (hTopEq x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (hTopEq x hx)⟩
  have hIterMono : F^[4] R ≤ F^[4] (R + M) := hAck.mono.iterate 4 (Nat.le_add_right _ _)
  have hIterBound := (r2.trans (iterate_mono_count hAck (n := 4) (by norm_num) R)).trans hIterMono
  have hMainBound := defectIdeal B.D g' _ τ auxData q (2 * M ^ 2) _ Λ (n1.mono hIterBound) hSpec (hLarge _ hIterBound) (c1.1.trans hIterBound) ((hLeBound.trans (iterate_bound_step hAck n1.1 r2)).trans hIterMono)
    (hBoundedPreds.trans ((le_of_lt r1).trans hIterBound)) (by positivity) ((le_E_one_of_Le b' (.mul .discriminant_estimates_le_bound (.pow (.pairSub (Nat.le_add_left _ _)) .discriminant_estimates_le_bound))).trans
      (iterate_bound_step hAck b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => SubdataAndModularForms.R.isAut_unipotent_real k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.grading_rep).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R hFormulaSetEq L hLPos hL.dvd
  obtain ⟨Γ₁, g2, hGamma⟩ := gp n D μ₀ h₀ g r B 𝔲 e R hFormulaSetEq M M0 (hL.dvd.trans hLDvdM)
  obtain ⟨hLvSpec, T, t1, t2⟩ := stepIndex e a x.lv m1 g2 hGamma hMainBound
  have hBMonoFive := b'.mono (i0 5 _)
  refine ⟨ControlAssignment e M Λ, ⟨⟨hLvSpec, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨hLvSpec, T, (t1.trans (le_E_one_of_Le hBMonoFive (.mul (.pairSub (iterate_mono_count hAck (m := 1) (by norm_num) _)) (.pairSub (iterate_bound_step hAck (n1.1.mono hIterBound) le_rfl))))).trans
      ((iterate_bound_step hAck hBMonoFive le_rfl).trans (iterate_mono_count hAck (n := 99) (by norm_num) _)), t2⟩,
    product_construction e a hIgnoreExtra pt (a.b.hMLeB2 _ _ M _ _ (hgZero2 _ le_rfl M M0 hLDvdM).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      cast_rational_matrix_eq_int_cast (R := ℂ) γ ▸ (k.sigma_equivariant a ((m1.mem β).1 s).1 (hMainBound.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, xSnd⟩, -⟩ := sigma_coordinates e h
  obtain ⟨⟨yFst, y2⟩, -⟩ := sigma_coordinates e h'
  refine (orthogonal_co_product a m1 G'.grading_rep x1 yFst (hIgnoreExtra _ xSnd).1.1 (hIgnoreExtra _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ yFst p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (hIgnoreExtra _ xSnd).1.1 _ (hIgnoreExtra _ y2).1.1 p'
    obtain ⟨δ, d3, hDelta⟩ := sp δ' d1 _ xSnd _ y2 d2
    have hSigmaEq : (e.σ μ').2 = act2 δ (e.σ μ).2 := HermitianTransfer.B.affine_representation_injective c ((hIgnoreExtra _ y2).2.symm.trans ((congrArg _ (d2.trans (hDelta.2 _ xSnd).symm)).trans
      (hIgnoreExtra _ ((SubdataAndModularForms.R.isAut_unipotent_real hDelta.1).2.le ⟨_, xSnd, rfl⟩)).2))
    have s0 := level_subgroup_le_of_dvd shiftedVertexProduct M0 hLDvdM s
    obtain ⟨γ, o, k⟩ := equiv_iff_exists_integral_action.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w hSigmaEq⟩)
    obtain ⟨β', s', δ₁, hDeltaOne, R'⟩ := g1.2.1 γ o
    have hMemProp : ∀ {β}, β ∈ degree_closure_realization g r L → FixesLowVectors β := fun h => ((m0.mem _).1 h).1
    obtain ⟨hLvFst, hLvSnd⟩ := ((x.lv _ L).1 _).1 hDeltaOne
    have v := (IsTranslationBound.sigma_equivariant a (hMemProp s') hLvFst (γ := castMap2 γ) R' h).2
    rw [cast_rational_matrix_eq_int_cast, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := eq_one_of_fixes_point a (hMemProp mm) (leading_block_congruent_one_mod_four e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) hFLarge)) mm) x1 (by
      rw [(coeff_monomial_sum_of_not_mem a).action_mul_apply3 (hMemProp s') (hMemProp (inv_mem s0)) x1, show Siegel2.act2 β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (coeff_monomial_sum_of_not_mem a).action_mul_apply3 (hMemProp s0) (hMemProp (inv_mem s0)) x1, inv_mul_cancel, MixedShimura2.arithmeticAction_one_apply])
    have e2 := scaleFactor5.ChartAssembly.linear_combination_not_torsion x.c2 (mul_mem (inv_mem hDelta.1) (((x.lv _ 3).1 _).2 ⟨hLvFst, fun i j =>
      (Int.natCast_dvd_natCast.2 hThreeDvdL).trans (hLvSnd i j)⟩)) xSnd (by
        rw [act2, show Matrix.map _ _ = _ from cast_integral_matrix_mul _ _, ← mulVec_mulVec,
          show PureShimura2.L.hgZero2 ℝ δ₁ *ᵥ _ = PureShimura2.L.hgZero2 ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans hSigmaEq, mulVec_mulVec, (cast_integral_matrix_inv_products δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, hDelta⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.sigma_equivariant a ((m1.mem β).1 s).1 (hMainBound.1 δ d) h).2
    rw [cast_rational_matrix_eq_int_cast, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ xSnd ▸ ((a.G.f.hSecondAux2 g' M _ G'.grading_rep).1 δ').1 d1 _ (hIgnoreExtra _ xSnd).1.1⟩
end ShimuraComponentBounds.choices
