/- Reading edition
Combines torsion-level, height-comparison and valuation estimates to prove that either a
bounded Lie subalgebra exists or the log-sum over special primes is at most H/P + P^c,
with explicit exponents.
-/

import P.AdditionalResults.P.PolynomialGrowthPredicate
import P.Siegel.E.ExplicitBoundVersionsOfModelHypotheses
import P.Siegel.P.PrimeAvoidanceAndDiscriminantBounds
import P.Siegel.M.ModelSpecializationTransferStatements
import P.Siegel.P.PrimeHeightBoundStatements
import P.Siegel.S.SiegelCoverEffectiveOrbitStatement
import P.Siegel.V.ValuationTransferForGeneratedField
import P.Siegel.E.ExplicitCostBoundsArithmetic
import P.Siegel.J.JacobianTransferValuationLemmas
import P.Siegel.V.ValuationHeightAlternativeLemmas
import P.Siegel.G.GaloisMovedCoordinateTrichotomy
import P.Siegel.R.RootsOfUnityAndHeightAbsorption
set_option autoImplicit false
noncomputable section
attribute [local irreducible] GrowthBounds.E
section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
set_option maxHeartbeats 800000 in
theorem main_proof2 : EffectiveDomainAndChartBounds → DiagonalRestrictionPointExists → LiftedSourceBounds → BoundedGeneratorsOfTorsionField → HomogeneousHeightComparison → BoundedProjectorRealization → EmbeddingValuationEquidistribution → AlgebraicFunctionHasExpOrder → GenericPointWithCuspValuation → BoundedDegreeAlgebraicRelations → AuxiliaryVanishing → ModularDerivationStatement → TaggedLimitProperty → QuotientDensityBound → UnionDensityBound →
    BoundedThetaActionMatrices → CoordinateDenominatorBound → LocalStructure3 → AnalyticUniformization.hLambdaBounds → AnalyticUniformization.ActionCocycleIdentities → AnalyticUniformization.recursive_bound_spec → BoundedPointsAndRepresentations := by
  intro exists_remaining_witness hPeriodChart hSourceThree hHeightBound16 hHeightComparison hProjectorRealization existsBinaryField existsSmallSol existsUnitLift hConstStep hHeightAux hBetaInput hOptimalInput hApproxOf hLogLe hOneLeAPow hAuxInput hOptimalBound hJ2 hLeAux hBase g M m n lv R₀ hR hHeightAlt hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, hPeriodChart⟩ := hPeriodChart g M m n lv R₀ hR hHeightAlt hm₀ hn₀
  obtain ⟨c2, b₂, hSourceThree⟩ := hSourceThree g M m n lv R₀ hR hHeightAlt hm₀ hn₀
  obtain ⟨finiteness_branch_of_auxiliary_results, b₃, exists_remaining_witness⟩ := exists_remaining_witness g c2 (Fin n) _ (hR.E 5) (GrowthBounds.le_E_of_le 5 hHeightAlt.1.le_bound) b₂ (GrowthBounds.le_E_of_le 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [GrowthBounds.E_comp] at b₃
  obtain ⟨_, hHeightBound16⟩ := hHeightBound16 g M m n lv.1 M0
  obtain ⟨_, hConstStep⟩ := hConstStep g M m n lv
  refine ⟨(c1 + 1) * finiteness_branch_of_auxiliary_results + 1 + (c1 + 1) + M + finiteness_branch_of_auxiliary_results, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 17) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 17) b₃)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 17 hHeightAlt.1.le.1)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 17) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD hDataZ hUniform12 hEvalAux hN
  have hTwoLeX2 := hD.two
  have hPowMono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨chartData, 𝒮, Γ, ρ, hC, s, hs, s1, s2, mulVec_eq_zero_of_det_ne_zero, hPowBound36⟩ := hPeriodChart L I c₀ t τ τ' S X Z T ξ ev N hD ((hPowMono (by omega)).trans hDataZ)
  replace hC := hC.mono (hPowMono (Nat.le_add_right c1 1))
  have hXLePow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, remaining_condition, R, hP, hG⟩ := exists_remaining_witness (Fin m) (X ^ (c1 + 1) : ℕ) (shiftedRenamedPoly chartData) 𝒮 Γ ρ (by exact_mod_cast hTwoLeX2.trans hXLePow)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) chartData, by simp [shiftedRenamedPoly]⟩ hC.cast_val_of_dvd hC.hs hC.conn hC.matrixBlock hC.four hC.bound7
    (hSourceThree L I c₀ S X Z T ξ ev N _ chartData 𝒮 Γ ρ hD.mod hTwoLeX2 hXLePow hC)
  have hL := hOptimalInput g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ chartData 𝒮 Γ ρ r y k β remaining_condition R hD hC hP
  have hκ : ∀ i, ∃ κ : SubFamily g, (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 32 κ.1 1 ∧
      ∃ b, thetaConstantAtLevel M (sym b) c₀ ≠ 0 ∧ HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧
        HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => mem_closure_of_nat_mul_mem hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_finSuccEquiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, FrobeniusProjectiveFiltration.val_mul52 ev (hXiMem _) (FrobeniusProjectiveFiltration.aeval_mem _ hXiMem Q), hD.mod.ev_eq_matrix_expression, e, zero_mul]
    exact (hC.cast_val_of_dvd.mem s hs).1 (by simp [complexify2, shiftedRenamedPoly, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq_matrix_expression, e, FrobeniusProjectiveFiltration.val_zero2])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) hXLePow)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (blockComponent3 false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ hUniform12) hEvalAux hN' with hFirstCase3 | ⟨levelPowerOperator, hLevelPow, hLevelSpec, hl⟩
  · left
    rw [s2'] at hFirstCase3
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hFirstCase3
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨chartData, levelPowerOperator, hC.nd, hC.deg.trans (hPowMono (by omega)), hLevelPow, (exp_bound_to_pow_two hTwoLeX2 hLevelSpec).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp hLBound14 hlPrime => ?_⟩
  have hMLtL : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (hPowMono (by omega))) hlPrime
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) →
      IsSpanQuotient K finiteness_branch_of_auxiliary_results fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨ten_pow_eight_le_T, c₁⟩ | t
    · obtain ⟨adjointPairs, hkAddTwo, b, -, hLower⟩ := hκ i h rfl
      refine (hl l lp hLBound14 i).1 ⟨b, hLower⟩ (fun e => S0 ?_) v'
      have hFalseMem : blockComponent3 false s.2.1 ∈ AnalyticUniformization.heightSubmodule g := (hC.periodPoints2 s hs).1.1
      have e2 : τ' = act2 (κ i).1 τ := by
        rw [← mulVec_eq_zero_of_det_ne_zero, ← s2', symTrueBlock, e]
        exact ((hLeAux g _).2 _ ((hJ2 g).2.2.2 _ _ hFalseMem).1).2.1
      obtain ⟨-, _, hk⟩ := hOneLeAPow g M lv c₀ (κ i) adjointPairs fun a b => dvd_trans (by norm_num) (hkAddTwo a b)
      rw [← hD.mod.ev_eq_matrix_expression, hD.ty.2.2.2.1, FrobeniusProjectiveFiltration.val_sub19 ev (hXiMem _) (hXiMem _), hD.mod.ev_eq_matrix_expression, hD.mod.ev_eq_matrix_expression,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp hLBound14 i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, approxTranslates, forAllBounded, hO, hUSpec⟩ := existsUnitLift n r y hP.pos hP.ind
  have uH := hUSpec.1
  obtain ⟨q₀, hq₀⟩ := hBase _ _ _ _ 𝒮 Γ hC.cast_val_of_dvd hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, hGSpec, hφ, hσ⟩ := hHeightComparison g M m n lv L I c₀ T ξ _ chartData 𝒮 Γ ρ l hb hXiMem hC lo _ hq₀ approxTranslates
  obtain ⟨altEval, e1, -⟩ := hφ s hs
  have eT : (fun j => val altEval (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_finSuccEquiv_apply (fun j => val altEval (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_finSuccEquiv_apply])
  haveI := (hConstStep L I c₀ S X Z T ξ ev N l G hD.mod hTwoLeX2 lp.pos ok).1
  have hUMem : ∀ a, G.U a ∈ integralClosureSubring T ∧ G.U' a ∈ integralClosureSubring T := fun a => by
    have := (hHeightBound16 L I c₀ S X Z T ξ ev N l G hD.mod hTwoLeX2 lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_closure_of_nat_mul_mem p0 (by push_cast; exact this.1), mem_closure_of_nat_mul_mem p0 (by push_cast; exact this.2)⟩
  have valuation_condition_algebraic_iff : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) (forAllBounded.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => upperRay r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => upperRay r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun hGSpec.1 (finSuccEquiv n i)
        rw [reindex_finSuccEquiv_apply] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(hAuxInput g M L ℂ G.j forAllBounded l v v 0 (intPolyEval T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (upperRay r y u₀, actFiber γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.cast_val_of_dvd.exists_stabilize_of_monotone _ γ.2 _ ((hP.monoElt i).2 u₀ uH)
  choose σ σa hComp13 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), actFiber (x * a).1 (β i u₀) = actFiber x.1 (actFiber a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.monoElt i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), upper_companion (G.K T ξ) (σ i a) = upper_companion (G.K T ξ) (σ i' b) →
      upper_companion (G.K T ξ) (σ i (x * a)) = upper_companion (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)] at e ⊢
    have pa := (hC.periodPoints2 _ (mem i a)).1
    have pb := (hC.periodPoints2 _ (mem i' b)).1
    simp only [change_support_weight_bound, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.stab x _ (mem i a)).1, (hC.stab x _ (mem i a)).2, (hC.stab x _ (mem i' b)).1,
      (hC.stab x _ (mem i' b)).2]
    exact ⟨e.1, translate_mem_special_of_mem hOneLeAPow lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      translate_mem_special_of_mem hOneLeAPow lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, hHBound⟩ := exists_normal_finiteIndex_congruence ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have hSigmaInv : ∀ i (a : Γ), ∀ h ∈ H, upper_companion (G.K T ξ) (σ i (h * a)) = upper_companion (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)]
    have pa := (hC.periodPoints2 _ (mem i a)).1
    simp only [change_support_weight_bound, Prod.mk.injEq]
    rw [mul, (hC.stab h _ (mem i a)).1, (hC.stab h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := hOneLeAPow g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := hOneLeAPow g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (hHBound h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (hHBound h hh _)⟩
  obtain ⟨I₀, hI⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
    ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion _ σ
  have hI' : (⋃ i, Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := hProjectorRealization g M m n lv L I c₀ T ξ _ chartData 𝒮 Γ ρ l G hb hXiMem hUMem hC lp.pos ok hφ s' h1
      obtain rfl : upperRay r y u₀ = w := hGSpec.1.trans (by simpa only [FrobeniusProjectiveFiltration.alg_equiv_fixes_var] using up.1.symm)
      obtain ⟨β', b1, rfl⟩ := hP.existsUnique_lift2 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1
      exact ⟨i, ⟨γ, hγ⟩, (upper_companion_eq_iff G T ξ (hComp13 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨hIBasis, hIdealBound⟩ := existsBinaryField n L T hb (G.K T ξ) _ I₀ valuation_condition_algebraic_iff hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (hComp13 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hValLt : ∀ i, forAllBounded.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s := fun i h => by
    have hBetaApplied := (hBetaInput g M m n lv L I c₀ T ξ _ chartData 𝒮 Γ ρ r y (β i) hb hXiMem hC (hP.monoElt i)).1 I.z
    obtain ⟨s, -, h2⟩ := existsSmallSol _ r y _ hBetaApplied ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hUSpec.2.2 _ _ _ _ (constant_one_admissible r y).1 hBetaApplied (constant_one_admissible r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have hBranch := fun i (γ : Γ) v' (h : forAllBounded.valuation ((β i u₀).2 I.z) < 1) =>
    hOptimalBound g M m n lv L I c₀ t X T ξ _ chartData 𝒮 Γ ρ r y (β i) (remaining_condition i) l (R i) γ (κ i) u₀ forAllBounded v v' hb hXiMem hD.ty x0 hC (hP.monoElt i)
      hUSpec (z0 i) lp hMLtL (hP.remaining_condition i).1 (hP.remaining_condition i).2.2 (hP.wittVariables i false).1 (hP.wittVariables i false).2 (hκ i (hValLt i h))
  refine ⟨G, altEval, forAllBounded.comap G.j, { hD with mod := { hD.mod with
      ev_eq_matrix_expression := fun i => by rw [← e1.2.1 i, hPowBound36]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← mulVec_eq_zero_of_det_ne_zero]; exact e1.2.2,
    hHeightAux g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ chartData 𝒮 Γ ρ l G hD hC lp lo ok, valuation_condition_algebraic_iff, fun sIdx s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hIBasis (upper_companion _ s')
    have e : Place2 G T ξ (forAllBounded.comap G.j) (upper_companion _ s') = Place2 G T ξ (forAllBounded.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := transfer_iff G T ξ hAuxInput I (forAllBounded.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_transfer_iff G T ξ hAuxInput I forAllBounded (hComp13 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((hBranch i γ v (b.1.1 (a.1.2 h))).1 sIdx))
  · obtain ⟨B, hB⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
      (Place2 G T ξ (forAllBounded.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        SubmoduleModel l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (Place2 G T ξ (forAllBounded.comap G.j) ι) t
    have sat : IsSaturated2 (forAllBounded.comap G.j) B := fun ι h ι' h2 => by
      have e : Place2 G T ξ (forAllBounded.comap G.j) ι = Place2 G T ξ (forAllBounded.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := hLogLe _ k K finiteness_branch_of_auxiliary_results (fun i => Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := hIdealBound B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : finiteness_branch_of_auxiliary_results ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (baseKernel T) (G.K T ξ) := by rw [f]; ring
          _ ≤ finiteness_branch_of_auxiliary_results * I₀.card * Module.finrank (baseKernel T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : forAllBounded.valuation ((β i u₀).2 I.z) < 1
        · exact hApproxOf Γ _ (fun γ => upper_companion (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K finiteness_branch_of_auxiliary_results H (eqv i i) (hSigmaInv i) (fun a ha => (hBranch i a v' h).2
            ((comap_transfer_iff G T ξ hAuxInput I forAllBounded (hComp13 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (hValLt i h))
        · have : ((B : Set _) ∩ Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_transfer_iff G T ξ hAuxInput I forAllBounded (hComp13 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := transfer_iff G T ξ hAuxInput I (forAllBounded.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
set_option maxHeartbeats 1600000 in
theorem explicit_cost_le_pow_of_bounded_params (n c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hNLeR3 : n ≤ R₀) (hC2Le7 : c2 ≤ R₀) (hBranchLe : finiteness_branch_of_auxiliary_results ≤ R₀) (hSlotsLe : slotLabels ≤ R₀) (hThresholdLe : widthFactor ≤ R₀) (hPowerLowerLe : hPowerLower2 ≤ R₀) :
    ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ hFixQ n c2 X ^ hPowerLower2 → N ≤ (X + l) ^ slotLabels →
    fF2 n c2 widthFactor X l ((X + l) ^ finiteness_branch_of_auxiliary_results) N ≤ X ^ c := by
  have hR₁ : GrowthBounds.PolyBoundedBy _ (cubicFactor n) := ((GrowthBounds.PolyBoundedBy.const _).mul GrowthBounds.PolyBoundedBy.id2).mul GrowthBounds.PolyBoundedBy.id2
  have hK : GrowthBounds.PolyBoundedBy _ (degreeBound23 n c2) := ((GrowthBounds.PolyBoundedBy.const _).mul (hR₁.mul (((GrowthBounds.PolyBoundedBy.const (n + 4)).add
    (((GrowthBounds.PolyBoundedBy.id2.pow c2).add (GrowthBounds.PolyBoundedBy.const 1)).mul hR₁)).pow n))).add (GrowthBounds.PolyBoundedBy.const 1)
  have hY : GrowthBounds.PolyBoundedBy _ (hFixQ n c2) := (((GrowthBounds.PolyBoundedBy.id2.add hK).pow c2).add (GrowthBounds.PolyBoundedBy.id2.pow c2)).add GrowthBounds.PolyBoundedBy.id2
  have hl : GrowthBounds.PolyBoundedBy _ (fun X => hFixQ n c2 X ^ hPowerLower2) := hY.pow hPowerLower2
  have hW := (GrowthBounds.PolyBoundedBy.id2.add hl).pow finiteness_branch_of_auxiliary_results
  have hN := (GrowthBounds.PolyBoundedBy.id2.add hl).pow slotLabels
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (GrowthBounds.PolyBoundedBy.const 2)).pow widthFactor
  have hD := (GrowthBounds.PolyBoundedBy.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| (((hN.mul hD).add (hN.mul (hE.add (GrowthBounds.PolyBoundedBy.const 1)))).add
    (((GrowthBounds.PolyBoundedBy.id2.mul (hE.add (GrowthBounds.PolyBoundedBy.id2.mul hD))).add GrowthBounds.PolyBoundedBy.id2).add hl)).add (GrowthBounds.PolyBoundedBy.id2.pow c2)
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hNLeR3)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hC2Le7)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hBranchLe)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hSlotsLe)
    have hSumBound38 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hThresholdLe)
    have hDivLe8 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hPowerLowerLe)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible exact hSumBound38 _
      | with_reducible exact hDivLe8 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + hFixQ n c2 X ^ hPowerLower2) ^ slotLabels := h2.trans (by gcongr)
  have h4 : (X + l) ^ finiteness_branch_of_auxiliary_results ≤ (X + hFixQ n c2 X ^ hPowerLower2) ^ finiteness_branch_of_auxiliary_results := by gcongr
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at h4
  unfold fF2 evenLinearForm
  beta_reduce
  gcongr
theorem small_or_valuation_bound (hPrimary : FrobeniusProjectiveFiltration.ExplicitSmallValuationElement) (hST : FrobeniusProjectiveFiltration.vanishingCriterion) (hCanonical : BoundedPointsAndRepresentations) (hH : GeneralPositionBoundedGenerators) (hD : FiniteDegreeBound) (hLocalLog : RelationTransferToFunctionField) (hSubspace : valuationTransfer) (hDiscBounds : DiscreteValueAndLogHeightBounds)
    (hDistAux3 : PrimeSumHeightBound) (hP : ExistsSmallNondividingPrime) (g M m n : ℕ) (lv : logT g M) (R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hHeightAlt : GrowthBounds.HeightAlternativeHypotheses g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M) (τ τ' : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : TensorMatrix g ℤ)
    (v' : ℕ → TensorMatrix g ℤ) (𝒬 : Finset ℕ), GaussianFiltrationData I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → relMatrix l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O t) →
    Small2 τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, hCanonical⟩ := hCanonical g M m n lv R₀ hR hHeightAlt hm₀ hn₀
  obtain ⟨finiteness_branch_of_auxiliary_results, b₃, hH⟩ := hH g M m n lv.1 (pos_of_bound lv) R₀ hR hHeightAlt.1.le_bound hHeightAlt.1.le.1 hm₀ hn₀
  obtain ⟨slotLabels, b₄, hD⟩ := hD g M m n lv R₀ hR hHeightAlt hm₀ hn₀
  obtain ⟨widthFactor, hRBound, hPrimary⟩ := hPrimary n R₀ hR hn₀
  obtain ⟨hPowerLower2, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, hcLe, hc⟩ := explicit_cost_le_pow_of_bounded_params n c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 _ (hR.E 20) (GrowthBounds.le_E_of_le 20 hn₀) b₂ (GrowthBounds.up b₃) (GrowthBounds.up b₄) (GrowthBounds.up hRBound) (GrowthBounds.up b₆)
  rw [GrowthBounds.E_comp] at hcLe
  refine ⟨c, hcLe, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd hDataZ hz hUniform12 hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ hRBound b₆ hcLe
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (degreeBound23 n c2 X) hd (hXPowLe.trans hDataZ) hUniform12 hpr hN₀ with
    h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (small_mono27 h (by exact_mod_cast hXPowLe))
  right
  obtain ⟨l, lp, hThresholdLtL, hLUpperBound, hLBound14⟩ := hP (hFixQ n c2 X) levelPowerOperator (hTwoLeX2.trans (Nat.le_add_left _ _)) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hXLtL : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) hThresholdLtL
  obtain ⟨G, altEval, O, hd', ok, hto, sep, valuation_condition_algebraic_iff, hex, hB⟩ := hl l lp hLBound14
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hThresholdLtL)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ altEval N l G hd'.mod hTwoLeX2 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ altEval N l G hd'.mod hTwoLeX2 lp.pos ok
  have hF := hc X hTwoLeX2 l _ hLUpperBound hN
  have hFinrankPos : 0 < Module.finrank (baseKernel T) (G.K T ξ) := Module.finrank_pos
  have hPowNonneg16 : 0 < (X + l) ^ finiteness_branch_of_auxiliary_results := pow_pos (by omega) _
  have hXPowLeSumPow : X ^ finiteness_branch_of_auxiliary_results ≤ (X + l) ^ finiteness_branch_of_auxiliary_results := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, hPsiMem, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis κ x ((X + l) ^ finiteness_branch_of_auxiliary_results) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono hXPowLeSumPow (pow_le_pow_right₀ one_le_two hXPowLeSumPow)) hIndexJ hJBound12 sep valuation_condition_algebraic_iff sat
    (weighted_count_lt_power hFinrankPos hPowNonneg16 hBc)
  have hPsiDegreeLe : FrobeniusProjectiveFiltration.indexWeight T (ψ : L) ≤ Module.finrank (baseKernel T) (G.K T ξ) := filtrationScore_le_genericInner _ ψ
  generalize Module.finrank (baseKernel T) (G.K T ξ) = N₁ at hF hFinrankPos hψ hPsiBound hPsiDegreeLe
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at hF hPowNonneg16 hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n widthFactor X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold fF2 at hF
  have hDPos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound hDPos
  generalize evenLinearForm n widthFactor X W N₁ = E at hF hψ
  have x0 : val altEval (ψ : L) ≠ 0 := fun e => hPsiMem (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ altEval ψ D E N₁ Z hd'.mod.indep hψ hPsiDegreeLe (by omega) (by omega) e))
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hDiscBounds m _ L _ X Z T ξ altEval N ψ D _ hd'.mod hOneLeTwoPow hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := hDistAux3 k (Fin m) y (y I.z) (val altEval ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le hOneLeTwoPow (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, hPolyBounded2⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, hyMem11, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (valuation_comap_lt_one_iff _ O' _).1 wp
      have hPNotDvdN : ¬ p ∣ N := fun h => hPolyBounded2 (h.mul_right _)
      have hValuationN := valuation_natCast_eq_one6 O' vp pp hPNotDvdN
      have hValuationTwoN : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuation_natCast_eq_one6 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) hPNotDvdN
        simpa using this
      have hM' := hM O' rfl l lp hXLtL (by rintro rfl; exact hPolyBounded2 (Dvd.intro_left _ rfl))
      refine hSubspace m n L _ X Z T ξ altEval N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 valuation_condition_algebraic_iff hValuationN hyMem11 fun σ h1 h2 => ?_
      exact hPsiBound _ (hB σ h1 (hLocalLog g M m n lv L I c₀ t τ τ' _ X Z T ξ altEval N l G v (v' l) O' (bracket2 O σ) hd' lp odd ok hto
        hz' hValuationTwoN hyMem11 hM' (over_galois_translate valuation_condition_algebraic_iff σ) ((valuation_comap_lt_one_iff _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have hLogTwoLe11 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogPowProductLe : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLe11
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left hLogPowProductLe (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := le_div_add_of_mul_le (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) hDPos)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_primes_le_log2 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have mulVec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow2 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have hPowBound36 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem classification_of_local_bounds : FrobeniusProjectiveFiltration.ExplicitModelWithGenerator → FrobeniusProjectiveFiltration.ExplicitSmallValuationElement → FrobeniusProjectiveFiltration.vanishingCriterion → IndexRelationTransfer → BoundedPointsAndRepresentations → GeneralPositionBoundedGenerators → FiniteDegreeBound → RelationTransferToFunctionField → valuationTransfer → DiscreteValueAndLogHeightBounds → PrimeSumHeightBound → ExistsSmallNondividingPrime → BoundedTorsionLevels := by
  intro h2 hPrimary hST hBound hCanonical hH hD hLocalLog hSubspace hDiscBounds hDistAux3 hP g M m lv R₀ hR₀ hHeightAlt hm₀
  choose cn hNLeR3 hCoverResult using fun n => small_or_valuation_bound hPrimary hST hCanonical hH hD hLocalLog hSubspace hDiscBounds hDistAux3 hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (hHeightAlt.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := hBound g M m R₀ hR₀ hHeightAlt.1.le_bound hHeightAlt.1.le.2 hm₀
  obtain ⟨C, b₂, hC1Le, hC⟩ : ∃ C, C ≤ GrowthBounds.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, GrowthBounds.up b₁,
    fun n hn => by have := hNLeR3 n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (GrowthBounds.le_E_of_le 21 hm₀) b₂
  rw [GrowthBounds.E_comp] at b₃
  refine ⟨C' * (C + 1), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 29) b₂)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 29) b₃)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz hUniform12 hpr BinaryPolynomial2 hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ hNLeR3
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial2 with ⟨G, Q, hG7, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, pulledComponent, DomainOrbitGeometry, mod, hUnitCancel⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have hNatAbsGPos : 0 < G.natAbs := Int.natAbs_pos.2 hG7
    have s1 := sum_log_primes_le_log2 𝒬 hNatAbsGPos fun p hp => by
      obtain ⟨pp, -, w, wp, hyMem11, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_natCast_eq_one6 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.aeval_mem w hyMem11 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_le_two_pow2 (a := P ^ C') hNatAbsGPos (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mulVec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have hTwoLeX2 : 2 ≤ X := BinaryPolynomial2.trans pulledComponent
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left DomainOrbitGeometry _)
    exact_mod_cast this
  rcases hCoverResult n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨hTwoLeX2, mod, hUnitCancel, hat, hR _ L _ X _ T ξ ev N' I t mod hTwoLeX2 (up _ hC1Le) (isTagged_map_mono (algebraMap k ℂ) his pulledComponent)⟩
    (up _ (hC n nm)) hz hUniform12 hpr (hk.trans pulledComponent) (hN.trans (Nat.pow_le_pow_right two_pos pulledComponent)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, hyMem11, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, hyMem11, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt pulledComponent hl)⟩) with h | h
  · exact .inl (small_mono27 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 pulledComponent)) top))
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
end

section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex NumberField IsDedekindDomain
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem exists_index_layout_realizing_values (g M : ℕ) : ∃ (m : ℕ) (I : BoundedIndexData g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : LayeredIndex g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (LayeredIndex g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 hSix h7 hEight i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem small_lie_or_prime_sum_explicit (hC : BoundedTorsionLevels) (hH : boundedFieldExtensionStatement) (g M m : ℕ) (lv : logT g M) (R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀)
    (hHeightAlt : GrowthBounds.HeightAlternativeHypotheses g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 31 R₀ ∧ ∀ (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M)
    (τ τ' : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (v' : ℕ → TensorMatrix g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → FieldInequalityAt I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → relMatrix l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O t) →
    Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR hHeightAlt hm₀
  obtain ⟨c', e₁, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| ((((((GrowthBounds.PolyBoundedBy.const (m * (4 ^ g + 4))).mul ((GrowthBounds.PolyBoundedBy.id2.pow 2).mul GrowthBounds.PolyBoundedBy.id2)).add (GrowthBounds.PolyBoundedBy.id2.pow 2)).add GrowthBounds.PolyBoundedBy.id2).add
    (GrowthBounds.PolyBoundedBy.const (M + 2 * g))).pow c).add ((GrowthBounds.PolyBoundedBy.const (m * 2)).mul (GrowthBounds.PolyBoundedBy.id2.pow 2))
  refine ⟨c', (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 30) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 30 hm₀)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 30 hHeightAlt.1.le_bound)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 30 hHeightAlt.1.le.1)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz hUniform12 hpr BinaryPolynomial2 hk hN hy hQ => ?_⟩
  have hc := hc P BinaryPolynomial2
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (isTagged_map_mono (RingHom.id k) his PQ) hz hUniform12 hpr (BinaryPolynomial2.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, hyMem11, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, hyMem11, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (small_mono27 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have hOneLeQ10 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left hOneLeQ10 n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
end

section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex NumberField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
variable {g M : ℕ}
theorem prime_log_sum_bound (hC : BoundedTorsionLevels) (hH : boundedFieldExtensionStatement) (h1 : InertiaRelationAtAlgebraicPoint) (hIndexJ : CartanConjugacy) (hTenPowLe3 : ThetaGaloisTransportAndAlgebraicity) (lv : logT g M) (R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀)
    (hHeightAlt : GrowthBounds.HeightAlternativeHypotheses g M R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 32 R₀ ∧ ∀ (τ : CoordinateFamily g) (k : ComplexSubfield)
    [NumberField k] (c₀ : LayeredIndex g M) (u : LayeredIndex g M → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (T : Finset (LayeredIndex g M))
    (φ : k →+* ℂ) (c₁ : LayeredIndex g M) (𝒬 : Finset ℕ) (H : ℝ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = valueRatio M c₀ τ c) → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, hSizeBound8 k u T φ c₁ p) →
    Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := exists_index_layout_realizing_values g M
  obtain ⟨c, b₁, hw⟩ := small_lie_or_prime_sum_explicit hC hH g M m lv _ (hR.E 1) (hHeightAlt.mono (GrowthBounds.le_E 1 R₀)) (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hHeightAlt.1.le.2)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
  rw [GrowthBounds.E_comp] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H hBounds2 n0 hu hUniform12 hpr BinaryPolynomial2 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := pos_of_bound lv
  obtain ⟨hOneLeZ2, hM0Spec⟩ := root_of_unity_pow M0
  have hDenomNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, hNonzero, hTSpec, hNotDvd, O₁, σ₁, hSigmaSpec, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have hPrimeDvd := galois_fixes_unit_roots in₁ (valuation_natCast_eq_one6 O₁ hSigmaSpec hTSpec fun h => ((Nat.Prime.dvd_mul hTSpec).1 h).elim
    (fun h => hNotDvd (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => hNotDvd (hTSpec.dvd_of_dvd_pow h)) hOneLeZ2
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (hTenPowLe3 g M M0 lv.2.2.1).1 σ₁ (by rw [← hM0Spec, map_pow, hPrimeDvd]) τ hBounds2.1
  have hs' : ∀ c, thetaConstantAtLevel M τ' c = s * σ₁ (thetaConstantAtLevel M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = valueRatio M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, valueRatio, valueRatio, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_compositum_two_embeddings k φ
  obtain ⟨y, yz, hYSpec8, hYBound, hYSpec2, hYProp6, hYzEq, hyBound4, -, hYApprox⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, hBounds2.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => hNonzero (by rw [← hι, ← hι', e])
  have hat : FieldInequalityAt I c₀ τ τ' fun i => y i :=
    ⟨hBounds2.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [hYSpec8, hι],
      fun c => ⟨by simp only [hYProp6, hι, hu], by simp only [hYzEq, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [hYBound, hYProp6]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [hYSpec2, hYzEq]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, hYProp6, hYzEq]
    · rw [yz, hYProp6, hYzEq, hyBound4, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (isTagged_map_mono (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) hUniform12 hpr
  have hFinrankLePSq : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul hFinrankLePSq (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have hLogTwoLe11 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) hLogTwoLe11
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have cartanForm_map_one : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have complement_mul_add : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have theta_structure_properties : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hPowEqOne3 : ι ⟨_, hBounds2.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext hOneLeZ2
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) hUniform12 hpr BinaryPolynomial2
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (hYApprox (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [logHeight_root_of_unity_eq_zero hDenomNeZero hPowEqOne3]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, logHeight_div_le_add (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, uniform_period_consequence2, hφ, un, mem, hMax2⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact uniform_period_consequence2 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have hSubPhiMem : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have hValPhiEqOne : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have hyMem11 : ∀ i, (y i : ℂ) ∈ O := by
    refine hYApprox (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using hSubPhiMem c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (val_eval2_eq_zero O hDenomNeZero hOneLeZ2).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one hValPhiEqOne]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (hSubPhiMem c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (hMax2 c) zero_le
  refine ⟨pp, ne_two_of_not_dvd_level lv pM, O.comap (algebraMap k' ℂ), (valuation_comap_lt_one_iff _ O _).2 (by simpa using vp), hyMem11,
    (valuation_comap_lt_one_iff _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', hSigmaLift, hσ'⟩ := hIndexJ k' O O' σ e.symm uniform_period_consequence2
  have hValPLtOne : O'.valuation (p : ℂ) < 1 := by
    have := (valuation_comap_lt_one_iff (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, valuation_comap_lt_one_iff] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_level_mul_prime_eq_one pp lp pM hl hValPLtOne) (fun i => ?_) hSigmaLift fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := hyMem11 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [hYProp6, hYzEq, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem ramified_small_lie_or_prime_sum (hC : BoundedTorsionLevels) (hH : boundedFieldExtensionStatement) (h2 : RamifiedDigitRelation) (lv : logT g M) (R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀)
    (hHeightAlt : GrowthBounds.HeightAlternativeHypotheses g M R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 32 R₀ ∧ ∀ (τ : CoordinateFamily g) (k : ComplexSubfield)
    [NumberField k] (c₀ : LayeredIndex g M) (u : LayeredIndex g M → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (a : LayeredIndex g M → ℕ)
    (c₁ : LayeredIndex g M) (𝒬 : Finset ℕ) (H : ℝ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = valueRatio M c₀ τ c) → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, IsCharacteristicCover T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, hVolumeBound k u a c₁ p) → Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := exists_index_layout_realizing_values g M
  obtain ⟨c, b₁, hw⟩ := small_lie_or_prime_sum_explicit hC hH g M m lv _ (hR.E 1) (hHeightAlt.mono (GrowthBounds.le_E 1 R₀)) (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hHeightAlt.1.le.2)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
  rw [GrowthBounds.E_comp] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H hBounds2 n0 hu hUniform12 hpr BinaryPolynomial2 hk hN H0 hh ⟨T, hT, ten_pow_eight_le_T⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := pos_of_bound lv
  obtain ⟨hOneLeZ2, -⟩ := root_of_unity_pow M0
  have hDenomNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, hYSpec8, -, -, hYProp6, hYzEq, hyBound4, hYSpec, hYApprox⟩ := hI k (u c₁) ⟨_, hBounds2.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : FieldInequalityAt I c₀ τ τ fun i => y i :=
    ⟨hBounds2.1, hBounds2.1, n0, n0, by simp only [hYSpec8], fun c => ⟨by simp only [hYProp6, hu], by simp only [hYzEq, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, hYProp6], fun c => by rw [hYProp6, hYzEq], fun c hc => by simpa [hYProp6] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using ten_pow_eight_le_T c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [hYProp6, yz, hyBound4, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [hyBound4, hYSpec]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have hOneLeP : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have cartanForm_map_one : H ≤ P * H := le_mul_of_one_le_left H0 hOneLeP
  have complement_mul_add : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have theta_structure_properties : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hPowEqOne3 : (⟨_, hBounds2.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext hOneLeZ2
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) hUniform12 hpr BinaryPolynomial2
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (hYApprox (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [logHeight_root_of_unity_eq_zero hDenomNeZero hPowEqOne3]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, logHeight_div_le_add (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, logHeight_div_le_add (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, hValuationSpec, hValPiLtOne, hMax2, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' hValPiLtOne.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 hValuationSpec))
  refine ⟨pp, ne_two_of_not_dvd_level lv pM, w, vp, hYApprox (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (val_eval2_eq_zero w hDenomNeZero hPowEqOne3).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' hValPiLtOne a0.ne', fun O e l lp Pl hMLtL hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π hBounds2 n0 hUniform12 hpr lp hMLtL
    (valuation_level_mul_prime_eq_one pp lp pM hl (by simpa using (valuation_comap_lt_one_iff _ O _).1 vp)) π.2 (fun e => hValuationSpec (Subtype.ext e))
    ((valuation_comap_lt_one_iff _ O _).1 hValPiLtOne) (fun x hx h => (comap_valuation_le_iff14 _ O ⟨x, hx⟩ π).1 (hMax2 _ ((valuation_comap_lt_one_iff _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((comap_valuation_le_iff14 _ O _ _).1 e1.le) ((comap_valuation_le_iff14 _ O _ _).1 e1.ge)
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
end

section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex NumberField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
variable {g M : ℕ}
theorem combine_classification_and_both_cases : BoundedTorsionLevels → InertiaRelationAtAlgebraicPoint → RamifiedDigitRelation → CartanConjugacy → boundedCommonFieldExtension → boundedFieldExtensionStatement → ThetaGaloisTransportAndAlgebraicity → SpecialLieStructure → AdaptedProfileScheme → HeightGapAlternative := by
  intro hC h1 h2 hIndexJ hB hH hT h5 _ g M lv R₀ hR hHeightAlt
  classical
  obtain ⟨c1, b₁, hc1Spec⟩ := prime_log_sum_bound hC hH h1 hIndexJ hT lv R₀ hR hHeightAlt
  obtain ⟨c2, b₂, hc2Spec⟩ := ramified_small_lie_or_prime_sum hC hH h2 lv R₀ hR hHeightAlt
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (LayeredIndex g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using hHeightAlt.1.le.2
  have hBoundedA : GrowthBounds.PolyBoundedBy _ (hAInvariant q) := (((GrowthBounds.PolyBoundedBy.const 3).mul GrowthBounds.PolyBoundedBy.id2).mul (GrowthBounds.PolyBoundedBy.const _)).add (GrowthBounds.PolyBoundedBy.const 1)
  have hPolyBounded2 : GrowthBounds.PolyBoundedBy _ (primaryBound q) := ((GrowthBounds.PolyBoundedBy.const q).mul ((GrowthBounds.PolyBoundedBy.const _).mul (GrowthBounds.PolyBoundedBy.id2.mul (GrowthBounds.PolyBoundedBy.const q)))).add
    ((GrowthBounds.PolyBoundedBy.const q).mul ((hBoundedA.pow q).mul (GrowthBounds.PolyBoundedBy.const q)))
  have hBoundedB : GrowthBounds.PolyBoundedBy _ (totalBound3 q) := ((((GrowthBounds.PolyBoundedBy.const 3).mul GrowthBounds.PolyBoundedBy.id2).mul hPolyBounded2).add hBoundedA).add GrowthBounds.PolyBoundedBy.id2
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| (hPolyBounded2.add (GrowthBounds.PolyBoundedBy.const 1)).mul (hBoundedB.pow (c1 + c2))
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 32) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 32) b₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 32 b₃)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 hBounds2 n0 hy hUniform12 hden BinaryPolynomial2 hAPos6 AP hk hN hQ => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (compatible_of_admissible hUniform12.1)).2.2.2.1 N).1 hden
  have hc' : ((primaryBound q P : ℝ) + 1) * (totalBound3 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomial2
  have PQ : P ≤ totalBound3 q P := Nat.le_add_left _ _
  have integralClosureSubring : hAInvariant q P ≤ totalBound3 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hOneLeQ10 : (1 : ℝ) ≤ totalBound3 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < hAInvariant q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have hPowNonneg16 : (0 : ℝ) ≤ (totalBound3 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (totalBound3 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ primaryBound q P * (totalBound3 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (totalBound3 q P : ℝ) ^ c1 ≤ (totalBound3 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ hOneLeQ10 (Nat.le_add_right _ _)
  have t2 : (totalBound3 q P : ℝ) ^ c2 ≤ (totalBound3 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ hOneLeQ10 (Nat.le_add_left _ _)
  have hYNeIff : ∀ c, y c ≠ 0 ↔ thetaConstantAtLevel M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, valueRatio, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = valueRatio M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, valueRatio, valueRatio, valueRatio, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, ten_pow_eight_le_T⟩ : ∃ T₀, IsCharacteristicCover T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, hTProp⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.ratIndicator τ hBounds2.1
    exact ⟨T, (hTProp T).1 hT, fun c hc => (hYNeIff c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := log_sum_le_sum_bounds (ι := (LayeredIndex g M × Finset (LayeredIndex g M) × (k →+* ℂ) × LayeredIndex g M) ⊕
      (LayeredIndex g M × (LayeredIndex g M → Fin (hAInvariant q P)) × LayeredIndex g M) ⊕ LayeredIndex g M × LayeredIndex g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ hSizeBound8 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ hVolumeBound k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => IsDeepAtPrime k (y i.2 / y i.1) (hAInvariant q P) p))
    (Sum.elim (fun _ => Height.logHeight y / totalBound3 q P + (totalBound3 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / totalBound3 q P + (totalBound3 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / hAInvariant q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, uniform_period_consequence2, c₂, mv⟩ := hQ p hp
      obtain ⟨c', hyPos, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := moved_coordinate_valuation_trichotomy (pos_of_bound lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ ten_pow_eight_le_T _ p A1 pp pM O σ vp uniform_period_consequence2 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), hyPos, h⟩, ⟨.inr (.inl (c', a, c₁)), hyPos, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((hc1Spec τ k c' _ 𝔥 N (totalBound3 q P) v T φ c₁ s _ hBounds2 ((hYNeIff c').1 (hs p hp).1) (yr c') hUniform12 hpr (BinaryPolynomial2.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => hNotLeft (small_mono27 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((hc2Spec τ k c' _ 𝔥 N (totalBound3 q P) v (fun c => a c) c₁ s _ hBounds2 ((hYNeIff c').1 (hs p hp).1) (yr c') hUniform12 hpr
          (BinaryPolynomial2.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (ten_pow_eight_le_T c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans integralClosureSubring) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => hNotLeft (small_mono27 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (hAInvariant q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have b1 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (hAInvariant q P ^ q * q) : ℕ) : ℝ) ≤ primaryBound q P :=
    Nat.cast_le.2 (by unfold primaryBound; gcongr)
  have b2 := mul_le_mul_of_nonneg_right b1 (add_nonneg (div_nonneg h0 (zero_le_one.trans hOneLeQ10)) hPowNonneg16)
  have first_index_card_le_two_pow_T := mul_div_le2 (n := primaryBound q P) h0 P0 (zero_lt_one.trans_le hOneLeQ10)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hSumBound38 := mul_div_le2 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have hDivLe8 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 hAPos6) (Nat.cast_le.2 AP)
  have hDivNonneg := div_nonneg h0 P0.le
  linarith
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
end

section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
theorem explicit_tower_of_inputs : LogDiscriminantPrimeSumBound → EffectiveConductorInertiaBound → HeightGapAlternative → ThetaMatrixArithmetic.IntegralScalingHeightBound → MinimalLieDomainProperties → GrowthBounds.algebraicRelationHeightBound := by
  intro hD hDegreeHyp hExistsConst3 hF hL g M R₀ lv hHeightAlt
  have hR := hHeightAlt.1.hundred_le_lam
  have M0 := hHeightAlt.1.scaled_adjoint_product_nonneg
  have hLvFirst := lv.1
  have hQ := lv.2.1
  obtain ⟨hAPos6, B, hALe, hBLe, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M)
      (y : LayeredIndex g M → k), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = valueRatio M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, hHeightAlt.1.sz⟩
  obtain ⟨cBound, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, hExistsConst3⟩ := hExistsConst3 g M lv R₀ hR hHeightAlt
  obtain ⟨C, e₁, hC⟩ := GrowthBounds.sum_log_range_le M
  refine GrowthBounds.heightOrSubspaceAlt.mono (c := 2 * ((hAPos6 + 2 + (B + cBound)) * (c + C + 2))) (fun τ k N hBounds2 ⟨𝔥, hUniform12, hden⟩ => ?_) (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 34 hALe)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 34 hBLe)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 34) b₁)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 34) b₂)
    have hSumBound38 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 34 hHeightAlt.1.le.1)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible exact hSumBound38 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.ratIndicator τ hBounds2.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : thetaConstantAtLevel M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : ComplexSubfield := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (valueRatio M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [hBounds2.2.2.1, hBounds2.2.2.2 _ _])
  haveI := hBounds2.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have hFinrankLe : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have hCoordMem : ∀ i, valueRatio M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hK0Prop : Support2 M k₀ τ := ⟨hBounds2.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : valueRatio M c' τ i = valueRatio M c₀ τ i / valueRatio M c₀ τ c' := by
      simp only [valueRatio]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (hCoordMem _) (hCoordMem _)⟩
  set y : LayeredIndex g M → k₀ := fun i => ⟨_, hCoordMem i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have hNGeOne : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hFinrankGeOne : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans hFinrankLe
  have hFinrankAddLe : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have hLogLeW : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have hWLeN : W ≤ n := Nat.le_ceil W
  have hNLeWSq : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have hTwoLeN : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have hDLeN : d ≤ n := hFinrankLe.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (hAPos6 + 2 + (B + cBound)) with hP
  have hNSqLeP : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have BinaryPolynomial2 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (hAPos6 + 1) * (d ^ B * d ^ cBound) ≤ P := by
    rw [hP, pow_add n (hAPos6 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hDLeN _)
    have := Nat.lt_two_pow_self (n := hAPos6 + 1)
    calc 2 * (hAPos6 + 1) ≤ 2 ^ (hAPos6 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left hTwoLeN _
  have hNLePow : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) BinaryPolynomial2)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have hTwoLeP : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((hAPos6 + 2 + (B + cBound)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) hNLeWSq _
  classical
  rcases hExistsConst3 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) hK0Prop n0
    (fun _ => rfl) hUniform12 hden (by omega) (by positivity) AP (by omega) hNLePow (fun p hp => by
      obtain ⟨hp, hpNotDvd⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, hNonzero⟩ := hDegreeHyp k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, hpNotDvd, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have hpCoprimeM : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 hpNotDvd
      have hpCoprime : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (hpCoprimeM.coprime_dvd_right (Dvd.dvd.trans (by norm_num) hLvFirst)) (hpCoprimeM.pow_right 2)
      have hz := hI.perm_apply_eq_of_fixes_torsion (valuation_natCast_eq_one_of_coprime3 O hO hpCoprime) (exp_inv_pow_eq_one (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine hNonzero (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, hNonzero, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, hNonzero, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have hDGeOne : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y hK0Prop n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := height_le_of_self_bound (Height.logHeight_nonneg y) (Nat.cast_nonneg hAPos6) (one_le_pow₀ hDGeOne) (one_le_pow₀ hDGeOne)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (hAPos6 + 1) * (d ^ B * d ^ cBound) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have b1 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have b2 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have exists_injective_family_of_distinct_fibers : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have hyPos : y ≠ 0 := fun e => by
      have := congrArg (fun f : LayeredIndex g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, valueRatio, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y hyPos
    refine ⟨by positivity, s / thetaConstantAtLevel M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / thetaConstantAtLevel M τ c₀ * thetaConstantAtLevel M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, valueRatio, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end Siegel2.uniformHeightOrSubspace
end
