/- Reading edition
Combines period chart bounds, height comparisons, optimal subvariety inputs,
equidistribution, exponential order and density estimates with a recursive bound to prove
the level bound statement for mixed Shimura data.
-/

import P.Shimura.R.ReductionStepStatements
import P.PureShimura.G.GeneratedFieldValuationTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply exists_finset_iff constant_one_admissible)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)

set_option maxHeartbeats 800000 in
theorem _root_.MixedShimura3.R.level_bound (hPeriodChart : PeriodRepresentationOfChartBounds) (hSourceThree : sourceThreeBounds) (hSourceAux : GeneratedFieldDegreeBound) (hHeightComparison2 : HomogeneousHeightComparison) (hHeightAux6 : AuxiliaryVanishing) (hComparison41 : TaggedLimitProperty) (hOptimalBound : TranslationBoundsAndSubmoduleCriterion)
    (exists_binary_field : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution) (exists_small_sol : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) (exists_unit_lift : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation) (hSolve3 : Siegel2.uniformHeightOrSubspace.QuotientDensityBound) (hCover41 : Siegel2.uniformHeightOrSubspace.UnionDensityBound) (hRec : FunctionalTranscendence.recursive_bound_spec) : MixedShimura3.R.MainReduction10 := by
  intro exists_remaining_witness D C ζ hZeta m n hDim
  classical
  obtain ⟨c1, hPeriodChart⟩ := hPeriodChart D C ζ hZeta m n hDim
  obtain ⟨c2, hSourceThree⟩ := hSourceThree D C ζ hZeta m n hDim
  obtain ⟨remainWitness, exists_remaining_witness⟩ := exists_remaining_witness D c2 (Fin n)
  obtain ⟨_, hSourceAux⟩ := hSourceAux D C ζ hZeta m n hDim
  obtain ⟨_, hHeightComparison2⟩ := hHeightComparison2 D C ζ hZeta m n hDim
  obtain ⟨_, hHeightAux6⟩ := hHeightAux6 D C ζ hZeta m n hDim
  obtain ⟨_, hComparison41⟩ := hComparison41 D C ζ hZeta m n hDim
  obtain ⟨_, hOptimalBound⟩ := hOptimalBound D C ζ hZeta m n hDim
  refine ⟨(c1 + 1) * remainWitness + 1 + (c1 + 1) + remainWitness, ?_⟩
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD fibreInterpInt hRowBound hv
  have hTwo := hD.two
  have hPowMono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, hgSpec, 𝒮, Γ, hC, s, hs, s1, rfl, hFrame⟩ := hPeriodChart L I T ξ x S X Z ev N hD ((hPowMono (by omega)).trans fibreInterpInt)
  replace hC := restricts_with_diagonal_mono hC (hPowMono (Nat.le_add_right c1 1))
  have hXLePow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, remaining_condition, M, hP, hG⟩ := exists_remaining_witness g R (Fin m) (X ^ (c1 + 1) : ℕ) (shiftedRenamedPoly hgSpec) 𝒮 Γ (by exact_mod_cast hTwo.trans hXLePow)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) hgSpec, by simp [shiftedRenamedPoly]⟩ hC.cast_val_of_dvd.1 hC.cast_val_of_dvd.2.1 hC.cast_val_of_dvd.2.2.2 hC.cast_val_of_dvd.2.2.1
    (hSourceThree L I T ξ S X Z ev N _ hgSpec g R 𝒮 Γ hD.mod hTwo hXLePow hC)
  have hL := hComparison41 L I T ξ X _ hgSpec g R 𝒮 Γ r y k β remaining_condition M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) → I.t → HasCuspLimitPair I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, hBasis⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_finSuccEquiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, Siegel2.FrobeniusProjectiveFiltration.val_mul52 ev (hBasis _) (Siegel2.FrobeniusProjectiveFiltration.aeval_mem _ hBasis Q), hD.mod.ev_eq_matrix_expression, e, zero_mul]
    exact (hC.cast_val_of_dvd.1.mem s hs).1 (by simp [complexify2, shiftedRenamedPoly, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq_matrix_expression, e, Siegel2.FrobeniusProjectiveFiltration.val_zero2])
  rcases hG s hs U N₀ v K κ hRowBound hv with hCase | ⟨levelPowerOperator, hLevelPow, hLevelSpec, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hCase
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨hgSpec, levelPowerOperator, hC.nd.1, hC.nd.2.2.trans (hPowMono (by omega)), hLevelPow, (Siegel2.uniformHeightOrSubspace.exp_bound_to_pow_two hTwo hLevelSpec).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp hLp hY => ?_⟩
  obtain ⟨v, hw, hl⟩ := hl l lp hLp
  refine ⟨v, hw, ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) →
      IsSpanQuotient K remainWitness fun γ : Γ => lam R l (gatherAt l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.ev_eq_matrix_expression, a, Siegel2.FrobeniusProjectiveFiltration.val_sub19 ev (hBasis _) (hBasis _), hD.mod.ev_eq_matrix_expression, hD.mod.ev_eq_matrix_expression, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (congruence_act_preserves_theta_ratio _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, approxTranslates, forAllBounded, hO, hUSpec⟩ := exists_unit_lift n r y hP.pos hP.ind
  have uH := hUSpec.1
  obtain ⟨q₀, hq₀⟩ := hRec _ _ _ _ 𝒮 Γ hC.cast_val_of_dvd.1 hC.cast_val_of_dvd.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, hGSpec, hφ, hσ, hGRest⟩ := hHeightComparison2 L I T ξ _ hgSpec g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ approxTranslates
  obtain ⟨evAlt, e1⟩ := hφ s hs
  have eT : (fun j => val evAlt (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_finSuccEquiv_apply (fun j => val evAlt (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_finSuccEquiv_apply])
  haveI := (hSourceAux L I T ξ S X Z ev N m₀ l Y Λ G hD.mod hTwo ok).2.1
  have hOver : Siegel2.FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) (forAllBounded.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => upperRay r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => upperRay r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun hGSpec.1 (finSuccEquiv n i)
        rw [reindex_finSuccEquiv_apply] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(sum_product_of_injective_placement (Λ := Λ) (m := m) G.j forAllBounded).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (upperRay r y u₀, actFiber γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.cast_val_of_dvd.1.exists_stabilize_of_monotone _ γ.2 _ ((hP.monoElt i).2 u₀ uH)
  choose σ σa hComp13 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), actFiber (x * a).1 (β i u₀) = actFiber x.1 (actFiber a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((FunctionalTranscendence.action_identities_hold g _).2 a.1 (point_mem_domain_of_mem hC ((hP.monoElt i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), upper_companion (G.K T ξ) (σ i a) = upper_companion (G.K T ξ) (σ i' b) →
      upper_companion (G.K T ξ) (σ i (x * a)) = upper_companion (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (theta_coordinates_monodromy_transform hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (theta_coordinates_monodromy_transform hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have hSigmaInv : ∀ i (a : Γ), ∀ h ∈ H, upper_companion (G.K T ξ) (σ i (h * a)) = upper_companion (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (theta_coordinates_monodromy_transform hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
    ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion _ σ
  have hI' : (⋃ i, Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := hGRest s' h1
      obtain rfl : upperRay r y u₀ = w := hGSpec.1.trans (by simpa only [Siegel2.FrobeniusProjectiveFiltration.alg_equiv_fixes_var] using up.1.symm)
      obtain ⟨β', hBetaMem, rfl⟩ := hP.existsUnique_lift2 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' hBetaMem
      exact ⟨i, ⟨γ, hγ⟩, (upper_companion_eq_iff G T ξ (hComp13 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨hIBasis, hIdealBound⟩ := exists_binary_field n L T hb (G.K T ξ) _ I₀ hOver hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (hComp13 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hValLt : ∀ i, forAllBounded.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s := fun i h => by
    have hLi := (hL i).1
    obtain ⟨s, -, h2⟩ := exists_small_sol _ r y _ hLi ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hUSpec.2.2 _ _ _ _ (constant_one_admissible r y).1 hLi (constant_one_admissible r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have hBranch := fun i (γ : Γ) v' (h : forAllBounded.valuation ((β i u₀).2 I.z) < 1) =>
    hOptimalBound L I T ξ _ hgSpec g R 𝒮 Γ r y (β i) (remaining_condition i) (M i) γ (κ i) u₀ forAllBounded m₀ l Y Λ (gatherAt l v) v' hC (hP.monoElt i) hUSpec lp
      (hP.remaining_condition i).2.2 (hP.wittVariables i false) (hκ i (hValLt i h))
  refine ⟨G, evAlt, forAllBounded.comap G.j, { hD with mod := { hD.mod with
      ev_eq_matrix_expression := fun i => by rw [← e1.2.1 i, hFrame]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    hHeightAux6 L I T ξ _ S X Z ev N _ hgSpec g R 𝒮 Γ m₀ l Y Λ G hD hC hY ok, hOver, fun sArg s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hIBasis (upper_companion _ s')
    have e : Place2 G T ξ (forAllBounded.comap G.j) (upper_companion _ s') = Place2 G T ξ (forAllBounded.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := transfer_iff I G T ξ (forAllBounded.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_transfer_iff G T ξ forAllBounded (hComp13 i γ) 1 1
    rw [e] at a
    exact ((hBranch i γ 1 (b.1.1 (a.1.2 h))).1 sArg).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
      (Place2 G T ξ (forAllBounded.comap G.j) ι).valuation (generator5 G T ξ I.z) < 1 ∧
        SubmoduleModel Λ (gatherAt l v) v' (generator5 G T ξ) (gaussianDeriv G T ξ) (Place2 G T ξ (forAllBounded.comap G.j) ι) I.t
    have sat : IsSaturated2 (forAllBounded.comap G.j) B := fun ι h ι' h2 => by
      have e : Place2 G T ξ (forAllBounded.comap G.j) ι = Place2 G T ξ (forAllBounded.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := hCover41 _ k K remainWitness (fun i => Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := hIdealBound B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : remainWitness ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (baseKernel T) (G.K T ξ) := by rw [f]; ring
          _ ≤ remainWitness * I₀.card * Module.finrank (baseKernel T) (G.K T ξ) := Nat.mul_le_mul_right _ u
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
        · exact hSolve3 Γ _ (fun γ => upper_companion (G.K T ξ) (σ i γ)) (fun γ => lam R l (gatherAt l v) v' (κ i) (M i) γ I.t) B K remainWitness H (eqv i i)
            (hSigmaInv i) (fun a ha => (hBranch i a v' h).2
            ((comap_transfer_iff G T ξ forAllBounded (hComp13 i a) (gatherAt l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (hValLt i h))
        · have : ((B : Set _) ∩ Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_transfer_iff G T ξ forAllBounded (hComp13 i a) (gatherAt l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := transfer_iff I G T ξ (forAllBounded.comap G.j) s' (gatherAt l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩

end PureShimura2.H.E
