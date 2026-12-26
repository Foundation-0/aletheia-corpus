/- Reading edition
Proves monotonicity of forms over a field under coordinate reindexing, ratio algebraicity
from ratio covering, countability of rational Lie subalgebras, and assembles lower height
bounds by induction.
-/

import P.MixedShimura.O.OptimalCountingInputStatements
import P.MixedShimura.G.GenericPointsOfWeaklySpecialLoci
import P.SpecialSubvarieties.L.LinearCoordinateFamiliesAndScaling
import P.AdditionalResults.C.CountableAlgebraicClosureFields

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.periodMatrix3.ActiveKeysBounded
open Siegel2 Matrix MvPolynomial ZilberPink3 MixedShimura2.C MixedShimura2.periodMatrix3.WeakSpecialGeneric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem over_rename {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := over_iff_exists_map.1 h
  over_iff_exists_map.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem formsOver_mono_of_reindex {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.formsOver θ K ⊆ F.formsOver θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, over_rename b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem is_algebraic_of_le {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem coord_div_mem_ratio_field {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ kerFixedField K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem ratioAlgebraic_of_ratio_cover {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    IsRatioAlgebraic K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, coord_div_mem_ratio_field K x d₀ d⟩ : kerFixedField K x)

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3)
include l in
theorem central_lie_bot_le2 (𝔥 : Lie (g + r)) : modular_uniform_below_budget g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.hML2 g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) (0 : IsPowerProductForm g r ℚ) 0 = 0 by simp [toSubmodule2, matrixBlock]]
  exact 𝔥.zero_mem

include G l k b
theorem integralMatrixAction : PeriodMapAndIndexCriterion := by
  intro good alg pr g M lv
  have hLvMono := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M hLvMono).good
  have key : ∀ r, ∃ D : AsympMonotone g r M ⊥, (∀ K : Subfield ℂ, F.formsOver (co M) K = F.formsOver D.θ K) ∧
      ∀ K, ∀ T ∈ siegelBlockMatrices g r, growthRate K (D.θ T) = growthRate K (co M T) := fun r => by
    obtain ⟨blockFamily2, md'⟩ := (b.hDefMatrix g r M _ _ hg).1
    have blockSumEmbedding := b.hMLeB2 g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family l.hMatrixInput blockSumEmbedding md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (formsOver_mono_of_reindex _ d' K).antisymm (formsOver_mono_of_reindex _ d K), fun K T t =>
      (ratio_rank_le_of_dependence k.hRK (co_ne_zero blockSumEmbedding t) (D.discriminant_ne_zero_of_adjoint t) (ratioAlgebraic_of_ratio_cover fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (ratio_rank_le_of_dependence k.hRK (D.discriminant_ne_zero_of_adjoint t) (co_ne_zero blockSumEmbedding t) (ratioAlgebraic_of_ratio_cover fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.HasBoundedAnnihilatingPolynomial := alg g M hLvMono r ⊥ D
    have s : D.SpecialSet2 _ := ⟨𝔥, T, a, central_lie_bot_le2 l 𝔥, rfl⟩
    have e1 : F.coordForm (co M) = D.coordForm := e ⊤
    rw [IsIrreducibleClosed, complexDimension2, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (central_lie_bot_le2 l 𝔥), AsympMonotone.special_set_closed_over_algebraics G al.1 s⟩
  · obtain ⟨D, e, hDSpec⟩ := key r
    have al : D.HasBoundedAnnihilatingPolynomial := alg g M hLvMono r ⊥ D
    have e1 : F.coordForm (co M) = D.coordForm := e ⊤
    have e2 : projectiveLocus M K p = D.pointClosureOver K p := by rw [projectiveLocus, F.pointClosureOver, e]; rfl
    have hFinrankEq := AsympMonotone.fiber_dim_add_finrank_eq l al hp
    rw [finrank_bot, add_zero, specialHull, sup_eq_left.2 (central_lie_bot_le2 l _)] at hFinrankEq
    obtain ⟨d0, q, -⟩ := b.hBoundInput3 g r M _ _ hg ⊥ D
    simp only [IsIrreducibleClosed, complexDimension2, logDetDefect, e1, e2, sd, ← hFinrankEq, ← hDSpec K p hp]
    exact ⟨((G.f.binaryTag _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have blockSumEmbedding := b.hMLeB2 g r M _ _ hg
    obtain ⟨𝔮, s1, s2, hQSpec⟩ := hundred_le_lam l a
    obtain ⟨ambientLie, uPrime, -, sl, -⟩ := l.minimalSubvarieties g r 𝔮 𝔥 ⊥ T s1 s2 hQSpec (central_lie_bot_le2 l 𝔥)
    obtain ⟨a', w, hwSpec, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 ambientLie uPrime T a' sl s1 w hwSpec).2
    have r1 := transcendence_degree_le_orbit_dim G l k b.hB1 blockSumEmbedding a b.hThetaSum hg sl (central_lie_bot_le2 l 𝔥) s1 w hwSpec h1 h2
    have hBasis18 := countable_ratioField F.AlgNumbers (co M a')
    refine ⟨{h ∈ F.coordForm (co M) | ∀ y ∈ lieLocus 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l hγ) hy.1, fun h m => (eq_zero_iff_of_proportional m.1 (((blockSumEmbedding.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := exists_proportional_of_vanishing G l k b.hB1 blockSumEmbedding a _ r1 _ (blockSumEmbedding.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := blockSumEmbedding.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem maskAssignment_comparison (shiftedVertexProduct : CoordinateProductAndLevelCompatibility) : TranscendenceDegreeCompatibility := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.grading_rep.1
    obtain ⟨ι, hι⟩ := (shiftedVertexProduct g r 0 M).2 M' M0 d
    have blockSumEmbedding := b.hMLeB2 g r M _ _ L.good
    refine (G.f.hFieldTower _ (countable_ratioField F.AlgNumbers (co M T))).2.1 _ ((Set.countable_range fun γ : SubFamily (g + r) =>
      co M' (act2 γ.1 T) c / co M' (act2 γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.hThetaSum g r M' M0 L'.good.is_galois_of_algebraic_alg_closed σ
      (fx _ (le_sup_left (a := F.AlgNumbers) (exp_inv_two_sq_mem_algebraic_numbers M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (co_ne_zero blockSumEmbedding t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := blockSumEmbedding.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (coord_div_mem_ratio_field F.AlgNumbers (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (ratio_eq_of_proportional p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, hProjSpec⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.hMLeB2 g₁ r₁ M _ _ L₁.good
    have m := b.hMLeB2 g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 hLeMul3 using fun x => hProjSpec x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => hProjSpec (none, c₁) x (Or.inl rfl)
    have z : co M (reindexedBlockDiagonal s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, hLeMul3, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (co_ne_zero m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (co_ne_zero m₁ hs)).2.2.1).1 (ratioAlgebraic_of_ratio_cover fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, hLeMul3, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := ratio_rank_le_of_dependence k.hRK (K := kerFixedField K (co M s)) z (co_ne_zero m t) (ratioAlgebraic_of_ratio_cover fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem countable_lie_subalgebras2 (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (MatrixFamily n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (MatrixFamily n ℚ) => Submodule.span ℚ (s : Set (MatrixFamily n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : CoordinateProductAndLevelCompatibility) (fb : ProductDefectAdditivity) (hLowInput : TranscendenceDegreeCompatibility) : DuplicationModelHeightLowerBound := by
  intro g r j M M' V K c₀ I n p L hWeightConst L' dimBound d hV hBasis18 evalMap dimensionGrowth hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => dimBound i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.grading_rep.1 d
    have blockSumEmbedding := b.hMLeB2 g r M _ _ L.good
    have mb' := b.hMLeB2 g r M' _ _ L'.good
    obtain ⟨𝒯, hTSpec⟩ := (b.hDefMatrix g r M _ _ L.good).1
    obtain ⟨blockFamily2, hTPrimeSpec⟩ := (b.hDefMatrix g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, hGenSpec2⟩ := G.f.hNSucc _ _ _ (G.f.hFieldInput _ _ _ _ _ hTSpec).1
    have sV : V ⊆ siegelBlockMatrices g r := by
      obtain ⟨_, -, rfl⟩ := dimensionGrowth
      exact fun _ h => h.1
    have hPMemV := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, hPiSpec⟩ := hπ (Fin.init p) fun i => hPMemV _
    show _ ≤ sd (reindexedBlockDiagonal (shiftedVertexProduct j (Fin.init p)) (p (Fin.last j)))
    generalize shiftedVertexProduct j (Fin.init p) = s at hs hPiSpec i0
    let y : Fin (j + 1) → Fin (complexDimension2 M V) → ℂ := fun i a => F.embed2 (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (complexDimension2 M V) => y x.1.castSucc x.2)).toSubfield
    have hKLeF0 : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ GrowthBounds.hasModularRealizations.countable_algebraic_closure_subfield F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ GrowthBounds.hasModularRealizations.is_alg_closed_algebraic_closure_subfield F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, hKLeF0 h⟩ : F₀)
    have hAlgIndep : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine GrowthBounds.hasModularRealizations.mem_algebraic_closure_of_dependent_cons (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, hKLeF0 h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := co_ne_zero blockSumEmbedding (hPMemV i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K evalMap _ (hPMemV _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (point_closure_subset_of_mem_closed dimensionGrowth (hp _).1))) (Nat.not_succ_le_self _)
    have hRatioMem : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [hPiSpec, hPiSpec, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => mem_alg_closed_of_is_algebraic (is_algebraic_of_le (sup_le (algebraic_numbers_le_alg_closed K₁) (Subfield.closure_le.2 ?_))
        (hLowInput.1 g r M M' L L' d _ (hPMemV i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := hPMemV (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : complexDimension2 M V ≤ growthRate K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (co_ne_zero blockSumEmbedding t) (co_ne_zero blockSumEmbedding t)).1 c₀ (hp _).2 _).2 ⟨I, hAlgIndep⟩).trans
        (ratio_rank_le_of_dependence k.hRK (co_ne_zero mb' t) (co_ne_zero blockSumEmbedding t) (ratioAlgebraic_of_ratio_cover fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => orbitSet (degree_closure_realization g r M) {T' | IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) (Z 𝔥) →
        F.Closed2 (siegelBlockMatrices g r) (F.formsOver (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) (Z 𝔥)
      · exact ((G.f.hBinaryInput _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := countable_lie_subalgebras2 (g * j + g + (r * j + r))
    obtain ⟨K', hAdjointPairs, hKAddTwo, hLower, hWeightedMulLe⟩ := exists_countable_alg_closed_extension K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨hGenFirst, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.binaryTag _ _ _ _ _ hTPrimeSpec).1 _ K' hGenFirst hLower
    have hTPrimeMem : T' ∈ V := point_closure_subset_of_mem_closed (closed_of_coeff_set_subset k₁ dimensionGrowth) tV ⟨t1.1, fun f h => t1.2 f (formsOver_mono_of_reindex ι hι K₁ h)⟩
    obtain ⟨hGenBounds, hGenSpec, -⟩ := L.gen r K' hWeightedMulLe T' t1.1
    have r2 : complexDimension2 M V ≤ complexDimension2 M (projectiveLocus M K' T') := by
      rw [hGenSpec]
      refine r1.trans (y2.ge.trans (((G.f.hNSucc _ _ _ (G.f.hFieldInput _ _ _ _ _ hTPrimeSpec).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' hWeightedMulLe T' t1.1).2.1.le.trans (ratio_rank_le_of_dependence k.hRK (co_ne_zero blockSumEmbedding t1.1) (co_ne_zero mb' t1.1) fun c c' =>
          is_algebraic_of_le (sup_le_sup_right (algebraic_numbers_le_alg_closed K') _) (hLowInput.1 g r M M' L L' d _ t1.1 c c')))))
    have hSpanEq : projectiveLocus M K' T' = V := by_contra fun h => absurd ((hGenSpec2 _ hGenBounds).2 V hV
      ((point_closure_subset_of_mem_closed (closed_of_coeff_set_subset (k₁.trans hAdjointPairs) dimensionGrowth) hTPrimeMem).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, hFbSpec⟩ := fb _ _ g r s hs T' t1.1
    have hNApplied := hn 𝔨 T' f1 (hSpanEq.superset.trans (point_closure_subset_of_mem_closed (K := K') (by
      rw [f2]
      exact closed_of_coeff_set_subset (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans hKAddTwo))
        (hu _ (by have := hWeightConst r 𝔨 T' f1; rwa [f2] at this))) (mem_orbit_hull _ (mem_own_lie_domain _ t1.1))))
    have hWeightedMem : ∀ {x : CoordinateFamily (g + r)}, x ∈ siegelBlockMatrices g r → reindexedBlockDiagonal s x ∈ siegelBlockMatrices (g * j + g) (r * j + r) := fun h =>
      ((l.orbitEquiv _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : RationalPeriodMap (g * j + g) M' := dimBound (j + 1) le_rfl
    have ad := ((l.hMatrixInput _ _).2.2 _ (hWeightedMem t)).1
    obtain ⟨-, hAdSpec, hTernaryWeights⟩ := L2.auxInput4 _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (co_ne_zero (b.hMLeB2 _ _ M' _ _ (dimBound j (Nat.le_succ j)).good) hs)
    have hSubMem := point_closure_subset_of_mem_closed hTernaryWeights (mem_orbit_hull _ (mem_own_lie_domain _ (hWeightedMem t))) (show reindexedBlockDiagonal s T' ∈ _ from ⟨hWeightedMem t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ siegelBlockMatrices g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (reindexedBlockDiagonal s x)) P := fun x h => by
        rw [eval_bind, ← toFiltration_smul2 h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        over_bind (fun a => algebraic_numbers_le_alg_closed K₁ (h2 a)) _ fun i => (over_C (hRatioMem _ _)).mul (over_X _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have hGenSingleton := (L2.gen _ F.AlgNumbers inferInstance _ (hWeightedMem t1.1)).2.2 {reindexedBlockDiagonal s T'} rfl
      (Set.singleton_subset_iff.2 (mem_own_locus _ _ (hWeightedMem t1.1)))
    have hSInfLe := Nat.sInf_le (s := {m | ∃ S, SpecialPointSystem M' S ∧ {reindexedBlockDiagonal s T'} ⊆ S ∧ complexDimension2 M' S = m}) (m := sd (reindexedBlockDiagonal s T))
      ⟨_, ⟨_, _, ad, central_lie_bot_le2 l _, rfl⟩, Set.singleton_subset_iff.2 hSubMem, hAdSpec⟩
    rw [logDetDefect, F.sectionMassDefect, sub_left_inj, Nat.cast_inj] at hGenSingleton
    rw [hGenSingleton, hFbSpec] at hSInfLe
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 hNApplied).trans hSInfLe

end MixedShimura2.periodMatrix3.ActiveKeysBounded
