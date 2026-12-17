/- Reading edition
Combines quantitative hypotheses and growth estimates to bound specialized coordinate
heights outside a bounded polynomial zero set using exceptional places, parameter heights
and the discriminant.
-/

module
public import P.Consequences.S.SpecializationOfChartMinorExpansions
public import P.Consequences.W.WeightedChartFamilySizeEstimates
public import P.Consequences.L.LocalChartEstimatesAndGlobalHeights
public import P.Consequences.P.PolynomialDetectingExceptionalTuples
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.importedCharts.AdmissibleBounds

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : WeightedCopyFamily r p γ K)

theorem restrict_coord_index_eq (hX : X.satisfiesStageHypotheses g) (a : X.U ⊕ X.T) : X.pairCoords (X.index a) = X.v a := by
  have hvNe : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := hvNe
    simp [pairCoords, index, CoordinateHeightReduction.paddedCoordinates, CoordinateHeightReduction.nonzeroEntry, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := hvNe
    simp [pairCoords, index, CoordinateHeightReduction.paddedCoordinates, CoordinateHeightReduction.nonzeroEntry, v, hv']

private theorem alg_of_size_mono4 {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : AlgOfSize2 e u t) : AlgOfSize2 e' u t := by
  obtain ⟨H, hHNe4, hHBound, hRest21⟩ := ht
  exact ⟨H, hHNe4, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ τ e e' H H).1 he hHBound, hRest21⟩

private theorem exceptional_mono {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hHNe4, hEvalH6, hRest21⟩ := ht
  exact ⟨H, hHNe4, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ σ e e' H H).1 he hEvalH6, hRest21⟩

private theorem quot_of_size_mono {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : QuotOfSize2 e w t) : QuotOfSize2 e' w t := by
  obtain ⟨a, b, ha, hb, hDistinct, hab⟩ := ht
  exact ⟨a, b, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ τ e e' a a).1 he ha, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ τ e e' b b).1 he hb, hDistinct, hab⟩

private theorem pair_bounded_mono {P : StatementData.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : PairBounded2 e P T) : PairBounded2 e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => alg_of_size_mono4 he (h.2.2.1 b),
    fun j => (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem alg_of_size_of_reindex {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : AlgOfSize2 e (y ∘ σ) t) : AlgOfSize2 e y t := by
  obtain ⟨H, hHNe4, hEvalH6, hRest21⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => hHNe4 ?_, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 hEvalH6 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, hRest21]

private theorem log_height_le_of_nonzero_coords {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem le_of_coupled_bounds_of_coeff_le_half {Y Φ x₀ A t a₁ S₁ S₂ d Hc logNormSum L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (hSmall39 : A * t * a₁ ≤ 1 / 2)
    (hYNonneg : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + logNormSum)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + logNormSum)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have hExpand28 : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + logNormSum) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + logNormSum) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right hSmall39 hYNonneg
  have hExpandEq : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + logNormSum)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + logNormSum)) := by ring
  rw [hExpandEq]
  linarith


private theorem stage_bounds_le_growth_iterates {G : ℕ → ℕ} (hG : Good G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, hAddBound9, hBounded, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hG
  have hSumBound := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hAddBound9 i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hAddBound9 i b x y hx hy).2.1
  have hPowBound := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hAddBound9 i b x y hx hy).2.2.1
  have hCompBound := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hAddBound9 i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((hBounded b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have hIterDouble : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := hSumBound 41 g _ _ hb (small g 3 le_rfl)
    have hCubeBound8 : (g + 3) ^ 3 ≤ G^[43] g := hPowBound 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have hDoubleAtNonneg : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) hIterDouble) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ hDoubleAtNonneg (up 43 44 (by norm_num) hCubeBound8)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      hSumBound 45 g _ _ (up 42 45 (by norm_num) hIterDouble) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have hIterMono : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have hIterDouble : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) hIterMono
    have hDoubleProductBound : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ hIterDouble (up 41 42 (by norm_num) (hdb.trans hb))
    have hDoubleAtNonneg : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ hIterDouble (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have hIterAdd2 : G^[43] g + d ≤ G^[44] b :=
      hSumBound 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have hGBound : G (G^[43] g + d) ≤ G^[45] b := hCompBound 44 b _ _ hIterAdd2 hIterAdd2
    have hIterLe20 : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) hDoubleAtNonneg) hGBound
    have hg3 : g + 3 ≤ G^[42] b := hSumBound 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have hCubeBound8 : (g + 3) ^ 3 ≤ G^[43] b := hPowBound 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have hProductBound16 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ hDoubleAtNonneg hCubeBound8
    have hProdLe29 : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ hProductBound16 (up 41 44 (by norm_num) (hdb.trans hb))
    have hCombinedBound : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      hSumBound 46 b _ _ (up 43 46 (by norm_num) hDoubleProductBound) hIterLe20
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := hSumBound 47 b _ _ hCombinedBound (up 45 47 (by norm_num) hProdLe29)
    exact up 48 60 (by norm_num) hS

private theorem auxiliary_size_le_iterate_sixty {G : ℕ → ℕ} (hG : Good G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, hAddBound9, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hG
  have hIterAdd2 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have hIter44 : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have hIter46 : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have hIter47 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [hIterAdd2, hIter44, hIter46, hIter47]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (hAddBound9 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have hIter48 : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have hIterLe20 : G^[3] (G^[44] g + n) ≤ G^[48] g := hIter48 ▸ hmono 3 3 _ _ le_rfl hn'
  have hIterLe : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have hSumIterBound : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (hAddBound9 48 g _ _ hIterLe hIterLe20).1
  have hProdLe29 : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((hAddBound9 49 g _ _ hSumIterBound hProdLe29).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem exists_polynomial_height_bound {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hX : X.satisfiesStageHypotheses g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises2 X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, IntegralAtFinitePlace X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, hPBound, -, -, -, -, hCompat, hF⟩ := hT
  obtain ⟨-, -, -, hmono, hAddBound9, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hG
  obtain ⟨shiftDerivation, hDerivative⟩ := X.exists_compatible_derivation_basis hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.pair2 hX shiftDerivation with hP
  set regularFunctions2 := X.pairCoordIndex hX shiftDerivation with hRestriction
  set m := stageSizeBound G g with hm
  set g₁ := G^[3] m with hg₁
  have hmLeG1 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (regularFunctions2 i) = X.v (e.symm i) := fun i => X.restrict_coord_index_eq hX _
  let B := {β : X.ChartChoice // ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.pairChartTuple hX shiftDerivation β.1.1 β.1.2.1 β.1.2.2
  have hCardLeG1 : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.card_chart_choice_le_instance_size hG hL hX hDerivative).trans hmLeG1)
  obtain ⟨extraValues, hExtraAdmissible, hframes⟩ := hF g₁ P regularFunctions2 B u (pair_bounded_mono hmLeG1 (X.pair_bounded hG hL hX hDerivative))
    (X.pair_coord_condition_of_dual_basis hX hDerivative) hCardLeG1 (fun β i => quot_of_size_mono hmLeG1 (X.pair_chart_tuple_quot_of_size hG hL hX hDerivative _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.pair_log_jacobian_eq]; exact β.2)
  have hRegularZero : X.normalizedPairCoords hX shiftDerivation 0 = 1 := rfl
  have hRegularSucc : ∀ i : Fin P.n, X.normalizedPairCoords hX shiftDerivation i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.normalizedPairCoords hX shiftDerivation i.succ / X.normalizedPairCoords hX shiftDerivation 0 := by
    have h := (X.independent_parameters_minor_ratios hX).comp e.symm e.symm.injective
    have hRatioEq : (fun i : Fin P.n => X.normalizedPairCoords hX shiftDerivation i.succ / X.normalizedPairCoords hX shiftDerivation 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [hRegularZero, div_one, hRegularSucc]
      rfl
    rw [hRatioEq]
    exact h
  obtain ⟨polyBasis, qs, hps, hBasisSpec⟩ := hCompat m P regularFunctions2 (X.normalizedPairCoords hX shiftDerivation) (X.pair_bounded hG hL hX hDerivative) hind
    (X.regular_ratio_quot_of_size hG hL hX hDerivative)
  obtain ⟨Q, hQb, hTest, hTestNonzero⟩ := CoordinateHeightReduction.exists_exceptional_test_polynomial hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have hWComp : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : IndependentParameterField := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have hG1LeG : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have hGLeG2 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have hgLeG2 : g ≤ g₂ := hgm.trans (hmLeG1.trans (hG1LeG.trans hGLeG2))
  have hCardLe : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hSumCard : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have hStructData : E.StructuralData g₂ X.W :=
    ⟨hSumCard.trans hgLeG2, hCardLe.trans hgLeG2, fun l => alg_of_size_mono4 hgLeG2 (hX.size l)⟩
  have hAdmissible : Field.IsAdmissible8 g₂ E.y (X.exceptionalValues shiftDerivation ∪ extraValues) := by
    obtain ⟨hEvalFew, hEvalOptimal⟩ := X.evaluation_set_few_optimal hG hL hX hDerivative
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (hAddBound9 0 (G g₁) _ _ (hmLeG1.trans hG1LeG) le_rfl).1
      exact (Nat.add_le_add hEvalFew hExtraAdmissible.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact alg_of_size_mono4 ((hmLeG1.trans hG1LeG).trans hGLeG2) (hEvalOptimal f hf)
      · have h1 := hExtraAdmissible.2 f hf
        have hx : P.x ∘ regularFunctions2 = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact alg_of_size_mono4 hGLeG2 (alg_of_size_of_reindex X.v e.symm h1)
  obtain ⟨h₀, hPointSpec6, hPointSpec, hPoint⟩ := hPBound E g₂ (γ ⊕ Fin (r + 1)) X.W (X.exceptionalValues shiftDerivation ∪ extraValues) hStructData hX.genTop hAdmissible
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have hEffective := (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have hEffectiveN := ((ArithmeticCore.V.Vojta.polynomial_bound_properties2 (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (ArithmeticCore.V.Vojta.polynomial_bound_properties2 (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (ArithmeticCore.V.Vojta.polynomial_bound_properties2 (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 hPointSpec6 hEffective
    have h2 := (ArithmeticCore.V.Vojta.polynomial_bound_properties2 (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 hEffectiveN
    refine (ArithmeticCore.V.Vojta.polynomial_bound_properties2 (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans hCardLe
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact hSumCard
    exact auxiliary_size_le_iterate_sixty hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero hPointSpec ?_) ?_
    · rw [aeval_rename, hWComp]
      exact hTestNonzero _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, hGeneratorsMem, hzMem⟩ := hPoint F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (hzMem i).1
  have hValEq : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (hzMem i).2
  have hEvalMem : ∀ f ∈ X.exceptionalValues shiftDerivation, f ∈ z.A := fun f hf => hGeneratorsMem f (Finset.mem_union_left _ hf)
  have hInvMem : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => hEvalMem _ (by simp [exceptionalValues])
  have hJacMem : ∀ β : X.ChartChoice, ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => hEvalMem _ (by simp only [exceptionalValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => hEvalMem _ (by simp [exceptionalValues])
  have hNoneInvMem : (X.f none)⁻¹ ∈ z.A := hEvalMem _ (by simp [exceptionalValues])
  set fs : Option X.T → F := fun s => z.val (X.f s) with hFsDef2
  set logJacVals : X.ChartChoice → F := fun β => z.val (ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem β.1 β.2.1 β.2.2))
    with idx14
  have hxo : x X.o = 1 := by rw [← X.val_coord z hA hInvMem hValEq, hX.coordOrigin, val_one2]
  have hNonzero : ∀ l, x l ≠ 0 → X.coord5 l ≠ 0 := fun l hl h => hl (by rw [← X.val_coord z hA hInvMem hValEq, h, val_zero2])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.chart2 b (hNonzero b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have hNoneNe : fs none ≠ 0 := (val_inv_and_ne_zero3 z (hfA none) hNoneInvMem hX.denomNeZero).2
  obtain ⟨a, finiteChartChoice, hajNe, hJ, hKey⟩ := X.global_bound_of_chart_expansions hX.card_le hX.bounded c x hxo hΛ hc fs hNoneNe logJacVals
    (fun b hb ε s => X.val_minor_eq_sum_log_jacobians z hA hInvMem hValEq hX hDerivative hJacMem b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show CoordinateHeightReduction.nonzeroEntry X.W _ ∈ z.A
      unfold CoordinateHeightReduction.nonzeroEntry
      split_ifs
      · exact one_mem _
      · exact hA _
  have hRestrictedValues : (fun i => z.val (P.x (regularFunctions2 i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← hValEq]
    congr 1
    exact (congrFun hWComp i).symm
  have hNotVanish : ¬ Exceptional2 (G g₁) (fun i => z.val (P.x (regularFunctions2 i))) := by
    rw [hRestrictedValues]
    exact hTest _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => hGeneratorsMem f (Finset.mem_union_right _ hf)).resolve_left hNotVanish)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => hajNe v (by simp only [logJacVals, h0, val_zero2])⟩
  let b' : FinitePlace F → B := fun w => ⟨finiteChartChoice w, fun h0 => hJ w (by simp only [logJacVals, h0, val_zero2])⟩
  have hPairingEq : ArithmeticCore.V.placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a' b' =
      ArithmeticCore.V.placeLogSum logJacVals (fun β => X.specializedChartTuple c x β.1 β.2.1 β.2.2) a finiteChartChoice := by
    have hj : ∀ β : B, z.val (P.logJacobian2 (u β)) = logJacVals β.1 := fun β => by
      simp only [u, P, logJacVals]
      rw [X.pair_log_jacobian_eq]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.specializedChartTuple c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.specializedChartTuple c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.val_chart_tuple z hA hInvMem hValEq _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold ArithmeticCore.V.placeLogSum
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : ArithmeticCore.V.placeLogSum logJacVals (fun β => X.specializedChartTuple c x β.1 β.2.1 β.2.2) a finiteChartChoice ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    hPairingEq.symm.trans_le (hframe a' b')
  have hSpecialises2 : Specialises2 P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (aeval_mem_and_val_aeval27 z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (val_zero2 z))
  have hNotExceptional2 : ¬ Exceptional2 (G m) ((fun i => z.val (P.x i)) ∘ regularFunctions2) := fun hex =>
    hNotVanish (exceptional_mono (hG.1 hmLeG1) hex)
  have h2 := (hBasisSpec F (fun i => z.val (P.x i)) hSpecialises2).resolve_left hNotExceptional2
  have hRegularMem : ∀ i, X.normalizedPairCoords hX shiftDerivation i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [hRegularSucc]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) hNoneInvMem
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (polyBasis 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (aeval_mem_and_val_aeval27 z P.x hxA _).1
  have hEvalSmul : (fun i => aeval (fun i => z.val (P.x i)) (polyBasis i)) = z.val qs • fun i => z.val (X.normalizedPairCoords hX shiftDerivation i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← mem_and_val_mul z hqs (hRegularMem i)]
    exact (aeval_mem_and_val_aeval27 z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have hEvalHeight2 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (polyBasis i)) ≤
      logHeight fun i => z.val (X.normalizedPairCoords hX shiftDerivation i) := by
    rw [hEvalSmul]
    by_cases hZero49 : z.val qs = 0
    · rw [hZero49, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ hZero49]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.normalizedPairCoords hX shiftDerivation k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [hRegularSucc]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (hValEq (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, mem_and_val_mul z (hfA _) hNoneInvMem, (val_inv_and_ne_zero3 z (hfA none) hNoneInvMem hX.denomNeZero).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.normalizedPairCoords hX shiftDerivation i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (ArithmeticCore.V.Northcott3.log_height_le_sum_log_height_one3 _).trans ?_
    have hHeightSum : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, hHeightSum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.normalizedPairCoords hX shiftDerivation 0)) = 0 :=
      (congrArg logHeight₁ (val_one2 z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have hCompEq : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [hCompEq]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine log_height_le_of_nonzero_coords x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := hNonzero l hl
    show x l = z.val (X.pairCoords ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [pairCoords, CoordinateHeightReduction.paddedCoordinates, Fin.cons_succ, Equiv.symm_apply_apply,
      CoordinateHeightReduction.nonzeroEntry, if_neg hW]
    rw [hValEq]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with hLDef
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with hHEstimate
  set logNormSum : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with hYDef
  set Φ : ℝ := logHeight fs with hPhiDef
  set A : ℝ := (G m : ℝ) with hADef
  set t : ℝ := (X.T.card : ℝ) with htDef2
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have hdNonneg : 0 ≤ d := Nat.cast_nonneg _
  have hLGeOne : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hHcNonneg : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hCombinedNonneg : 0 ≤ logNormSum := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have hANonneg : 0 ≤ A := Nat.cast_nonneg _
  have htNonneg : 0 ≤ t := Nat.cast_nonneg _
  have hS2GeOne : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := hEvalHeight2.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (polyBasis i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + logNormSum := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) hHcNonneg
    linarith [hKey, h1]
  have hCardLeGm : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have hCardBound : 2 * G m * X.T.card ≤ g₁ := by
    have hGAux : G m ≤ G^[1] m := le_rfl
    have hSumBound2 := (hAddBound9 1 m _ _ hGAux hGAux).1
    have hGLeIter2 : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (hAddBound9 2 m _ _ hSumBound2 hGLeIter2).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ hCardLeGm
      _ ≤ G^[2 + 1] m := h3
  have hSmall39 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hCardBound
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := le_of_coupled_bounds_of_coeff_le_half hANonneg htNonneg hSmall39 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨hFirstStageBound, hConstants⟩ := stage_bounds_le_growth_iterates hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have hCoeffBound : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hFirstStageBound
    push_cast at this
    simpa [hADef, htDef2, hS₂, hm, stageSizeBound] using this
  have hWeightedSumBound : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hConstants
    push_cast at this
    simpa [hADef, htDef2, hS₂, hS₁, hd, hm, hg₁, stageSizeBound] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + logNormSum)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * logNormSum + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have hMulMono : 2 * A * t * logNormSum ≤ (2 * A + 2 * A * t * S₂) * logNormSum := by
    have hDoubleAtNonneg : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) hANonneg) htNonneg
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left hS2GeOne hDoubleAtNonneg
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this hCombinedNonneg
  have hLeMulL : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hANonneg) hdNonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hANonneg) htNonneg) (by linarith)) hdNonneg)) hLGeOne
  have hScaledBound : (2 * A + 2 * A * t * S₂) * (logNormSum + Hc) ≤ (G^[60] g : ℝ) * (logNormSum + Hc) :=
    mul_le_mul_of_nonneg_right hCoeffBound (add_nonneg hCombinedNonneg hHcNonneg)
  have hMainBound : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right hWeightedSumBound (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + logNormSum)) := hab
    _ ≤ (G^[60] g : ℝ) * (logNormSum + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (logNormSum + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * logNormSum := by
        ring
      have hExpand28 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [hMulMono, hLeMulL, hScaledBound, hMainBound, e2, hExpand28]

end ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
