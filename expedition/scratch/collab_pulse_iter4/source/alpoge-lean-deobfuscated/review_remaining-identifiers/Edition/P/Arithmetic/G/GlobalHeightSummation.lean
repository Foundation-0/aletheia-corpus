/- Reading edition
Finite support turns the sums over places into finite sums. The proof combines the product
formula and local estimates. In positive degree the auxiliary hypothesis can give the
first alternative directly. Otherwise the proof derives the global height inequality.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.A.AtlasPlaceSumAndHeightEstimates
public import P.Arithmetic.A.AtlasSizeAndEvaluationMonotonicity
public import P.Arithmetic.P.PairHeightTransferPreliminaries
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights Real

namespace GlobalHeightSum

variable {F : Type} [Field F] [NumberField F]

theorem finsum_eq_sum_of_support_subset2 {f : IndexSet F → ℝ} {S : Set (IndexSet F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem finsum_log_sup_norm_eq_logHeight (hPL : ProductFormulaProperties) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : IndexSet F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : IndexSet F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : IndexSet F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem finite_support_log_bound (hPL : ProductFormulaProperties) (R : ℕ+) :
    (fun w : IndexSet F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [IndexSet.bound, h1, inv_one, max_self, Real.log_one])

theorem finsum_local_term_eq_degree_mul (hC : importedCharts.TruncatedCountProperties) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, chartPlaceLogWeight P y w = finrank ℚ F * P.truncCount2 y := by
  classical
  have hsub : (fun w => chartPlaceLogWeight P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show chartPlaceLogWeight P y w = 0
    unfold chartPlaceLogWeight
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, hWitness, _⟩ => hn ⟨v, hWitness.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hFinrankMulDiv : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, hFinrankMulDiv]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : importedCharts.IsBadFinitePlace P y v
  · have h' : ∃ v', (Sum.inr v : IndexSet F) = .inr v' ∧ importedCharts.IsBadFinitePlace P y v' := ⟨v, rfl, h⟩
    unfold chartPlaceLogWeight
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : IndexSet F) = .inr v' ∧ importedCharts.IsBadFinitePlace P y v' := by
      rintro ⟨v', hWitness, h''⟩
      cases hWitness
      exact h h''
    unfold chartPlaceLogWeight
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem finite_support_local_term (hC : importedCharts.TruncatedCountProperties) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => chartPlaceLogWeight P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show chartPlaceLogWeight P y w = 0
    unfold chartPlaceLogWeight
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, hWitness, hm⟩ => hn ⟨v, hm, hWitness.symm⟩)

omit [NumberField F] in
theorem exists_chart_poly_ne_zero {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) {z : RationalPoint2 P.K F}
    (hz : ContainsAlgebraicElementsOfSize (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.lowerTail g).le.trans (hG.lowerTail (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (AtlasInequalityTransfer.alg_of_size_mono2 hg (hP.2.2.1 b))
  have hq : QuotOfSize2 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : AlgOfSize2 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (AtlasInequalityTransfer.val_inv_of_alg_of_size_ne_zero hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(LiftedPairHeightBounds.aeval_mem_and_val_eq5 z P.x hx (P.g j)).2] at this

end GlobalHeightSum

namespace GlobalHeightSum

theorem basic_companion {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_growth g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.add_le_iterate 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.val_prod_le_add a1 a2
  have hGLeIter2 : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have hLeIter2 : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  have hIterSuccLe : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have hFactLeIter5 : (G (G^[3] g)).factorial ≤ G^[5] g := hG.factorial_le_growth hIterSuccLe
  have hTwoLeIter5 : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have hTwoFactLeIter6 : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.val_prod_le_add hTwoLeIter5 hFactLeIter5
  have hOneLeIter6 : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.le_growth_iterate 3 g, hL.le hIterSuccLe (by norm_num), hG.val_prod_le_add a3 hGLeIter2, hL.le (hG.val_prod_le_add a3 hLeIter2) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.val_add_le hTwoFactLeIter6 hOneLeIter6) (by norm_num)⟩

end GlobalHeightSum

open GlobalHeightSum in
theorem global_height_sum : GlobalHeightSum := by
  intro hPL hC G G' hL hS hPIn hNormLe e err hFAux g P T m k N f hPartitionAux hD hf hRatMulZero F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, hGLeG1, hc1, hTwoSuccMulLeGPrime, hgGrowth, hGGLe, hfac⟩ := basic_companion hL g
  generalize G^[3] g = g₁ at hg1 hGLeG1 hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have hBelowGPrime : ∀ {l : ℕ}, l ≤ G' g → ContainsAlgebraicElementsOfSize l (P.x ∘ T) z := fun hl =>
    AtlasInequalityTransfer.containsBoundedElements_anti (hl.trans (Nat.le_add_left _ _)) hz
  have hFormsBoundedLift : FormsBounded2 g₁ P T m k f :=
    ⟨LiftedPairHeightBounds.pair_bounded_mono hg1 hPartitionAux.1, hPartitionAux.2.1.trans hg1, fun i => LiftedPairHeightBounds.quot_of_size_mono hg1 (hPartitionAux.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : IndexSet F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : IndexSet F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : IndexSet F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : IndexSet F → ℝ := fun w => chartPlaceLogWeight P (z.val ∘ P.x) w
  set B : IndexSet F → ℝ := fun w => Real.log (w.bound (factorialPNat (G g₁)))
  have hloc : ∀ w : IndexSet F, ∃ u, IsFrame2 (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => hNormLe g₁ P T m k N f hFormsBoundedLift hD hf hRatMulZero F z w (hBelowGPrime hGLeG1)
  obtain ⟨-, hPLocal⟩ := hPIn g P T m k N f hPartitionAux hD
  obtain ⟨hcf, hcs⟩ := hPLocal F z (hBelowGPrime hgGrowth)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have hA1Sum : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := finsum_log_sup_norm_eq_logHeight hPL (z.val ∘ f)
  have hA2Sum : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := finsum_log_sup_norm_eq_logHeight hPL (z.val ∘ P.x)
  have hMtFinite : mt.support.Finite := finite_support_local_term hC P _ (exists_chart_poly_ne_zero hG hS hPartitionAux.1 (hBelowGPrime hGGLe))
  have hMtSum : ∑ᶠ w, mt w = finrank ℚ F * P.truncCount2 (z.val ∘ P.x) := finsum_local_term_eq_degree_mul hC P _
  have hBf : B.support.Finite := finite_support_log_bound hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine AtlasInequalityTransfer.log_height_nonneg_of_coord_one hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have hSFinite : S.Finite := (((hA1Sum.1.union hA2Sum.1).union hcf).union hMtFinite).union hBf
  have hOutsideZero : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ hSFinite.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← finsum_eq_sum_of_support_subset2 hSFinite fun w hw => (hOutsideZero w hw).1]
    exact hA1Sum.2
  have e2 : ∑ w ∈ hSFinite.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← finsum_eq_sum_of_support_subset2 hSFinite fun w hw => (hOutsideZero w hw).2.1]
    exact hA2Sum.2
  have hCSumLe : ∑ w ∈ hSFinite.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← finsum_eq_sum_of_support_subset2 hSFinite fun w hw => (hOutsideZero w hw).2.2.1]
    exact hcs'
  have hMtSumEq : ∑ w ∈ hSFinite.toFinset, mt w = finrank ℚ F * P.truncCount2 (z.val ∘ P.x) := by
    rw [← finsum_eq_sum_of_support_subset2 hSFinite fun w hw => (hOutsideZero w hw).2.2.2.1]
    exact hMtSum
  have hBSumEq : ∑ w ∈ hSFinite.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← finsum_eq_sum_of_support_subset2 hSFinite fun w hw => (hOutsideZero w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.lowerTail g).trans_le hgGrowth
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hInvLeOne : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set heightF := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set truncHeight := P.truncCount2 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have hCSumDivLe : (∑ w ∈ hSFinite.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ hSFinite.toFinset, c w ≤ G g * (d + X) := hCSumLe
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have hAXLe : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have hXDivMul : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | hmPos
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ hSFinite.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ hSFinite.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, hBSumEq] at hsum
    have hLogFactLe : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have hFactorialBound2 : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have hMulBound22 : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans hInvLeOne) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left hFactorialBound2 hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : heightF ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc heightF ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [hXDivMul]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hmPos
    have hM : (0 : ℝ) < m := by linarith
    rcases hFAux (G' g) P T (LiftedPairHeightBounds.pair_bounded_mono ((hG.lowerTail g).le.trans hgGrowth) hPartitionAux.1) hD F z
      (AtlasInequalityTransfer.containsBoundedElements_anti (Nat.le_add_right _ _) hz) with hex | hAlt3
    · exact Or.inl hex
    right
    set ℓ : IndexSet F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with hLinear9
    have hEllZeroOutside : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hOutsideZero w hw
      simp only [hLinear9, h1, h2, h3, h4]
      ring
    have hEllFinite : ℓ.support.Finite := hSFinite.subset fun w hw => by
      by_contra hn
      exact hw (hEllZeroOutside w hn)
    have hbound : ∀ w : IndexSet F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize2 (G' g) (P.x ∘ T) (u i)) ∧
        P.logJacobian2 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) +
          Real.log (w.bound (factorialPNat (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, huTendsto⟩, hw⟩ := hloc w
      refine ⟨u, fun i => AtlasInequalityTransfer.alg_of_size_mono2 hGLeG1 (hu i), huTendsto, ?_⟩
      have hB1 : 1 ≤ w.bound (factorialPNat (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have hBLeLog : B w ≤ Real.log (w.bound (factorialPNat (G' g))) :=
        Real.log_le_log (by linarith) (AtlasInequalityTransfer.factorial_bound_mono hPL w hGLeG1)
      have hLogLeMul : Real.log (w.bound (factorialPNat (G' g))) ≤ Real.log (w.bound (factorialPNat (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans hBLeLog) hM1
      simp only [hLinear9]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hAlt3 ℓ hEllFinite hbound
    rw [finsum_eq_sum_of_support_subset2 hSFinite hEllZeroOutside] at hl
    have hsplit : ∑ w ∈ hSFinite.toFinset, ℓ w =
        (heightF - k * X - (∑ w ∈ hSFinite.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * truncHeight := by
      rw [← e1, ← e2, ← hMtSumEq]
      simp only [hLinear9, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have hDiffLe : heightF - k * X - (∑ w ∈ hSFinite.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * truncHeight + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hTwoSuccMulLeGPrime
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := hPartitionAux.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have hMXLe : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have hRearrange : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have hMulBound22 : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans hInvLeOne).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have hHalfSum : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : heightF ≤ m * truncHeight * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have hMEDivMul : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc heightF ≤ m * truncHeight * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * truncHeight * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [hXDivMul, hMEDivMul]
      _ = _ := by ring

end ArithmeticCore.ProofSteps
