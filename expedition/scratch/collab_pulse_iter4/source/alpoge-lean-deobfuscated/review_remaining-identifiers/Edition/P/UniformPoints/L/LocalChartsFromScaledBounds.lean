/- Reading edition
Constructs finite chart data inside valuation subrings, extends the data by adjoining
suitable elements, and combines these results to obtain local charts from scaled bounds.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.C.ChartsForSimpleTranscendentalExtensions
import P.UniformPoints.S.SupportedSubalgebraAndDerivativeBounds
import P.UniformPoints.V.ValuationEstimatesForLocalFrames
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ScaledLocalCharts.C
open IntermediateField Set Filter
open UniformBounds2 (TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension)
open UniformPoints2.W (hGrowthLe2 IntegralOverPlaces HasAdaptedValuationBasis)
open BoundContext (Over)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open DerivationHeights.Val (Top)
open UniformPoints2.ValuationBoundAssembly.W (supportedSubalgebra adjoin_supported_subalgebra_eq_top supported_on_of_mem over_of_adapted_basis)
open UniformPoints2.TranscendenceHeights.W (isAlgebraic_adjoin_of_isTranscendenceBasis)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem local_approximation_data_construction (hUniformApproxBound : UniformPoints2.W.UniformApproximationBound) (hTransDeriv : TranscendenceBasisWithDualDerivations h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ hGrowthLe2 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := hUniformApproxBound
  obtain ⟨y, θ, tb, e⟩ := exists_transcendence_basis_and_generator hTransDeriv
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => eventually_exists_scaled_height_bound tb τ)).exists
  obtain ⟨Ξ, -, -, hXi⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := hXi O o
  exact ⟨A, β, _, m, UniformPoints2.EffectiveAlgebraicCharts.W.local_approximation_data_reindex c (Fintype.equivFin σ)⟩

theorem ext (hSupportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (fg : FinitelyGeneratedExtension k K) (homogeneousData : TranscendenceBasisWithDualDerivations h D) {T : Set K} {A : Finset K} {β x : K} (c : hGrowthLe2 k T A β h)
    (hx : (∀ i a, IntegralOverPlaces k A a → IntegralOverPlaces k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), IntegralOverPlaces k A r ∧ h i * D i x = r * x ^ e) : hGrowthLe2 k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.shiftDerivation
  obtain rfl : D = D' := (hDualDerivations k K fg σ h homogeneousData.tb).1.unique homogeneousData f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have hMemInsert : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, hMemInsert⟩, fun O o m => c.unit O o (up m), D, homogeneousData, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => hSupportFromAdaptedValuations k K fg σ h D homogeneousData _ (isAlgebraic_adjoin_of_isTranscendenceBasis homogeneousData.tb hMemInsert) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => over_of_adapted_basis d.1
  refine (hValuationCancellation k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (supportedSubalgebra k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id supported_on_of_mem))
    (top_le_iff.1 ((adjoin_supported_subalgebra_eq_top homogeneousData.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (derivation_mem_adjoin_of_generators2 _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem local_charts_of_scaled_bounds (uniform_flag_bound_of_step : UniformPoints2.W.UniformApproximationBound) (hSupportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) (hScaledBound18 : UniformBounds2.LocalJacobianFactorization) (hLocalCharts2 : UniformPoints2.chartWronskianProperties) (hLocalJacobianData : UniformBounds2.localJacobianBoundProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (d2 : UniformBounds2.adaptedBasisProperties) : UniformPoints2.C.LocalChartsOfScaledBounds := by
  intro F K _ _ _ _ fg σ _ _ z D homogeneousData ι κ _ _ Θ b f m m0 hThetaNeZero H O o
  refine or_iff_not_imp_left.2 fun hNotSub => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 hNotSub
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have hfjNe : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), map_log_jacobian_det D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (map_log_jacobian_det D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, hTbNeZero, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := exists_pow_mul_and_div_mem t (ne_zero_of_logJacobian_ne_zero3 hTbNeZero)
    refine ⟨ε, l, h, B, hTbNeZero, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => div_pow_mem_of_valuation_le hfjNe ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := exists_transcendence_basis_and_generator homogeneousData
  obtain ⟨a, ta⟩ := DerivationHeights.Val.exists_top tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, hOSpec⟩ := ta.exists_coarsening_top
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, hyNotMem⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, hbT⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => hyNotMem (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨hfjNe, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, hA, c⟩ := local_approximation_data_construction uniform_flag_bound_of_step homogeneousData T t0 o
  obtain ⟨D', f', -⟩ := c.shiftDerivation
  have hTbNeZero := ((hDualDerivations F K fg σ h f'.tb).2 z D homogeneousData).1
  have C := supported_log_derivative_bounds F K fg σ h D' f' T
  have P : ∀ A, hGrowthLe2 F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, HasAdaptedValuationBasis F σ A U → f j * Θ ^ m / (map_log_jacobian_det D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (map_log_jacobian_det D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have hOverValuation := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U hOverValuation j ((inv_mem_iff_one_le_valuation hfjNe).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat hTbNeZero (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((hLocalCharts2 F K fg σ z D homogeneousData U h hOverValuation.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (hbT i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U hOverValuation.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := exists_uniformizer_jacobian_quotient_bound fg homogeneousData hLocalJacobianData hDualDerivations d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨div_mem_of_scaled_valuation_le_pow un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, hGrowthLe2 F (T : Set K) A β h → (f j)⁻¹ ∈ A → IntegralOverPlaces F A (f j * Θ ^ m / (map_log_jacobian_det D h / ∏ a, h a) ^ m) := fun A c q =>
    hSupportFromAdaptedValuations F K fg σ z D homogeneousData A (isAlgebraic_adjoin_of_isTranscendenceBasis f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext hSupportFromAdaptedValuations hValuationCancellation hDualDerivations fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (supportedSubalgebra F A).neg_mem ((C A β c).1 i _ t2), (mul_derivation_inv_eq _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(inv_mem_iff_one_le_valuation hfjNe).2 v1.le, hA⟩
  have hInvMem := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 hInvMem
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, hTbNeZero, hOSpec _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 hInvMem O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have hNe := mul_ne_zero hfjNe (pow_ne_zero m hThetaNeZero)
  have l : O₁.valuation (f j * Θ ^ m / (map_log_jacobian_det D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have hDivNe := div_ne_zero hNe (pow_ne_zero m (div_ne_zero hTbNeZero (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => ne_zero_of_logJacobian_ne_zero3 hTbNeZero a)))
    have c2 := ext hSupportFromAdaptedValuations hValuationCancellation hDualDerivations fg f' c1 fun d i => ⟨_, 2, (supportedSubalgebra F A).neg_mem (d i _ (G A c1 hInvMem)), (mul_derivation_inv_eq _ _ _).1⟩
    have hSubset : ∀ S : Finset K, ↑S ⊆ range b → hGrowthLe2 F (T : Set K) (S ∪ insert (f j * Θ ^ m / (map_log_jacobian_det D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext hSupportFromAdaptedValuations hValuationCancellation hDualDerivations fg f' (ih s) fun _ a => (hbT i).elim (fun e => ⟨0, 0, (supportedSubalgebra F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have hRange := hSubset _ (finite_range b).coe_toFinset.le
    have hUnionMem := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(inv_mem_iff_one_le_valuation hDivNe).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (inv_mem_iff_one_le_valuation c.mem.2.1).1 (hSupportFromAdaptedValuations F K fg σ z D homogeneousData _ (isAlgebraic_adjoin_of_isTranscendenceBasis f'.tb hRange.mem.2.2) β⁻¹ (fun U pa => (inv_mem_iff_one_le_valuation c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ hRange (Finset.mem_union_right _ (Finset.mem_insert_of_mem hInvMem)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((inv_mem_iff_one_le_valuation hDivNe).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ hUnionMem)
    exact hyNotMem ((O₁.valuation_le_one_iff _).1 (hRange.unit O₁ o₁ hUnionMem (((O₁.valuation_le_one_iff _).2 (hUnionMem _ hRange.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, hTbNeZero, t, e⟩ := exists_scaled_jacobian_chart_of_strict_bound fg homogeneousData hScaledBound18 o le hOSpec m0 hNe (fun hOverValuation => (H O₁ hOverValuation j ((inv_mem_iff_one_le_valuation hfjNe).1 (le (m1 _ hInvMem)))).2 r) hTbNeZero l
  exact ⟨ε, ε, h, hTbNeZero, t, .inl rfl, e⟩
end UniformPoints2.ScaledLocalCharts.C
