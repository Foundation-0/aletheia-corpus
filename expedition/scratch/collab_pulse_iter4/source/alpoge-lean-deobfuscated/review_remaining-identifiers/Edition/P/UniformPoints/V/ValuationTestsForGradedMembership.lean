/- Reading edition
Combines finite approximation families and local differential estimates to construct
valuation tests sufficient for graded membership, with finitely many zero-weight
exceptions.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.S.SupportedSubalgebraAndDerivativeBounds
import P.UniformPoints.S.SubsetProductValuationCharts
import P.UniformPoints.U.UniformOrdersForFiniteCoordinateSets
set_option autoImplicit false

namespace UniformPoints2.Primary.C
open UniformBounds2 Set IntermediateField Filter
open UniformPoints2.TranscendenceHeights.W (scaled_power_mem_of_valuation_le_pow scaled_det_valuation_le)
open UniformPoints2.P (ConductorBoundAfterTwist HasOrderRatioCoordinates)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem uniform_flag_bound_of_step (hUniformApprox : UniformPoints2.W.UniformApproximationBound) (level2 : UniformBounds2.uniformGeneralTypeBound) (hDualBasis : TranscendenceBasisWithDualDerivations z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, UniformPoints2.W.ApproximableFamily k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := hUniformApprox
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := homogeneous_coefficients_reindex hDualBasis e.symm
  obtain ⟨θ, top⟩ := exists_adjoin_insert_eq_top f
  have hEventually : ∀ τ, ∀ᶠ s in atTop, UniformPoints2.W.Db k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := level2 k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (one_le_height7 _ O) le)⟩
  obtain ⟨s, ⟨hCardLe, hFinrankLe⟩, hEval, hThetaBound, hTBound⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((hEventually θ).and ((eventually_all_finset T).2 fun τ _ => hEventually τ)))).exists
  obtain ⟨Ξ, -, -, hXi14⟩ := al s _ k K (z ∘ e.symm) θ T ⟨hCardLe, f.tb, top, hFinrankLe, hEval, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [hThetaBound, hTBound τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, hSpec3⟩, u, dualDerivs, hTrans18, d⟩ := hXi14 O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => hSpec3 _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), dualDerivs ∘ e, homogeneous_coefficients_reindex hTrans18 e, fun i => d _⟩

theorem jacobian_ratio_bounds_of_local_approximation (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (coordBounds : UniformBounds2.localJacobianBoundProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hHomog39 : TranscendenceBasisWithDualDerivations z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (hLocalSpec : UniformPoints2.W.hGrowthLe2 k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : UniformPoints2.W.HasAdaptedValuationBasis k σ A' O) {π g : K} (un : IsValuationUniformizer O π) {m : ℕ} :
    (O.valuation β = 1 → HasLogJacobianValuationBound D O m g 1 → g * ((∏ j, h j) / map_log_jacobian_det D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, HasLogJacobianValuationBound D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / map_log_jacobian_det D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨hCover69, hTrans18, hSpec⟩ := hLocalSpec.shiftDerivation
  obtain ⟨hSupplement, hBound⟩ := (hDualDerivations k K hHomog39.fg σ h hTrans18.tb).2 z D hHomog39
  have st := fun i => hValuationCancellation k K hHomog39.fg σ A' O (h i • hCover69 i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨hBasis35, -, -, hSpec2, -⟩ := hAdaptedBasisProps k K hHomog39.fg σ O u i du
  obtain ⟨R, r1, r2, hRSpec⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • hCover69 i) a ∈ R := by
    have l : ∀ a, UniformPoints2.W.IntegralOverPlaces k A a → a ∈ Algebra.adjoin k ({a | UniformPoints2.W.IntegralOverPlaces k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | UniformPoints2.W.IntegralOverPlaces k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((ValuationBoundAssembly.W.adjoin_supported_subalgebra_eq_top hTrans18.tb hLocalSpec.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O hBasis35.2 fun b q => a1 b (s1' q), l _ ((hSpec i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((hSpec i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • hCover69 i) a) a0]
      exact mul_mem (l _ ((supported_log_derivative_bounds k K hHomog39.fg σ h hCover69 hTrans18 T A β hLocalSpec).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨hBasis35.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b haMem23 hbMem p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem haMem23 q.2) (mul_mem hbMem p.2)⟩
  refine ⟨fun _ ⟨w, hWMem, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [hBound hCover69 hTrans18 w] at hw
    have := scaled_power_mem_of_valuation_le_pow (N := 1) hSupplement one_ne_zero hw (scaled_det_valuation_le O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (hRSpec a) _ trivial (hWMem b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((coordBounds k K hHomog39.fg σ z D hHomog39 O hBasis35).2.1 _ i m _ 1 (hSpec2 π un) (by rwa [Function.update_self])).1 a
    rw [hBound hCover69 hTrans18] at hw
    exact valuation_mul_le_pow_of_div_mem l un.1 (scaled_power_mem_of_valuation_le_pow hSupplement un.1 hw ((scaled_det_valuation_le O _ h _ i (hAdaptedBasisProps k K hHomog39.fg σ O _ i (hSpec2 π un)).2.1 fun a b => (st a).2 β hLocalSpec.mem.2.1 e
      (fun c q => (hRSpec a _ (hRSpec a c (r1 c q)).2).1) ((hSpec a).1 O hBasis35.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem exists_graded_membership_tests (hCounting2 : UniformPoints2.W.UniformApproximationBound) (hSupportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) (assemble_local_valuation_statement : UniformPoints2.P.LocalActivityOrderCriterion) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hInput69 : UniformBounds2.LocalSeparationAndMonogenicity) (coordBounds : UniformBounds2.localJacobianBoundProperties) (level2 : UniformBounds2.uniformGeneralTypeBound) :
    UniformPoints2.C.SufficientValuationTests := by
  intro k K _ _ _ _ fg σ _ _ z D hHomog39 ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have hMuZero : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, hXi14⟩ := uniform_flag_bound_of_step hCounting2 level2 hHomog39 ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, hNSpec, hN⟩ := pow_bound_le_counting_bound (σ := σ) hDualDerivations hAdaptedBasisProps hInput69 fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, hWFinite, hWContains, hWQuot⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := GradedDimensionBounds.W.prods2 (Subtype.val : hWFinite.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), IsValuationAdaptedBasis k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, hWFinite.mem_toFinset.2 (q j n)⟩, rfl⟩ ((hAdaptedBasisProps k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => finite_coord_valuations_below_one (σ := σ) hDualDerivations hAdaptedBasisProps hInput69 fg hWFinite (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O hBasis35 π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, hSubset, basePoint, congr3⟩ := hXi14 O hBasis35.2
  replace hSubset := Finset.coe_subset.1 hSubset
  obtain ⟨hBetaMem, hBetaSpec, hA⟩ := congr3.mem
  obtain ⟨hCover69, hTrans18, -⟩ := congr3.shiftDerivation
  have h0 : ∀ j, h j ≠ 0 := hTrans18.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', UniformPoints2.W.HasAdaptedValuationBasis k σ A' O' → ∃ π', IsValuationUniformizer O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / map_log_jacobian_det D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / map_log_jacobian_det D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have hLoc := fun π' u => jacobian_ratio_bounds_of_local_approximation hValuationCancellation supported_log_derivative_bounds hAdaptedBasisProps coordBounds hDualDerivations hHomog39 congr3 s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, hPa⟩ := pa
    have hSubsetUnion2 := fun j n => Finset.union_subset_union hSubset (Finset.Subset.refl B) (s2' (hPa j n))
    obtain ⟨relativeDimension, -, ⟨π', hUniformizer10⟩, -⟩ := hAdaptedBasisProps k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => hWContains _ (hSubsetUnion2 j n)⟩ π' hUniformizer10
    refine ⟨π', hUniformizer10, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (hSubset q))) a0 O' u i π' du hSubsetUnion2 hUniformizer10,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' hBetaMem))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (hLoc π' hUniformizer10).2 e _ (GrowthAndSpan.P.ceil_div_le_self _ _) am⟩⟩
    have hUnit := congr3.unit O' relativeDimension.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' relativeDimension fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (hUnit t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => hUnit _ (.inr ⟨j, rfl⟩), (hLoc π' hUniformizer10).1 e am⟩
  obtain ⟨l1, hL1Spec⟩ := assemble_local_valuation_statement k K fg σ z D hHomog39 μ O h hCover69 m g 1 hBasis35 hTrans18 (fun j => basePoint _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 hL1Spec
  generalize g * ((∏ j, h j) / map_log_jacobian_det D h) ^ m = G at loc l1 hL1Spec
  have hGMem : G ∈ O := hSupportFromAdaptedValuations k K fg σ z D hHomog39 A (TranscendenceHeights.W.isAlgebraic_adjoin_of_isTranscendenceBasis hTrans18.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O hBasis35.2 basePoint
  refine (Classical.em (HasOrderRatioCoordinates k O h)).elim (fun lp => ?_) fun n => l1 n hGMem π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun hAllMem => ?_) fun n => (hL1Spec lp).2.2 ⟨hGMem, fun _ => by rw [hMuZero O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have hQuotMem : ∀ O', UniformPoints2.W.HasAdaptedValuationBasis k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', hUniformizer10, hQMem, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [TranscendenceHeights.W.div_mem_iff_valuation_le_of_ne_zero (pow_ne_zero m hBetaSpec), TranscendenceHeights.W.div_mem_iff_valuation_le_of_ne_zero (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le hUniformizer10.2.1.le (netParams mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (hQMem β hBetaMem hBetaSpec) m))), fun j => (pow_le_pow_left₀ zero_le (hUniformizer10.2.2 β e) N).trans (hQMem _ (hA j) (h0 j))⟩
  have I := fun a q => hSupportFromAdaptedValuations k K fg σ z D hHomog39 (A ∪ B) (TranscendenceHeights.W.isAlgebraic_adjoin_of_isTranscendenceBasis hTrans18.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O hBasis35.2 fun c q =>
    (Finset.mem_union.1 q).elim (basePoint c) fun q => ((hB c).1 q).elim fun i e => e ▸ hAllMem i
  have hBetaWeight := (TranscendenceHeights.W.div_mem_iff_valuation_le_of_ne_zero (pow_ne_zero m hBetaSpec)).1 (I _ fun O' pa => (hQuotMem O' pa).1)
  have hHWeight := fun j => (TranscendenceHeights.W.div_mem_iff_valuation_le_of_ne_zero (h0 j)).1 (I _ fun O' pa => (hQuotMem O' pa).2 j)
  simp only [map_pow] at hBetaWeight hHWeight
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (hL1Spec lp).2.2 ⟨hGMem, fun hIdx => (GrowthAndSpan.P.ceil_div_le_self _ _).trans ((order_sup_bounds_of_valuation hBasis35.1 un hGMem hIdx m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero hNSpec ((m1 O hAllMem).1.trans_le (m1 O hAllMem).2).ne') zero_le ?_))⟩ π un
    exact hBetaWeight.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, hY, -, r⟩ := lp
  have ol := fun j => (order_sup_bounds_of_valuation hBasis35.1 un (basePoint _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (hHWeight j)))
  exact H O ⟨y, i, hY, fun j n => Set.mem_of_eq_of_mem (r j n) (hWQuot _ (hSubset (hA j)) _ (hSubset (hA i)) _ (ol i) _ (ol j))⟩ π un

end UniformPoints2.Primary.C
