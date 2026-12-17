/- Reading edition
Extends chart data across a simple transcendental field extension using the generator or
its inverse and proves compatibility with reindexing and valuation restriction.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.V.ValuationUnitsAndChartDerivations
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.EffectiveAlgebraicCharts.W
open Set IntermediateField UniformBounds2 UniformPoints2.W
open BoundContext (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem local_approximation_data_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : hGrowthLe2 k T A β h) (ε : τ ≃ σ) :
    hGrowthLe2 k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.shiftDerivation.elim fun D d => ⟨D ∘ ε, homogeneous_coefficients_reindex2 d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem over_comap_algebra_map {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem local_approximation_data_construction (supportFromAdaptedValuations : SupportFromAdaptedValuations) (hValuationCancellation : ValuationCancellation) (supported_log_derivative_bounds : LocalApproximationEstimates) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (slotDegree : Transcendental F w) (top : adjoin F {w} = ⊤) (huEq6 : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (congr3 : hGrowthLe2 k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    hGrowthLe2 k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have hwNe : w ≠ 0 := fun e => slotDegree (e ▸ isAlgebraic_zero)
  have huTrans2 : Transcendental F u := by
    rcases huEq6 with rfl | rfl
    exacts [slotDegree, fun a => slotDegree (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => huTrans2 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have hBetaNe : algebraMap F K β ≠ 0 := (map_ne_zero _).2 congr3.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have hCoeffMem : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have hRecipMem : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have hElimMem : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact hCoeffMem _ (congr3.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, IntegralOverPlaces k A c → IntegralOverPlaces k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (over_comap_algebra_map o) fun b q => m _ (hCoeffMem b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero hBetaNe hwNe, hElimMem⟩, fun O o m b => ?_, ?_⟩
  · have hValOne : O.valuation w = 1 := valuation_eq_one_of_mul_eq_one2 (m _ m1) (m _ (hCoeffMem _ congr3.mem.1)) (by rw [mul_comm]; exact b)
    have hValUnit : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (flattenMatrix _).1
      (congr3.unit (O.comap (algebraMap F K)) (over_comap_algebra_map o) (fun c q => m _ (hCoeffMem c q)) ((flattenMatrix _).2 (valuation_eq_one_of_mul_eq_one2 (m _ (hCoeffMem _ congr3.mem.1)) (m _ m1) b)) τ p)
    have huValOne : O.valuation u = 1 := by
      rcases huEq6 with e | e
      · rw [e, hValOne]
      · rw [e, map_inv₀, hValOne, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact hValUnit τ (.inl p)
    · have hcMem : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (valuation_eq_one_iff_mem_and_inv.1 (hValUnit c (.inl (hS c p z)))).2.1
      exact valuation_eq_one_of_mul_eq_one2 (sub_mem (valuation_eq_one_iff_mem_and_inv.1 huValOne).2.1 hcMem) (m _ (hRecipMem c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact huValOne)
    · exact hValUnit _ (.inr ⟨i, rfl⟩)
    · exact hValOne
  obtain ⟨D, hDSpec, hD⟩ := congr3.shiftDerivation
  have fg : FinitelyGeneratedExtension k K := FinitelyGeneratedExtension.trans hDSpec.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', hDPrime, -⟩ := (hDualDerivations k K fg _ _ (isTranscendenceBasis_sum_elim hDSpec.tb (singleton_transcendence_basis slotDegree top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, IntegralOverPlaces k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, IntegralOverPlaces k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have hRecipAdj : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have hSubAdj : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β congr3.mem.1) r1, r2 c fun _ _ m => m c q, hRecipAdj b q]
  have hAdjoinTop : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := eq_top_of_base_and_generator_mem top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den hDSpec.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (congr3.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (IntegralOverPlaces k A c → IntegralOverPlaces k A c') ∧ (c = β ∨ c ∈ T → IntegralOverPlaces k A (c' / c))) →
      IntegralOverPlaces k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, IntegralOverPlaces k A' a → IntegralOverPlaces k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => supportFromAdaptedValuations k K fg _ _ D' hDPrime A' (is_algebraic_adjoin_mono (range_subset_iff.2 hElimMem) hDPrime.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self hwNe]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => over_of_adapted_coordinates q.1
    obtain ⟨e, he⟩ := hErrorLe δ hwNe huEq6 p1
    refine (hValuationCancellation k K fg _ A' O δ pa).1 (Algebra.adjoin k s) hSubAdj hAdjoinTop (fun x m => ⟨sub2 o (fun y hyMem56 => ?_) m, derivation_mem_adjoin_of_generators2 δ (fun y hyMem56 => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 hyMem56 with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (hRecipMem b q)]
    rcases (hs y).1 hyMem56 with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, hDeltaEq⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [derivation_div_self_sub δ (ub b) he hDeltaEq]
    exact mul_mem (mul_mem (hRecipAdj b q) (sub_mem (hRecipAdj b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', hDPrime, fun i => ?_⟩
  have du := hDPrime.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((hDSpec.base_proof hDPrime c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (supported_log_derivative_bounds k F hDSpec.fg _ h D hDSpec T A β congr3).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((hDSpec.base_proof hDPrime c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem approximable_family_of_transcendental_generator (hSq : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.W.ApproximableFamilyRationalExtension := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS hTSpec j G O o
  obtain ⟨A, β, h, hBetaSpec10, hBetaSpec, congr3⟩ := hTSpec (O.comap (algebraMap F K)) (over_comap_algebra_map o)
  obtain ⟨a₀, m₀, hMinVal⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have huSubEq : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have huTrans2 : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have huMem : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, hwMem, huEq6, hwRatio⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, huMem, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, huMem, (one_div u).symm⟩
  have slotDegree : Transcendental F w := fun a => huTrans2 (by
    rcases huEq6 with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases huEq6 with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := local_approximation_data_reindex (local_approximation_data_construction hSq hValuationCancellation supported_log_derivative_bounds hDualDerivations slotDegree top' huEq6 (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) congr3 hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext huSubEq] at c
  obtain ⟨p, hpMem, q, hqMem, e⟩ := hwRatio
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, hpMem, q, hqMem, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (hBetaSpec10 congr3.mem.1), p, hpMem, q, hqMem, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (hBetaSpec10 r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, huMem, _, .inr (.inl ⟨a, r, (huSubEq a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact hwMem
    · exact mul_mem (hBetaSpec β congr3.mem.1) hwMem
    · exact hBetaSpec x r
    · beta_reduce
      rw [huSubEq, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (hMinVal a r) zero_le

end UniformPoints2.EffectiveAlgebraicCharts.W
