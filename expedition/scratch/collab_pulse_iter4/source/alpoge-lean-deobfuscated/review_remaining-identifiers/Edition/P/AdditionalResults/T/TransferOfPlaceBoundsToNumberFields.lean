/- Reading edition
Assuming a number-field approximation hypothesis, transfers places near chosen constants
to finite places of specializations with mass bounds, and combines this with the canonical
degree formula to show the canonical degree is nonnegative.
-/

import P.AdditionalResults.U.UltrafilterSpecializationsToNumberFields
import P.AdditionalResults.D.DerivationsAndCanonicalDegree
import P.AdditionalResults.S.SpecializationAtFinitePlaces

namespace ArithmeticBackground
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra Qbar Φ] [OneVariableFunctionField Qbar Φ]

theorem UltrafilterSpecialization2.transfer (hL : finitePlaceApproximationBound) (σ : UltrafilterSpecialization2 U Φ) {t : Φ} (ht : Transcendental Qbar t) (C : Finset Qbar)
    (S S₀ : Finset (IndexSet Qbar Φ)) (hS : ∀ v : IndexSet Qbar Φ, ∀ c ∈ C, v.OrderGE (t - algebraMap Qbar Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : IndexSet Qbar Φ, v.OrderGE t 0 → v.OrderGE g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield Qbar) [NumberField K], (∀ g ∈ G', g ∈ σ.eventualPreimage K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / indexWeight Qbar t - ε) * logHeight₁ (σ.valInSubfield K n t) ≤ mass2 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.OrderGE g M → w (σ.valInSubfield K n g) ≤ (norm2 w)⁻¹ ^ M := by
  classical
  have hNonzero : ∀ c, t - algebraMap Qbar Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_iff_ne_algebra_map.1 ht c)
  have hfin : ∀ (v : IndexSet Qbar Φ) c, v.OrderGE (t - algebraMap Qbar Φ c) 1 → v.OrderGE t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.ordGe_zero_algebraMap c)
  obtain ⟨c₀, haux⟩ := FinitePlaceSpecialization.exists_regular_vanishing_with_height_bound (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have hMPos : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, hASpec, hG1Spec, hA⟩ := haux (S₀.filter fun v => v.OrderGE t 0) M fun v hWitness => (Finset.mem_filter.1 hWitness).2
  obtain ⟨G₂, hG₂⟩ := FinitePlaceSpecialization.eventually_at_places_forall_finite fun c : C => (FinitePlaceSpecialization.exists_place_with_order_bounds (σ := σ) ht (hNonzero c) ((S ∪ S₀).filter fun v => v.OrderGE t 0)
    (fun v hWitness => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 hWitness), hfin v c hWitness⟩)
    (fun v hWitness => (Finset.mem_filter.1 hWitness).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨hASpec, hG⟩)).and4
    (FinitePlaceSpecialization.aeval_eq_of_int_polynomial_relation ![t, algebraMap Qbar Φ c, t - algebraMap Qbar Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap Qbar Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have hKt := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.algebraMap_mem_eventual_iff.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (toSubfieldOrZero K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : Qbar => FinitePlaceSpecialization.finite_place_le_one_outside_finset (toSubfieldOrZero K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← toSubfield_coe_of_mem (hKC c hc), ← toSubfield_coe_of_mem (hKC c' hc'), e]] at h3
  have hEvent := σ.tendsto_height_specialization ht K hKt
  filter_upwards [h1, h2, eventually_all.2 fun c : C => FinitePlaceSpecialization.eventually_val_in_subfield_algebra_map σ K c,
    eventually_all.2 fun c : C => hEvent.eventually_gt_atTop (logHeight₁ (toSubfieldOrZero K c)),
    hEvent.eventually_ge_atTop ((c₂ + mass2 (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 hCoeff19 hNotEq2 hRelBound
  obtain ⟨T, hT, hT'⟩ := h3 (σ.valInSubfield K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (hNotEq2 ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.OrderGE g M → w (σ.valInSubfield K n g) ≤ (norm2 w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := mass_le_sum_of_cover Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.valInSubfield K n A) ≤ (norm2 w)⁻¹ ^ M]
    ![mass2 T', mass2 (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.valInSubfield K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.valInSubfield K n t) ≤ 1 := by
        have := w.add_le (σ.valInSubfield K n t - toSubfieldOrZero K c) (toSubfieldOrZero K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨hExists, hSubEq⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have hMapSub : σ.valInSubfield K n (t - algebraMap Qbar Φ c) = σ.valInSubfield K n t - σ.valInSubfield K n (algebraMap Qbar Φ c) := by simpa using hSubEq
      obtain ⟨v, hWitness, hvSpec⟩ := hExists (by rwa [hMapSub, hCoeff19 ⟨c, hc⟩])
      obtain ⟨hv1, hvDom⟩ := Finset.mem_filter.1 hWitness
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => hvSpec g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, hvSpec A (Finset.mem_insert_self _ _) M (hG1Spec v (Finset.mem_filter.2 ⟨h, hvDom⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [mass_mono hp, mass_mono hp, (le_div_iff₀' hMPos).2 (mul_mass_le_scalar_log_height e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.valInSubfield K n t)
  have hCardDiv : ((S₀.filter fun v => v.OrderGE t 0).card : ℝ) / indexWeight Qbar t ≤ S₀.card / indexWeight Qbar t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have hHeightBound : logHeight₁ (σ.valInSubfield K n A) / M ≤ (S₀.card / indexWeight Qbar t + ε / 3) * logHeight₁ (σ.valInSubfield K n t) + c₁ / M := by
    rw [div_le_iff₀' hMPos, mul_add, mul_div_cancel₀ _ hMPos.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hCardDiv hMPos.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at hRelBound
  linarith

theorem UltrafilterSpecialization2.transfer_integral_places (hL : finitePlaceApproximationBound) (σ : UltrafilterSpecialization2 U Φ) {t : Φ} (ht : Transcendental Qbar t)
    (S : Finset (IndexSet Qbar Φ)) (hS : ∀ v ∈ S, v.OrderGE t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : IndexSet Qbar Φ, v.OrderGE t 0 → v.OrderGE g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield Qbar) [NumberField K], (∀ g ∈ G', g ∈ σ.eventualPreimage K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / indexWeight Qbar t - 3) * logHeight₁ (σ.valInSubfield K n t) ≤ mass2 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.OrderGE g M → w (σ.valInSubfield K n g) ≤ (norm2 w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (hWitness : v ∈ S) => v.exists_const_order_sub_ge_one (hS v hWitness)
  have hNonzero : ∀ c, t - algebraMap Qbar Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_iff_ne_algebra_map.1 ht c)
  have hFiniteZ : ∀ c, ∃ Z : Finset (IndexSet Qbar Φ), Z.card ≤ indexWeight Qbar t ∧ ∀ v, v.OrderGE (t - algebraMap Qbar Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : IndexSet Qbar Φ | 1 ≤ v.ord2 (t - algebraMap Qbar Φ c)}.Finite :=
      (finite_ord_ne_zero (k := Qbar) _).subset fun v (hWitness : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le hWitness)
    refine ⟨hfin.toFinset, ?_, fun v hWitness => hfin.mem_toFinset.2 ((v.ordGe_iff_le_ord (hNonzero c)).1 hWitness)⟩
    have h1 := finsum_pos_part_ord_eq_degree (k := Qbar) (t - algebraMap Qbar Φ c)
    have h2 : IntermediateField.adjoin Qbar {t - algebraMap Qbar Φ c} = IntermediateField.adjoin Qbar {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self Qbar (t - algebraMap Qbar Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : indexWeight Qbar (t - algebraMap Qbar Φ c) = indexWeight Qbar t :=
      congrArg (fun E : IntermediateField Qbar Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v hWitness => hfin.mem_toFinset.2 (by
      have : max (v.ord2 (t - algebraMap Qbar Φ c)) 0 ≠ 0 := hWitness
      change 1 ≤ v.ord2 (t - algebraMap Qbar Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.ord2 (t - algebraMap Qbar Φ c)) 0) 1
      fun v hWitness => le_max_of_le_left (hfin.mem_toFinset.1 hWitness)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z hZCard2 hZ2 using hFiniteZ
  have hsub : S ⊆ (S.image r).biUnion Z := fun v hWitness =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ hWitness, hZ2 _ v (hr v hWitness)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => hZCard2 c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc hWitness =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v hWitness⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < indexWeight Qbar t := by exact_mod_cast index_weight_pos_of_transcendental ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / indexWeight Qbar t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem UltrafilterSpecialization2.canonicalDegree_nonneg (hL : finitePlaceApproximationBound) (σ : UltrafilterSpecialization2 U Φ) : 0 ≤ ratIndicator Qbar Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, hBound⟩ := exists_canonical_degree_formula (k := Qbar) (Φ := Φ)
  have hδ : (0 : ℝ) < indexWeight Qbar t := by exact_mod_cast index_weight_pos_of_transcendental ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc hWitness => .inr (hS v c hc hWitness)) ∅ (by simp)
    (ε := 1 / 2 / indexWeight Qbar t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.tendsto_height_specialization ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, mass2, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / indexWeight Qbar t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * indexWeight Qbar t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hBound]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end ArithmeticBackground
