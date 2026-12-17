/- Reading edition
Combines boundedness, subobject, localization, independence and support limit hypotheses
to prove an approximation statement for poles of differentials after base change. The
exact conclusion depends on undefined predicates.
-/

import P.SurfaceInequalities.L.LocalPoleApproximationProductFormula
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open Module NumberField KaehlerDifferential SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal
open embedding_compatibility_proof local_pole_approximation_assembly
theorem local_pole_approximation_assembly : MatrixBoundInput := by
  intro hB hSubobject hLoc hIndependence hG hSupportLimit hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' hA M n s hM
    hs hsMem27
  obtain ⟨⟨hK', ht'⟩, -, hUStep⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  obtain ⟨hs', hint⟩ := hUStep n s
  replace hs' := hs' hs
  have hdT : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨M', hM', hFG, -⟩ := hSubobject E K hK d t m ht d1 hd hm hA
  obtain rfl : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  obtain ⟨-, β, hβ, hBetaIndep, hBetaEq⟩ := hIndependence E K M' n s hFG hs.1 hsMem27 fun φ hφ => (hs.2 φ).1 (hM ▸ hφ : φ ∈ integralLogForms d m).1
  obtain ⟨f, hf, hsum⟩ := le_ack_five_factorial_add hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ hBetaIndep
  rw [hBetaEq] at hsum
  have hGE := fun σ => hG E K hK d t m ht d1 hd hm σ n s
  have hGL := fun τ => hG L K' hK' d' _ m ht' hdT hD' hm τ n fun j => algebraMap K K' (s j)
  have hSupportLim := fun σ => hSupportLimit m n _ hm ((hGE σ).2.2 hs)
  have hloc : ∀ (w : FinitePlace L) (c : Fin n → L), IsLocallyIntegralLogForm d' (placeValuationSubring w) m (∑ j, c j • algebraMap K K' (s j)) ↔
      ∑ j, c j • algebraMap K K' (s j) ∈ Submodule.span (placeValuationSubring w) (.range fun i =>
        ∑ j, (β (f w)).map (algebraMap E L) i j • algebraMap K K' (s j)) := fun w c => by
    rw [hLoc E K hK d t m ht d1 hd hm L K' d' ha hd' hD' hA _ (((hB L).2 _).2 ⟨w, rfl⟩) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, hM ▸ hsMem27 j, rfl⟩)), ← hM]
    have h := (hβ (f w)).2
    rw [← hf w] at h
    simp only [Matrix.map_apply, sum_algebra_map_smul_eq_algebra_map_sum]
    refine SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := algebra_map_mem_span_of_mem_comap_span (K' := K') (placeValuationSubring w) (h ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
    · rintro _ ⟨i, rfl⟩
      exact algebra_map_mem_span_of_mem_comap_span (placeValuationSubring w) (h.le (Submodule.subset_span ⟨i, rfl⟩))
  set g : (E →+* ℂ) → ℝ := fun σ => Real.log (unimodularMinimum m (embeddingNormIntegral σ m s t)).toReal with hg
  have gc : ∀ σ, g (InfinitePlace.mk σ).embedding = g σ := fun σ => by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · rw [h]
    · have e : embeddingNormIntegral (ComplexEmbedding.conjugate σ) m s t = fun c => embeddingNormIntegral σ m s t (star c) :=
        funext fun c => by rw [← (hGE σ).2.1, star_star]
      simp only [hg, h, e, (hSupportLim σ).2.2.2.1]
  have hgs : ∑ w : InfinitePlace L, w.mult * g (w.embedding.comp (algebraMap E L)) = finrank E L * ∑ σ, g σ := by
    have e := TangentFrame.infinite_place_sum_holds E L fun v => g v.embedding
    rw [TangentFrame.infinite_place_sum_holds.sum_mult_eq_sum_embeddings2 E] at e
    simp only [gc] at e
    rw [← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← gc, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have hHeightSum : finrank E L * latticeLogVolume M' m s t =
      ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)).det)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hgs, hsum, latticeLogVolume]
    ring
  rw [hHeightSum]
  refine ⟨matrix_degree_of_local_det_bounds hs' fun γ γ' h1 h2 h3 => add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum (has_finite_support_log_of_finite_ne_one h3) (has_finite_support_log_of_finite_ne_one hfin) fun w => ?_), fun hi h hV => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (hSupportLim (w.embedding.comp (algebraMap E L))).2.2.2.2.1 ((γ w).map w.embedding)
      (by rw [det_map_eq]; exact (_root_.map_ne_zero _).2 (h1 w).1) fun i => by
        rw [← hint]
        exact ((hGL w.embedding).1 (γ w i)).trans_le ((h1 w).2 i _ w.mk_embedding)
    rwa [det_map_eq, InfinitePlace.norm_embedding_eq] at h
  · obtain ⟨c, hc, e⟩ := exists_det_eq_mul_of_rows_mem_span (placeValuationSubring w) hs'.1 fun i => (hloc w _).1 ((h2 w).2 i)
    refine Real.log_le_log (FinitePlace.pos_iff.2 (h2 w).1) ?_
    rw [e, map_mul, det_map_eq]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB L).1 w c).1 hc)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    choose γ h0 h1 h2 using fun w : InfinitePlace L =>
      (hSupportLim (w.embedding.comp (algebraMap E L))).2.2.2.2.2 L w.embedding hi _ (div_pos hε hpos)
    have key := hV n _ γ (fun w => (β (f w)).map (algebraMap E L)) hs'
      (fun w => ⟨h0 w, fun i τ hτ => by
        have h := h1 w i
        rw [← hint] at h
        rw [← (hGL τ).1]
        rcases InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans hτ.symm) with rfl | rfl
        · exact h
        · exact ((hGL w.embedding).2.1 fun j => w.embedding (γ w i j)).trans_le h⟩)
      (fun w => ⟨by rw [det_map_eq]; exact (_root_.map_ne_zero _).2 (hβ _).1, fun i =>
        (hloc w _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩) (by simpa only [det_map_eq] using hfin)
    simp only [det_map_eq] at key
    have h3 : ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) ≤
        ∑ w : InfinitePlace L, w.mult * (Real.log (w (γ w).det) + ε / finrank ℚ L) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by simpa only [InfinitePlace.norm_embedding_eq] using h2 w) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib] at h3
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
