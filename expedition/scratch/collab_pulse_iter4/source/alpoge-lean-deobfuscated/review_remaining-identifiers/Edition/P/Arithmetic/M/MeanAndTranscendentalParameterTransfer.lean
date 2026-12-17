/- Reading edition
Uses the mean hypothesis to obtain valuation data and combines it with a lifting result to
handle transcendental parameters in field extensions.
-/

import P.Arithmetic.A.AlgebraicTowersAndResidueLifting

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

theorem valuation_data_of_mean : DegreeHeightStep := by
  intro hA hC L Ω _ _ _ t hb N y hy ht
  have hM := hA.mean L Ω t hb
  obtain ⟨_, π, -, -, hPiProp, hψ, -⟩ := hM.slot_optional_label_card_le N
  have := N.2
  have hyNeZero : y ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  let y' : N.1 := ⟨y, hy⟩
  have hD : ∀ P, principalDivisor L y' P = P.order3 y' := fun P => by
    rw [principalDivisor, Divisor2.ofFunctionOrZero, dif_pos (show (Function.support fun P : Place5 L N.1 => P.order3 y').Finite from
      hC.finiteSupport2 L N.1 y' fun e => hyNeZero (congrArg Subtype.val e))]
    rfl
  let f : N.1 →ₐ[L] Ω := N.1.val.restrictScalars L
  have h1 := (hC.poleDegree L N.1 y' fun c e => ht (by
    rw [show y = f y' from rfl, e, AlgHom.commutes]
    exact isAlgebraic_algebraMap c)).2
  have h2 : finrank L⟮y'⟯ N.1 = L⟮y⟯.relfinrank (N.1.restrictScalars L) := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ f, adjoin_map, image_singleton]
    congr 1
    ext z
    exact ⟨fun ⟨w, _, e⟩ => e ▸ w.2, fun h => ⟨⟨z, h⟩, mem_top, rfl⟩⟩
  have h3 := (hψ ((principalDivisor L y').mapRange (fun n => ((max 0 (-n) : ℤ) : ℝ)) (by simp))).2
  rw [Finsupp.sum_mapRange_index fun _ => rfl, eq_div_iff (Nat.cast_ne_zero.2 finrank_pos.ne'), mul_comm] at h3
  rw [← h2, ← Int.cast_natCast (finrank L⟮y'⟯ N.1), ← h1, Divisor2.poleDegree, Finsupp.sum, Int.cast_sum]
  refine Eq.trans ?_ h3
  congr 2
  funext b
  have h4 : size2 (b.1 y) = _ := hPiProp b y'
  have h5 : (0 : ℝ) < b.1 y := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero _).2 hyNeZero))
  rw [Finsupp.mapRange_apply, hD, Int.cast_max, max_mul_of_nonneg _ _ (hM.exists_local_uniformizer_pow_factorization N b).1.le, Int.cast_neg, neg_mul, ← h4,
    size2, neg_neg, Int.cast_zero, zero_mul, NNReal.coe_max, NNReal.coe_one]
  rcases le_total (b.1 y : ℝ) 1 with h | h
  · rw [max_eq_left h, max_eq_left (Real.log_nonpos h5.le h), Real.log_one]
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]

theorem parameter_transfer_of_mean_and_lift : CanonicalRatioStep := by
  intro hM hI F E Ω _ _ _ _ _ _ _ _ hc ha t ht hf
  have hTransPreserve : ∀ y : E, Transcendental F y → Transcendental (algebraicClosure F Ω) (algebraMap E Ω y) := fun y hy =>
    ((transcendental_algebraMap_iff (algebraMap E Ω).injective).2 hy).algebraicClosure
  have hb : FunctionFieldBase (algebraicClosure F Ω) (algebraMap E Ω t) :=
    ⟨charZero_of_injective_algebraMap (algebraMap F _).injective, IsAlgClosure.isAlgClosed F, hc, hTransPreserve t ht,
      ⟨fun z => is_algebraic_adjoin_of_base_extension _ (is_algebraic_over_mapped_adjoin ha inferInstance z)⟩⟩
  refine ⟨hb, fun y hy hfy => ?_⟩
  obtain ⟨c, h⟩ := hI F E Ω ‹_› hc ha
  have hle : (algebraicClosure F Ω)⟮algebraMap E Ω t⟯ ≤ adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)) :=
    adjoin.mono _ _ _ (by simp)
  have h1 := h t ht inferInstance
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h2 := hM _ Ω _ hb ⟨extendScalars hle, .of_finrank_pos (Nat.pos_of_mul_pos_left (h1 ▸ finrank_pos))⟩
    (algebraMap E Ω y) (subset_adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)) ⟨y, rfl⟩) (hTransPreserve y hy)
  rw [h y hy inferInstance, h1, Nat.cast_mul, Nat.cast_mul, mul_assoc, h2]
  rfl

theorem model_reduction_of_independence : IndexWeightRepresentationReduction := by
  intro hI hS hR F M E _ _ _ _ _ _ _ _ r x W A hx hW hA
  classical
  let S : Set E := point2 W id (Fin.cons ∅ A) '' {.inr 0}ᶜ
  have hS' : ∀ B, point2 W id (Fin.cons B A) '' {.inr 0}ᶜ = S := fun B => image_congr (by
    rintro (p | j) h
    · rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by simpa using h)
      rfl)
  have hf : ∀ B, IsAlgebraicGeneratingSet F B → IsFiniteTranscendenceBasis F (point2 W id (Fin.cons B A)) := fun B h => hI F M E _ x W _ hx hW (Fin.cases h hA)
  have hu : ∀ B, S ∪ {point2 W id (Fin.cons B A) (.inr 0)} = range (point2 W id (Fin.cons B A)) := fun B => by
    rw [← hS' B, ← image_singleton (f := point2 _ _ _), ← image_union, compl_union_self, image_univ]
  have h1 : ∀ B, IsAlgebraicGeneratingSet F B → Transcendental (adjoin F S) (point2 W id (Fin.cons B A) (.inr 0)) := fun B h => by
    rw [← hS' B]
    exact (algebraic_independent_over_disjoint_adjoin (hf B h).free _ (fun _ : Unit => .inr 0) (fun _ _ _ => rfl) (by simp)).transcendental ()
  have h2 : ∀ B, IsAlgebraicGeneratingSet F B → FiniteDimensional (adjoin F S)⟮point2 W id (Fin.cons B A) (.inr 0)⟯ E := fun B h => by
    rw [finiteDimensional_adjoin_adjoin_iff, hu]
    exact (hf B h).fin
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : E, Transcendental (adjoin F S) t ∧ FiniteDimensional (adjoin F S)⟮t⟯ E :=
    ⟨_, h1 _ hx.algebraic_over_adjoin_image, h2 _ hx.algebraic_over_adjoin_image⟩
  obtain ⟨hb, h3⟩ := hR (adjoin F S) E (AlgebraicClosure E)
    (charZero_of_injective_algebraMap (algebraMap F _).injective) inferInstance inferInstance t ht₁ ht₂
  refine ⟨_, finrank (adjoin F S)⟮t⟯ E, ⟨_, _, _, _, _, _, (algebraMap E _).comp (algebraMap M E), hb, fun c =>
    ⟨algebraMap (adjoin F S) _ (algebraMap F _ c), ?_⟩, rfl⟩, Nat.cast_pos.2 finrank_pos, fun B h => ?_⟩
  · rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply F M E]
    rfl
  rw [indexWeight, ← hu, ← finrank_adjoin_adjoin, h3 _ (h1 B h) (h2 B h), ht]
  congr 2
  funext b
  congr 2
  refine hS F M E r x W _ (b.1.comap (algebraMap E _)) hx (hf B h).free ?_
  rw [hS']
  exact fun c hc => b.2.1 (algebraMap (adjoin F S) _ c) ((map_ne_zero _).2 hc)

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
