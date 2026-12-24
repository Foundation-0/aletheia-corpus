/- Reading edition
Gives algebraically closed constant fields for derivations, a transcendence lower bound
for pairwise non-isogenous differential j-solutions, a constancy criterion for the
j-ratio, and relative algebraic closure facts.
-/

import Mathlib
import P.AdditionalResults.D.DerivationsFromBoundedRelations
import P.AdditionalResults.M.ModularDefectInductionAndCover
import P.AdditionalResults.A.AnalyticArcTranscendenceBounds
import P.AdditionalResults.C.ComplexFieldAutomorphismTools
import P.AdditionalResults.C.ConditionalDifferentialRankDichotomy

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.G

open ModularUnlikelyIntersections ModularFiniteness MvPolynomial ModularZilberPink.ValuationLowerBound2 ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs
open TorusUnlikelyIntersections (rangeTrDeg)

theorem exists_algClosed_constant_field {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), ⇑D' = ⇑D ∧ (∀ u, u ∈ C ↔ D u = 0) ∧ IsAlgClosed C ∧
      ∀ u, IsAlgebraic C u → D u = 0 := by
  let C : IntermediateField ℚ ℂ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a * b) = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a + b) = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap (⟨_, k.algebraMap_mem r⟩ : k)
      inv_mem' := fun a (ha : D a = 0) => show D a⁻¹ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  let D' : Derivation C ℂ ℂ := Derivation.mk' ⟨⟨D, D.map_add⟩, fun c u => by
    show D ((c : ℂ) * u) = (c : ℂ) * D u
    rw [D.leibniz, show D c = 0 from c.2]; simp⟩ fun a b => D.leibniz a b
  have ha : ∀ u, IsAlgebraic C u → D u = 0 := fun u hu => by
    have h1 := D'.map_aeval (minpoly C u) u
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      ((minpoly.irreducible hu.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨C, D', rfl, fun _ => Iff.rfl, IsAlgClosed.of_exists_root _ fun p _ hp => ?_, ha⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (Polynomial.degree_pos_of_irreducible hp).ne'
  refine ⟨⟨z, ha z ⟨p, hp.ne_zero, hz⟩⟩, (algebraMap C ℂ).injective ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  exact hz

theorem card_add_one_le_trdeg_sum (rat : RationalImageAndCanonicalHeightBound) {C : IntermediateField ℚ ℂ} (D : Derivation C ℂ ℂ) [IsAlgClosed C] (hC : ∀ u, D u = 0 → u ∈ C)
    {ι : Type} [Fintype ι] [Nonempty ι] (t P Q R : ι → ℂ) (h : ∀ i, D (t i) ≠ 0 ∧ SatisfiesRamanujanSystem D (t i) (P i) (Q i) (R i))
    (hn : ∀ i k, i ≠ k → ∀ N, ¬ IsModularRelated N (jInvariantFromQR Q R i) (jInvariantFromQR Q R k)) :
    Fintype.card ι + 1 ≤ rangeTrDeg C t + rangeTrDeg C (jInvariantFromQR Q R) := by
  rcases ModularFiniteness.AlgIndependence.differential_rank_dichotomy_holds C ℂ D (fun f hf => ⟨⟨f, hC f hf⟩, rfl⟩) ι t P Q R (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) with h1 | ⟨i, k, hik, h1, h2⟩
  · rw [← TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast, ← TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast] at h1
    exact_mod_cast h1
  obtain ⟨H, H0, hHSpec⟩ := ModularFiniteness.Z.ArcTranscendence.exists_relation_of_trdeg_le_one _ _ h1
  obtain ⟨G, hGNonzero, hGSpec⟩ := ModularFiniteness.Z.ArcTranscendence.exists_relation_of_trdeg_le_one _ _ h2
  have e : ∀ f : ι → ℂ, f ∘ ![i, k] = ![f i, f k] := fun f => funext fun j => by fin_cases j <;> rfl
  obtain ⟨N, -, hN⟩ := rat C D (t ∘ ![i, k]) (P ∘ ![i, k]) (Q ∘ ![i, k]) (R ∘ ![i, k]) H G (fun j => h _) H0 hGNonzero
    (by rwa [e]) (by rw [← e] at hGSpec; exact hGSpec)
  exact (hn i k hik N hN).elim

theorem derivation_jRatio_eq_zero_iff {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) {t P Q R : ℂ} (h : SatisfiesRamanujanSystem D t P Q R) :
    D (1728 * Q ^ 3 / (Q ^ 3 - R ^ 2)) = 0 ↔ D t = 0 := by
  obtain ⟨h0, -, hQ, hR⟩ := h
  have hd := sub_ne_zero.2 h0
  have e := div_mul_cancel₀ (1728 * Q ^ 3) hd
  generalize 1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = x at e ⊢
  have c : D 1728 = 0 := by exact_mod_cast D.map_natCast 1728
  have e' := congrArg D (show x * (Q * Q * Q - R * R) = 1728 * (Q * Q * Q) by linear_combination e)
  simp only [D.leibniz, map_sub, smul_eq_mul, c, hQ, hR] at e'
  have key : D x * (Q ^ 3 - R ^ 2) = -20736 * Q ^ 2 * R * D t := by linear_combination e' - 12 * P * D t * e
  refine ⟨fun hx => by_contra fun ht => ?_, fun ht => (mul_eq_zero.1 (by rw [key, ht, mul_zero])).resolve_right hd⟩
  rw [hx, zero_mul] at key
  have q0 : Q ≠ 0 := fun q => by
    rw [q, map_zero] at hQ
    have : R = 0 := by have := (mul_eq_zero.1 hQ.symm).resolve_left ht; linear_combination (-1 / 4) * this
    exact h0 (by rw [q, this]; ring)
  have hRNeZero : R ≠ 0 := fun r => by
    rw [r, map_zero] at hR
    exact pow_ne_zero 2 q0 (by have := (mul_eq_zero.1 hR.symm).resolve_left ht; linear_combination (-1 / 6) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 q0)) hRNeZero) ht key.symm

theorem mem_relAlgClosure_of_root {C : IntermediateField ℚ ℂ} {S : Set ℂ} {p : Polynomial ℂ} {u : ℂ} (h0 : p ≠ 0)
    (hc : ∀ d, p.coeff d ∈ relAlgClosure2 C S) (hu : p.eval u = 0) : u ∈ relAlgClosure2 C S := by
  let L := algebraicClosure (IntermediateField.adjoin C S) ℂ
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L ℂ) p).2
    fun d => ⟨⟨_, mem_algebraicClosure_iff.2 (mem_relAlgClosure_iff2.1 (hc d))⟩, rfl⟩)
  exact mem_relAlgClosure_iff2.2 (IsAlgebraic.restrictScalars _ (S := L)
    ⟨q, fun h => h0 (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at hu⟩)

theorem exists_basis_subset_relAlgClosure {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T : Finset (Fin n)) :
    ∃ I ⊆ T, I.card = rangeTrDeg k (fun i : T => x i) ∧ AlgebraicIndependent k (fun i : I => x i) ∧
      ∀ a ∈ T, x a ∈ relAlgClosure2 k (x '' (I : Set (Fin n))) := by
  obtain ⟨I, h1, h2, h3⟩ := R.x_transcendence_basis_of_generators (k := k) fun i : T => x i
  have hm : ∀ i : I.map (Function.Embedding.subtype _), ∃ j : I, j.1.1 = i.1 := fun i =>
    (Finset.mem_map.1 i.2).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩
  choose f hf using hm
  refine ⟨I.map (Function.Embedding.subtype _), fun i hi => (Finset.mem_map.1 hi).elim fun j e => e.2 ▸ j.2,
    (Finset.card_map _).trans h1, ?_, fun a ha => relAlgClosure_mono_of_subset ?_ (mem_relAlgClosure_iff2.2 (h3 ⟨a, ha⟩))⟩
  · have := h2.comp f fun i i' e => Subtype.ext (by rw [← hf i, ← hf i', e])
    rwa [show (fun i : I => x i.1.1) ∘ f = fun i => x i.1 from funext fun i => congrArg x (hf i)] at this
  · rintro _ ⟨j, rfl⟩
    exact subset_relAlgClosure _ ⟨j.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ j.2), rfl⟩

theorem exists_slotIndex_card_le_of_ramanujanSystem (rat : RationalImageAndCanonicalHeightBound) {n : ℕ} (k1_2 : IntermediateField ℚ ℂ) (left_independent_input_proof : Countable k1_2) (hq : algebraicClosure ℚ ℂ ≤ k1_2)
    (D : Derivation k1_2 ℂ ℂ) (t P Q R : Fin n → ℂ) (g : Fin n → Fin 2 → Fin 2 → ℂ) (s c : ℂ) (T fiberTranslationCentralizer : Finset (Fin n))
    (a : Fin n → Fin n) (H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ)) (a1 : ∀ i ∈ fiberTranslationCentralizer, a i = i)
    (a2 : ∀ i, i ∉ fiberTranslationCentralizer → a i ∈ T) (hNonzero : ∃ i, D (t i) ≠ 0) (hR : ∀ i, SatisfiesRamanujanSystem D (t i) (P i) (Q i) (R i)) (c1 : c ∈ k1_2)
    (c0 : c ≠ 0) (hH : ∀ i r r' d e, ((H i r r').coeff d).coeff e ∈ k1_2)
    (hg : ∀ i r r', (H i r r').map (Polynomial.evalRingHom s) ≠ 0 ∧ (H i r r').evalEval s (g i r r') = 0)
    (hd : ∀ i, g i 0 0 * g i 1 1 - g i 0 1 * g i 1 0 ≠ 0) (hc : ∀ i ∈ fiberTranslationCentralizer, g i 1 0 ≠ 0)
    (hm : ∀ i, g i 0 0 * (c * t (a i)) + g i 0 1 - c * t i * (g i 1 0 * (c * t (a i)) + g i 1 1) = 0) :
    ∃ (k : IntermediateField ℚ ℂ) (J T1 I : Finset (Fin n)), k1_2 ≤ k ∧ SlotIndex k (jInvariantFromQR Q R) J T1 I ∧
      T1.card + ((J \ fiberTranslationCentralizer).image a).card ≤ I.card + T.card := by
  classical
  obtain ⟨C, D', hDerivationSpec, hMemCIff, ac, hC⟩ := exists_algClosed_constant_field D
  have hBaseLeC : k1_2 ≤ C := fun u hu => (hMemCIff u).2 (D.map_algebraMap (⟨u, hu⟩ : k1_2))
  obtain ⟨J, hMemJIff⟩ : ∃ J : Finset (Fin n), ∀ i, i ∈ J ↔ D (t i) = 0 := ⟨Finset.univ.filter fun i => D (t i) = 0, by simp⟩
  have hx : ∀ i, D (jInvariantFromQR Q R i) = 0 ↔ i ∈ J := fun i => (derivation_jRatio_eq_zero_iff D (hR i)).trans (hMemJIff i).symm
  obtain ⟨T1, t1, t2, hRepresentative⟩ := ModularFiniteness.Z.ArcTranscendence.exists_maximal_independent_subset Jᶜ (fun i k => ∃ N, IsModularRelated N (jInvariantFromQR Q R i) (jInvariantFromQR Q R k))
    (fun i k ⟨N, h⟩ => ⟨N, ModularUnlikelyIntersections.J.isogeny_symm_spec _ _ _ h⟩) fun i => ⟨1, isModularRelated_one_refl _⟩
  obtain ⟨i0, hDerivNeZero⟩ := hNonzero
  obtain ⟨baseCoord, hBaseCoordNeZero, -⟩ := hRepresentative i0 (Finset.mem_compl.2 (mt (hMemJIff i0).1 hDerivNeZero))
  have : Nonempty T1 := ⟨⟨baseCoord, hBaseCoordNeZero⟩⟩
  have h1 := card_add_one_le_trdeg_sum rat D' (fun u hu => (hMemCIff u).2 (hDerivationSpec ▸ hu)) (fun i : T1 => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
    (fun i => by rw [hDerivationSpec]; exact ⟨mt (hMemJIff i).2 (Finset.mem_compl.1 (t1 i.2)), hR i⟩)
    fun i k hik N hN => t2 i i.2 k k.2 (fun e => hik (Subtype.ext e)) ⟨N, hN⟩
  change _ ≤ _ + rangeTrDeg C fun i : T1 => jInvariantFromQR Q R i at h1
  generalize jInvariantFromQR Q R = x at *
  let k := IntermediateField.adjoin ℚ ((k1_2 : Set ℂ) ∪ x '' (J : Set (Fin n)))
  have hBaseLeK : k1_2 ≤ k := fun u hu => IntermediateField.subset_adjoin _ _ (Or.inl hu)
  have hXMemK : ∀ i ∈ J, x i ∈ k := fun i hi => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi, rfl⟩)
  have hKLeC : k ≤ C := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (h | ⟨i, hi, rfl⟩)
    exacts [hBaseLeC h, (hMemCIff _).2 ((hx i).2 hi)])
  have hmem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i) := fun i => ⟨fun h => isAlgebraic_algebraMap (⟨x i, hXMemK i h⟩ : k),
    fun h => (hx i).1 (hC _ (isAlgebraic_mono_field k C hKLeC h))⟩
  obtain ⟨I, hOneLeITwo, hAlphaAddThreeLeTwoPowITwo, hOneLeSecondConstant, hScaledSecondConstantLeAux⟩ := exists_basis_subset_relAlgClosure k x T1
  have h2 : rangeTrDeg C (fun i : T1 => x i) ≤ I.card := by
    let : Algebra k C := (IntermediateField.inclusion hKLeC).toAlgebra
    have : IsScalarTower k C ℂ := .of_algebraMap_eq fun _ => rfl
    have := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_base_extension_le_holds k C ℂ (Set.range fun i : T1 => x i)
    rw [← TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast, ← TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast, ← hAlphaAddThreeLeTwoPowITwo] at this
    exact_mod_cast this
  have hsub : (J \ fiberTranslationCentralizer).image a ⊆ T := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact a2 i (Finset.mem_sdiff.1 hi).2
  have h3 : rangeTrDeg C (fun i : T1 => t i) ≤ Fintype.card (Option ↥(T \ (J \ fiberTranslationCentralizer).image a)) := by
    let gen : Option ↥(T \ (J \ fiberTranslationCentralizer).image a) → ℂ := fun o => o.elim s fun b => t b
    have hGenMem : ∀ o, gen o ∈ relAlgClosure2 C (Set.range gen) := fun o => subset_relAlgClosure _ ⟨o, rfl⟩
    have hMemOfSqMem : ∀ u, u ^ 2 ∈ relAlgClosure2 C (Set.range gen) → u ∈ relAlgClosure2 C (Set.range gen) := fun u => mem_relAlgClosure_of_pow_mem two_pos
    have hConstantsMem : ∀ u ∈ C, u ∈ relAlgClosure2 C (Set.range gen) := fun u hu => (relAlgClosure2 C _).algebraMap_mem ⟨u, hu⟩
    have gg : ∀ i r r', g i r r' ∈ relAlgClosure2 C (Set.range gen) := fun i r r' => mem_relAlgClosure_of_root (hg i r r').1 (fun d => by
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      exact sum_mem fun e _ => mul_mem (hConstantsMem _ (hBaseLeC (hH i r r' d e))) (pow_mem (hGenMem none) _))
      ((Polynomial.map_evalRingHom_eval _ _ _).trans (hg i r r').2)
    refine trdeg_le_card_of_mem_closure _ gen fun i => ?_
    generalize relAlgClosure2 C (Set.range gen) = L at *
    have hCMemL := hConstantsMem c (hBaseLeC c1)
    have hMemOfMulMem : ∀ u, c * u ∈ L → u ∈ L := fun u h => mem_of_mul_eq h hCMemL c0 (mul_comm _ _)
    have hT : ∀ b ∈ T, c * t b ∈ L := fun b hb => by
      by_cases h : b ∈ (J \ fiberTranslationCentralizer).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have z := mul_mem hCMemL (hConstantsMem _ ((hMemCIff _).2 ((hMemJIff i).1 (Finset.mem_sdiff.1 hi).1)))
        refine mem_of_mul_eq (sub_mem (mul_mem z (gg i 1 1)) (gg i 0 1)) (sub_mem (gg i 0 0) (mul_mem z (gg i 1 0)))
          (fun h0 => hd i ?_) (by linear_combination hm i)
        linear_combination (g i 1 1 + g i 1 0 * (c * t (a i))) * h0 - g i 1 0 * hm i
      · exact mul_mem hCMemL (hGenMem (some ⟨b, Finset.mem_sdiff.2 ⟨hb, h⟩⟩))
    refine hMemOfMulMem _ ?_
    obtain ⟨i, -⟩ := i
    have m := hm i
    by_cases hi : i ∈ fiberTranslationCentralizer
    · rw [a1 i hi] at m
      have w := sub_mem (gg i 1 1) (gg i 0 0)
      have v := add_mem (gg i 1 0) (gg i 1 0)
      have := hMemOfSqMem (c * t i * (g i 1 0 + g i 1 0) + (g i 1 1 - g i 0 0)) (by
        convert add_mem (mul_mem w w) (mul_mem v (add_mem (gg i 0 1) (gg i 0 1))) using 1
        linear_combination (-4 * g i 1 0) * m)
      exact mem_of_mul_eq (sub_mem this w) v (fun h0 => hc i hi (by linear_combination (1 / 2) * h0)) (by ring)
    · have z := hT _ (a2 i hi)
      refine mem_of_mul_eq (add_mem (mul_mem (gg i 0 0) z) (gg i 0 1)) (add_mem (mul_mem (gg i 1 0) z) (gg i 1 1))
        (fun h0 => hd i ?_) (by linear_combination -m)
      linear_combination (g i 0 0 - g i 1 0 * (c * t i)) * h0 - g i 1 0 * m
  rw [Fintype.card_option, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at h3
  rw [Fintype.card_coe] at h1
  have h4 := Finset.card_le_card hsub
  refine ⟨k, J, T1, I, hBaseLeK, ⟨EffectiveModularRelations.R.countable_adjoin2 ((Set.countable_coe_iff.1 left_independent_input_proof).union (J.finite_toSet.image x).countable),
    hq.trans hBaseLeK, hmem, hOneLeITwo, Finset.card_pos.1 (hAlphaAddThreeLeTwoPowITwo ▸ trdeg_pos_of_transcendental _ (i := ⟨baseCoord, hBaseCoordNeZero⟩)
      (mt (hmem baseCoord).2 (Finset.mem_compl.1 (t1 hBaseCoordNeZero)))), hOneLeSecondConstant, fun i => ?_, fun i hi => hRepresentative i (Finset.mem_compl.2 hi)⟩, by omega⟩
  by_cases hi : i ∈ J
  · exact ((hmem i).1 hi).tower_top _
  obtain ⟨b, hb, N, hN⟩ := hRepresentative i (Finset.mem_compl.2 hi)
  exact mem_relAlgClosure_iff2.1 (relAlgClosure_mono_of_subset (Set.singleton_subset_iff.2 (hScaledSecondConstantLeAux b hb)) (mem_relAlgClosure_iff2.2 (ModularFiniteness.Z.ArcTranscendence.isAlgebraic_mono_base k (hq.trans hBaseLeK) _ _
    (ModularFiniteness.Z.ComplexAutomorphisms2.kernel_level_algebraic_holds N _ _ (ModularUnlikelyIntersections.J.isogeny_symm_spec _ _ _ hN)))))

end EffectiveModularRelations.G
