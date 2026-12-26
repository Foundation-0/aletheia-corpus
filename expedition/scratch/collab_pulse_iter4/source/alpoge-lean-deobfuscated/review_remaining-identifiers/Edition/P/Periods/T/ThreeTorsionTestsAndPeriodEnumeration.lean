/- Reading edition
Establishes computability of divisibility and congruence class tests for torsion values,
then derives computable period encoding enumeration from the certificate predicate
hypothesis.
-/

import P.Periods.G.GoodReductionCertificateEnumerationPart2
import P.Periods.B.BalancedThetaCertificatesAndEnumeration

namespace PeriodLatticeRealization.ComputableFormRepresentationBound

open Transcendence.K Matrix AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem computablePred_lift_divisible {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (computablePred_lift_scaled_congruent hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable AlgNumbers] [ComputableArith] {β δ : α → AlgNumbers} {C : α → List ℕ} {W V F : α → List (List AlgNumbers)} {ν O : α → List AlgNumbers}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] FixedByInertia DominatedAtUnitPlaces

theorem computablePred_divisible_coset_values (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : LayeredIndex (Fin (g a)) (r a), (∃ t, PiIExponential.up x = c a • t) → (∃ t, PiIExponential.up y = c a • t) →
      DominatedAtUnitPlaces (δ a) (realize2 (torsionIndexEquiv (g a) (r a)) (ν a) x)
        (realize2 (torsionIndexEquiv (g a) (r a)) (ν a) '' {b' | ∃ t, PiIExponential.up b' = PiIExponential.up y + q a • t}) := by
  classical
  have n := computable_torsion_index_range hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := toPaired .fst
  have p := computablePred_lift_scaled_congruent (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := computable_list_map4 (computable_list_filter (n.comp .fst) p) (list_get_default (hν.comp π) .snd (const 0))
  have d := pred_comp computable_norm_dominated (pair2 (hδ.comp π) (pair2 (list_get_default (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (computablePred_forall_mem_list (computablePred_forall_mem_list (pred_imp (computablePred_lift_divisible (hg.comp π) (hr.comp π) .snd (hc.comp π)) (pred_imp
    (computablePred_lift_divisible (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← exists_equiv_iff_exists_range (torsionIndexEquiv _ _), ← up_eq_lift2, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computablePred_three_torsion (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (certificateOfLists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).ThreeTorsionConditions ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_certificate_denominator hg hk)
  refine (pred_and (computablePred_forall_mem_list (pred_imp (computablePred_lift_eq_zero (hg.comp .fst) (T.comp .fst) .snd)
    (computablePred_divisible_coset_values (hg.comp .fst) (hδ.comp .fst) (list_get_default (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((isBetweenAt_of_affine N (const 9)).comp .fst) ((isBetweenAt_of_affine N (const 3)).comp .fst))) (computable_torsion_index_range hg T))
        (computablePred_torsion_ratio_fixed hg hδ hk hm (isBetweenAt_of_affine (mul (const 16) (computable_certificate_denominator hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← up_eq_lift2]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.separation2, h.fixed⟩⟩

end ComputableFormRepresentationBound

open ComputableFormRepresentationBound AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

theorem period_enumeration_of_computable_preds (h : ∀ [Primcodable AlgNumbers], fieldOpsComputable → ComputableCertificatePredicates) : ComputablePeriodEncodingEnumeration := by
  intro _ c
  classical
  have : ComputableArith := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := Computable2.GaloisConjugacy.exists_computable_bounded_root_enum
  have π : Computable fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := toPaired (snd .fst)
  have T := pow (mul (mul (const 16) (toPaired .snd)) (computable_certificate_denominator π (toPaired .snd))) π
  have H := computable_list_range4 (add (snd (Computable.snd (α := (AlgNumbers × AlgNumbers) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_list_flatMap (computable_list_product H (computable_list_product H H)) (computable_certificate_candidates π
    (toPaired .snd) (toPaired (snd .snd)) (snd (snd .snd)) (mul T T) (computable_relation_degree π (toPaired .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding =>
      (decodeCertificate x.1.2.1 x.2).IsValidCertificate2 ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    computablePred_standard_certificate (h c) (toPaired (snd .fst)) (toPaired (toPaired .snd)) (snd (toPaired .snd)) (snd (toPaired .fst)) (toPaired (toPaired x))
      (toPaired (snd (toPaired x))) (toPaired (snd x)) (snd (snd (snd x))) (snd (snd (toPaired x))) (toPaired (snd (snd x)))
        (toPaired (toPaired (toPaired .fst)))
  have w : ComputablePred fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding =>
      (decodeCertificate x.1.2.1 x.2).GoodReductionAwayFrom ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    computablePred_good_reduction_away (toPaired (snd .fst)) (computable_mul9 (const 2) (snd (toPaired (toPaired .fst)))) (toPaired (toPaired .snd)) (snd (toPaired .snd))
      (toPaired (toPaired (toPaired .fst))) (toPaired (toPaired x)) (toPaired (snd x)) (snd (snd (toPaired x)))
  have u : ComputablePred fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding =>
      (decodeCertificate x.1.2.1 x.2).ThreeTorsionConditions ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    computablePred_three_torsion (toPaired (snd .fst)) (computable_mul9 (const 3) (snd (toPaired (toPaired .fst)))) (toPaired (snd (toPaired x)))
      (toPaired (toPaired .snd)) (snd (toPaired .snd)) (toPaired (toPaired (toPaired .fst))) (toPaired (toPaired x)) (toPaired (snd x))
  refine ⟨_, computable_list_map4 (computable_list_filter L (pred_and (pred_and (pred_nat_dvd (const 9) (toPaired (toPaired .snd))) (pred_and v (pred_and w u)))
    (pred_eq (list_length2 (toPaired (snd (snd x)))) (snd (toPaired .snd)))))
    (pair2 (toPaired (snd (snd x))) (computable_encode_forms (computable_relation_degree (toPaired (snd .fst))
      (toPaired (toPaired .snd))) (snd (toPaired .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, certificate_valid l v⟩
  · obtain ⟨y, p, rfl⟩ := mem_search_list v fun z q => (s H z).2 (o.2 z q)
    have l := (Computable2.ComputableAlg.mem_listsOfLength_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, certificate_valid l v⟩

end PeriodLatticeRealization
