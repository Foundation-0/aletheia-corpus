/- Reading edition
Combines computable tests on parity classes and coordinate ratios to decide certificate
good reduction and derives computable certificate enumeration under the stated predicate
hypothesis.
-/

import P.Periods.C.ComputableInertiaFixedness
import P.Periods.C.ComputablePeriodEncodingSearch

namespace PeriodLatticeRealization.ComputableFormRepresentationBound

open Transcendence.K Matrix AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

variable {α : Type} [Primcodable α] [Primcodable AlgNumbers] [ComputableArith] {g k m r s : α → ℕ} {β δ : α → AlgNumbers}
  {C : α → List ℕ} {W V F : α → List (List AlgNumbers)} {ν O : α → List AlgNumbers} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] FixedByInertia DominatedAtUnitPlaces

theorem computablePred_parity_class_values (hν : Computable ν) : ComputablePred fun a => ∀ x y : LayeredIndex (Fin (g a)) 8,
    DominatedAtUnitPlaces (δ a) (realize2 (torsionIndexEquiv (g a) 8) (ν a) x)
      (realize2 (torsionIndexEquiv (g a) 8) (ν a) '' {b' | ∃ t, PiIExponential.up b' = PiIExponential.up y + 2 • t}) := by
  classical
  have c := computable_torsion_index_range hg (const 8)
  have p := computablePred_lift_scaled_congruent (hg.comp (toPaired (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_list_map4 (computable_list_filter (c.comp .fst) p) (list_get_default (hν.comp (toPaired .fst)) .snd (const 0))
  have q := pred_comp computable_norm_dominated
    (pair2 (hδ.comp (toPaired .fst)) (pair2 (list_get_default (hν.comp (toPaired .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computablePred_forall_mem_list (computablePred_forall_mem_list q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← exists_equiv_iff_exists_range (torsionIndexEquiv _ _), ← up_eq_lift2, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computablePred_torsion_ratio_fixed (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (torsionIndexEquiv (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), PiIExponential.up l = r a • (PiIExponential.up z + k a • t) →
        ∀ i j : Fin (m a), FixedByInertia ℚ⟮β a⟯ (δ a)
          (realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD i []) l / realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := toPaired .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    computable_div2 (list_get_default (list_get_default (hV.comp (toPaired (toPaired .fst))) (snd .fst) (const [])) (snd (toPaired .fst)) (const 0))
      (list_get_default (list_get_default (hV.comp (toPaired (toPaired .fst))) .snd (const [])) (snd (toPaired .fst)) (const 0))
  have u := pred_comp (computablePred_inertia_fixed ⟨ComputableArith.add, ComputableArith.mul⟩)
    (pair2 (hβ.comp (toPaired (toPaired .fst))) (pair2 (hδ.comp (toPaired (toPaired .fst))) e))
  have q := computablePred_forall_mem_list (computablePred_forall_mem_list u (computable_list_range4 (hm.comp π))) (computable_list_range4 (hm.comp .fst))
  refine (computablePred_forall_mem_list (computablePred_forall_mem_list (pred_imp (pred_list_mem .snd (hC.comp π)) (pred_imp
    (computablePred_lift_scaled_congruent (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (pred_comp q .fst))) ((computable_torsion_index_range hg hk).comp .fst)) (computable_torsion_index_range hg hs)).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← forall_equiv_iff_forall_range (Equiv.refl (Fin (m a))), ← up_eq_lift2,
    realize2, Equiv.refl_apply, forall_exists_index]

theorem computablePred_good_reduction_away (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (certificateOfLists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).GoodReductionAwayFrom ℚ⟮β a⟯ (δ a) :=
  (pred_and (computablePred_parity_class_values hg hδ hν) (computablePred_torsion_ratio_fixed hg hδ hk hm
    (mul (const 4) (computable_certificate_denominator hg hk)) (mul (mul (const 16) hk) (computable_certificate_denominator hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.separation2, h.fixed⟩⟩

end ComputableFormRepresentationBound

open ComputableFormRepresentationBound AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

theorem certificate_enum_of_computable_preds (h : ∀ [Primcodable AlgNumbers], fieldOpsComputable → ComputableCertificatePredicates) : ComputableCertificateEnumeration := by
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
      (decodeCertificate x.1.2.1 x.2).GoodReductionAwayFrom ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    computablePred_good_reduction_away (toPaired (snd .fst)) (snd (toPaired (toPaired .fst))) (toPaired (toPaired .snd)) (snd (toPaired .snd))
      (toPaired (toPaired (toPaired .fst))) (toPaired (toPaired x)) (toPaired (snd x)) (snd (snd (toPaired x)))
  refine ⟨_, computable_list_map4 (computable_list_filter L (pred_and (pred_and v w) (pred_eq (list_length2 (toPaired (snd (snd x)))) (snd (toPaired .snd)))))
    (pair2 (toPaired (snd (snd x))) (computable_encode_forms (computable_relation_degree (toPaired (snd .fst))
      (toPaired (toPaired .snd))) (snd (toPaired .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, certificate_valid l v⟩
  · obtain ⟨y, p, rfl⟩ := mem_search_list v fun z q => (s H z).2 (o.2 z q)
    have l := (Computable2.ComputableAlg.mem_listsOfLength_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      certificate_valid l v⟩

end PeriodLatticeRealization
