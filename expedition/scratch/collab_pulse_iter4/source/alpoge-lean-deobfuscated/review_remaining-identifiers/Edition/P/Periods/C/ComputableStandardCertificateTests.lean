/- Reading edition
Decodes lists into certificates and combines computable tests for lifted indices, linear
spans, origin values, and arithmetic conditions to decide standardness.
-/

import P.Periods.F.FiniteIndexCodingAndLiftComputability

namespace PeriodLatticeRealization.ComputableFormRepresentationBound

open Transcendence.K Matrix AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

noncomputable def certificateOfLists (g k m : ℕ) (C : List ℕ) (W : List (List AlgNumbers)) (ν : List AlgNumbers) (V : List (List AlgNumbers))
    (O : List AlgNumbers) (F : List (List AlgNumbers)) : ThetaCertificate g k m where
  classes := {a | (torsionIndexEquiv g k a : ℕ) ∈ C}
  table l := realize2 (torsionIndexEquiv _ _) (W.getD (torsionIndexEquiv _ _ l) [])
  thetaNullValue := realize2 (torsionIndexEquiv g 8) ν
  value i := realize2 (torsionIndexEquiv _ _) (V.getD i [])
  origin i := O.getD i 0
  equations3 := F.map (realize2 finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem computable_relation_degree (hg : Computable g) (hk : Computable k) :
    Computable fun a => relationDegree2 (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (relationDegree2.eq_1 ..).symm

theorem computable_certificate_denominator (hg : Computable g) (hk : Computable k) : Computable fun a => certificateDenominator (g a) (k a) :=
  (mul (mul (const 16) hk) (computable_relation_degree hg hk)).of_eq fun _ => (certificateDenominator.eq_1 ..).symm

theorem computablePred_lift_eq_smul {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (computablePred_lift_scaled_congruent hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem computablePred_lift_eq_zero {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (computablePred_lift_eq_smul hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable AlgNumbers] [ComputableArith] (D : ComputableCertificatePredicates) {C : α → List ℕ} {W V F : α → List (List AlgNumbers)} {ν O : α → List AlgNumbers}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [ComputableArith] in
include D hs hW hV in
theorem computablePred_reindexed_span_eq {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span AlgNumbers (realize2 (e a) '' {u | u ∈ V a}) = Submodule.span AlgNumbers (realize2 (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List AlgNumbers)} (hV : Computable V) (hW : Computable W) := pred_forall_mem_list
    (r := fun a u => realize2 (e a) u ∈ Submodule.span AlgNumbers (realize2 (e a) '' {u | u ∈ W a}))
    ((pred_comp D.span (pair2 (hs.comp .fst) (pair2 .snd (hW.comp .fst)))).of_eq fun x => (mem_span_comp_iff (e x.1)).symm) hV
  exact (pred_and (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [ComputableArith] in
include D hg hk hm hr hs hC hW hV in
theorem computablePred_value_table_span_eq : ComputablePred fun a =>
    Submodule.span AlgNumbers (Set.range fun i : Fin (m a) => realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD i [])) =
      Submodule.span AlgNumbers ((fun b l => realize2 (torsionIndexEquiv (g a) (r a)) ((W a).getD (torsionIndexEquiv _ _ l) []) b) ''
        {b | ∀ z, (torsionIndexEquiv (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (PiIExponential.up b).1 ⬝ᵥ (PiIExponential.up z).2 - (PiIExponential.up b).2 ⬝ᵥ (PiIExponential.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := toPaired .fst
  have p := computablePred_forall_mem_list (pred_imp (pred_list_mem .snd (hC.comp π)) (computablePred_int_dvd (natCast (hk.comp π))
    (computable_lift_symplectic_pairing (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((computable_torsion_index_range hg hk).comp .fst)
  have c := map ((computable_torsion_index_range hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (computablePred_reindexed_span_eq D (mul (pow hs hg) (pow hs hg)) (computable_list_map4 (computable_list_filter (computable_torsion_index_range hg hr) p) c)
    (computable_list_map4 (computable_list_range4 hm) (list_get_default (hV.comp .fst) .snd (const [])))
      fun a => torsionIndexEquiv (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← exists_equiv_iff_exists_range (torsionIndexEquiv _ _), ← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← up_eq_lift2,
      funext_iff, realize2, getD_map_range]

include D hg hm hs hd hV hF in
theorem computablePred_span_relation : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → AlgNumbers,
    (∀ l, ∑ μ, v μ * ∏ j, realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span AlgNumbers {Q | Q ∈ (F a).map (realize2 finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (digit3 (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := computable_list_map4 (computable_torsion_index_range hg hs) (computable_list_map4 (computable_list_range4 ((pow hm hd).comp .fst)) c)
  refine (pred_comp D.kernel (pair2 (pow hm hd) (pair2 L hF))).of_eq fun a => (orthogonal_eq_span_reindex_iff finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → AlgNumbers, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), dotProduct, realize2, getD_map_range, p,
    digit_fin_function_equiv]

omit [ComputableArith] in
include hg hk hm hr hs hW hV hν hO in
theorem computablePred_origin_compatibility : ComputablePred fun a => ∀ l, PiIExponential.up l = 0 →
    (∀ i : Fin (m a), realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', PiIExponential.up b' = k a • PiIExponential.up b → realize2 (torsionIndexEquiv (g a) (r a)) ((W a).getD (torsionIndexEquiv _ _ l) []) b' =
        realize2 (torsionIndexEquiv (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := toPaired (toPaired .fst)
  have p := pred_imp (computablePred_lift_eq_smul (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (pred_eq (list_get_default (list_get_default (hW.comp π) (snd (toPaired .fst)) (const [])) .snd (const 0)) (list_get_default (hν.comp π) (snd .fst) (const 0)))
  have q := pred_forall_mem_list (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (pred_eq (by fun_prop) (by fun_prop)) (computable_list_range4 (hm.comp .fst))
  refine (computablePred_forall_mem_list (pred_imp (computablePred_lift_eq_zero (hg.comp .fst) (hs.comp .fst) .snd) (pred_and q
    (computablePred_forall_mem_list (computablePred_forall_mem_list p ((computable_torsion_index_range hg hr).comp (toPaired .fst)))
      ((computable_torsion_index_range hg (const 8)).comp .fst)))) (computable_torsion_index_range hg hs)).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← forall_equiv_iff_forall_range (Equiv.refl (Fin (m a))), ← up_eq_lift2,
    realize2, Equiv.refl_apply]

omit [ComputableArith] in
include D hg hn hν in
theorem computablePred_parity_padic_bounds : ComputablePred fun a => HasParityClassPadicBounds (n a) (realize2 (torsionIndexEquiv (g a) 8) (ν a)) := by
  classical
  have c := computable_torsion_index_range hg (const 8)
  have p := computablePred_lift_scaled_congruent (hg.comp (toPaired (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_list_map4 (computable_list_filter (c.comp .fst) p) (list_get_default (hν.comp (toPaired .fst)) .snd (const 0))
  have q := pred_comp D.hComputable16
    (pair2 (hn.comp (toPaired .fst)) (pair2 (list_get_default (hν.comp (toPaired .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computablePred_forall_mem_list (computablePred_forall_mem_list q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← exists_equiv_iff_exists_range (torsionIndexEquiv _ _), ← up_eq_lift2, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem computablePred_bounded_ratio : ComputablePred fun a => ∀ l z, (torsionIndexEquiv (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), PiIExponential.up l = r a • (PiIExponential.up z + k a • t) →
      ∀ i j : Fin (m a), IsFixedByLargePrimeInertia (n a)
      (realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD i []) l / realize2 (torsionIndexEquiv (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := toPaired .fst
  have u := pred_comp D.exists_exceptional_primes_of_discr (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := computablePred_forall_mem_list (computablePred_forall_mem_list u (computable_list_range4 (hm.comp π))) (computable_list_range4 (hm.comp .fst))
  refine (computablePred_forall_mem_list (computablePred_forall_mem_list (pred_imp (pred_list_mem .snd (hC.comp π)) (pred_imp
    (computablePred_lift_scaled_congruent (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (pred_comp q .fst))) ((computable_torsion_index_range hg hk).comp .fst)) (computable_torsion_index_range hg hs)).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← forall_equiv_iff_forall_range (Equiv.refl (Fin (m a))), ← up_eq_lift2,
    realize2, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem computablePred_standard_certificate {β : α → AlgNumbers} (hβ : Computable β) : ComputablePred fun a =>
    (certificateOfLists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).IsValidCertificate2 ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_certificate_denominator hg hk)
  have μ {l : α × ℕ → AlgNumbers} (hl : Computable l) := pred_comp D.adjoinMem2 (pair2 (hβ.comp .fst) hl)
  have z := pred_exists_mem_list (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (pred_and (pred_list_mem .snd (hC.comp .fst))
    (computablePred_lift_eq_zero (hg.comp .fst) (hk.comp .fst) .snd)) (computable_torsion_index_range hg hk)
  have o := computablePred_forall_mem_list (μ (list_get_default (hO.comp .fst) .snd (const 0))) (computable_list_range4 hm)
  have f := computablePred_forall_mem_list (computablePred_forall_mem_list (pred_comp D.adjoinMem2 (pair2 (hβ.comp (toPaired .fst))
    (list_get_default (snd .fst) .snd (const 0)))) (computable_list_range4 ((pow hm (computable_relation_degree hg hk)).comp .fst))) hF
  refine (pred_and (pred_and z (pred_comp D.table (pair2 (pair2 hg (pair2 N (computable_certificate_denominator hg hk))) hW))) (pred_and (pred_and
    (computablePred_value_table_span_eq D hg hk hm N T hC hW hV) (computablePred_span_relation D hg hm T (computable_relation_degree hg hk) hV hF))
      (pred_and (pred_and o f) (pred_and (computablePred_origin_compatibility hg (mul (const 2) hk) hm N T hW hV hν hO) (pred_and
        (computablePred_parity_padic_bounds D hg hn hν) (computablePred_bounded_ratio D hg hk hm hn
          (mul (const 4) (computable_certificate_denominator hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← exists_equiv_iff_exists_range (torsionIndexEquiv _ _), ← forall_equiv_iff_forall_range finFunctionFinEquiv,
    ← forall_equiv_iff_forall_range (Equiv.refl (Fin (m a))), ← up_eq_lift2]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, hPairRight2⟩, hRemaining, p⟩ => ⟨fun e => p₂ (by simp [certificateDenominator, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 hPairRight2⟩, hRemaining, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [certificateDenominator, relationDegree2, h.ne_zero], by omega, dvd_mul_right _ _, h.is_theta_value_table⟩,
        ⟨h.hSpan35, h.kernel⟩, ⟨h.hLattice10.1, List.forall_mem_map.1 h.hLattice10.2⟩,
        h.zero, h.separation2, h.exists_exceptional_primes_of_discr⟩⟩

end PeriodLatticeRealization.ComputableFormRepresentationBound
