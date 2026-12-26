/- Reading edition
Shows orbit points stay in the algebraic closure of later iterates, characterizes equal
images by polynomial relations, and finds distinct preimages with equal ideals when
iterate degrees are large.
-/

import P.AdditionalResults.T.TranscendenceClosureAndGenericSpecialization
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra Qbar Ω]
theorem range_subset_closure_iterate (dom : MapAlgebraicOverSource) [IsAlgClosed Ω] {f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N} {j n : ℕ} {a : Fin N → Ω} (h : withinBounds f j n a) :
    range a ⊆ valClosure (range (shiftedOrbit f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact mem_closure_iff_is_algebraic_adjoin.2 (h.iterComp.2 ▸ dom N _ Ω a h.iterComp.1 l)
theorem range_sumElim_subset_closure {ξ η compositeMap η' : Fin N → Ω} (a : range ξ ⊆ valClosure (range compositeMap)) (b : range η ⊆ valClosure (range η')) :
    range (Sum.elim ξ η) ⊆ valClosure (range (Sum.elim compositeMap η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (generated_closure_mono subset_union_left)) (b.trans (generated_closure_mono subset_union_right))
theorem mem_field_of_unique_preimage (fix : GaloisFixedDescent) [IsAlgClosed Ω] (F : IntermediateField Qbar Ω) {g : ArithmeticBackground.HomogeneousSelfMap Qbar N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → defectIdeal Qbar (Sum.elim x y') = defectIdeal Qbar (Sum.elim x y) → act2 g y' ≠ act2 g y) (m1 : ∀ l, x l ∈ F)
    (hMemF4 : ∀ l, act2 g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[Qbar] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars Qbar).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (hMemF4 s)))
    · rw [← defect_ideal_le_comp φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [act2, den, ← aeval_affineComponent, aeval_comp_alg_hom, map_div₀]
  exact hu ▸ u.2
theorem exists_collision_of_large_degree (deg : DegreeBoundOfNonAlgebraic) (dom : MapAlgebraicOverSource) (fix : GaloisFixedDescent) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (f f' : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → filtrationScore S T → withinBounds f j a ξ →
    withinBounds f' j a η → Top S (Sum.elim (shiftedOrbit f j ξ a) (shiftedOrbit f' j η a)) → N < growthRate Qbar (Sum.elim (shiftedOrbit f j ξ a) (shiftedOrbit f' j η a)) →
    T ^ c < (iterComp f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ shiftedOrbit f' j η i ∧
      defectIdeal Qbar (Sum.elim (shiftedOrbit f j ξ i) η') = defectIdeal Qbar (Sum.elim (shiftedOrbit f j ξ i) (shiftedOrbit f' j η i)) ∧
      act2 (f' (j + i)) η' = act2 (f' (j + i)) (shiftedOrbit f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have hAdjoinMem : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin Qbar (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have hAdjoinMem2 : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin Qbar (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, shiftedOrbit f' j η i l ∈ IntermediateField.adjoin Qbar (range ξ ∪ range (shiftedOrbit f' j η (i + 1))) := by
    exact fun i hi l => mem_field_of_unique_preimage fix _ (H i hi) (iterate_mem_of_mem hAdjoinMem2 f j i) hAdjoinMem (IntermediateField.isAlgebraic_adjoin_iff.2
      (mem_closure_iff_is_algebraic_adjoin.1 (generated_closure_mono subset_union_right (mem_closure_iff_is_algebraic_adjoin.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin Qbar (range ξ ∪ range (shiftedOrbit f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => hAdjoinMem
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 hAdjoinMem2)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (shiftedOrbit f j ξ a) η (IntermediateField.adjoin Qbar (range ξ)) h d o'.iterComp.1 (o'.iterComp.2 ▸ t)
    (iterate_mem_of_mem (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => mem_closure_iff_is_algebraic_adjoin.1 (closure_subset_closure_of_subset (range_subset_closure_iterate dom o) (mem_closure_of_mem_adjoin5 hx))) ?_ ?_)
  · rw [o'.iterComp.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.iterComp.2]
    by_contra! k
    refine r.not_ge ((rank_le_of_range_subset_closure (z' := shiftedOrbit f j ξ a) ?_).trans (by simpa using rank_le_card2 (shiftedOrbit f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (subset_closure2 _) (range_subset_iff.2 fun l => mem_closure_iff_is_algebraic_adjoin.2 (k l))
def rel (g : ArithmeticBackground.HomogeneousSelfMap Qbar N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) Qbar :=
  rename (Sum.inl ∘ Sum.inr) (affineComponent g l.succ) * rename Sum.inr (affineComponent g 0) -
    rename (Sum.inl ∘ Sum.inr) (affineComponent g 0) * rename Sum.inr (affineComponent g l.succ)
theorem aeval_rel_eq_zero_iff {g : ArithmeticBackground.HomogeneousSelfMap Qbar N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ act2 g (z ∘ Sum.inl ∘ Sum.inr) = act2 g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, aeval_affineComponent, funext_iff, act2, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem den_ne_zero_of_ideal_le {ι Ω' : Type} [Field Ω'] [Algebra Qbar Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : defectIdeal Qbar z' ≤ defectIdeal Qbar z)
    (e : Fin N → ι) {g : ArithmeticBackground.HomogeneousSelfMap Qbar N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← aeval_affineComponent, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem defectIdeal_comp_le {ι κ Ω' : Type} [Field Ω'] [Algebra Qbar Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : defectIdeal Qbar z' ≤ defectIdeal Qbar z)
    (e : κ → ι) : defectIdeal Qbar (z' ∘ e) ≤ defectIdeal Qbar (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem range_subset_closure_of_action_eq (dom : MapAlgebraicOverSource) [IsAlgClosed Ω] {g : ArithmeticBackground.HomogeneousSelfMap Qbar N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : act2 g (z ∘ Sum.inl ∘ Sum.inr) = act2 g (z ∘ Sum.inr)) : range z ⊆ valClosure (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact subset_closure2 _ ⟨i, rfl⟩
  · exact closure_subset_closure_of_subset (range_subset_iff.2 fun s => mem_closure_of_mem_adjoin5 (e ▸ iterate_mem_of_mem (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (mem_closure_iff_is_algebraic_adjoin.2 (dom N g Ω _ b l))
theorem exists_distinct_preimage_specialization (int : GenericIntegralityTransfer) (dom : MapAlgebraicOverSource) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (g : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type)
    [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : BinaryPolynomial2 N), 2 ≤ T → filtrationScore S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    defectIdeal Qbar (Sum.elim ξ η') = defectIdeal Qbar (Sum.elim ξ η) → act2 g η' = act2 g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : BinaryPolynomial2 N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ act2 g b = act2 g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := den_ne_zero_of_ideal_le i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra Qbar K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (affineComponent g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, aeval_affineComponent, den]
  have hEquivEval := (aeval_rel_eq_zero_iff (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, hRhoSpec⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (totalDegree_rename_mul_le (totalDegree_affineChart_le _ _) (totalDegree_affineChart_le _ _) _ _)
          (totalDegree_rename_mul_le (totalDegree_affineChart_le _ _) (totalDegree_affineChart_le _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), hEquivEval s], fun Ω' _ _ _ z o k =>
      (rank_le_of_range_subset_closure (range_subset_closure_of_action_eq dom (den_ne_zero_of_ideal_le k Sum.inr y') ((aeval_rel_eq_zero_iff (den_ne_zero_of_ideal_le k (Sum.inl ∘ Sum.inr) y) (den_ne_zero_of_ideal_le k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (defectIdeal_comp_le k Sum.inl)).trans (rank_le_of_range_subset_closure ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (subset_closure2 _))))⟩
    (range_subset_closure_of_action_eq dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (totalDegree_affineChart_le g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k hKeyRel => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := exists_valuation_specialization3 j
  obtain ⟨hImageMem, hImageEq⟩ := hRhoSpec O r P m (by rwa [← e'] at k)
  have hDefect := P.defectIdeal hImageMem
  have hRXi : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at hImageEq hDefect
  have hEvalNe := (ev Qbar a b (r ∘ η')).symm.trans_ne hImageEq
  have hFactorNe := right_ne_zero_of_mul (left_ne_zero_of_mul hEvalNe)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul hEvalNe (by rw [k, sub_self]), i ▸ hRXi ▸ P.ideal_le_reduction_pair (fun s => m (.inl s)) fun s => hImageMem (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul hEvalNe), hFactorNe, (aeval_rel_eq_zero_iff (z := Sum.elim (Sum.elim a b) (r ∘ η')) hKeyRel hFactorNe).1 fun s => hDefect (hEquivEval s)⟩

end SupplementaryConditions.K
