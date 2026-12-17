/- Reading edition
Studies subspaces stable under a Cartan-type system, showing such elements commute,
diagonalize with weight eigenvalues, and that stable subspaces contain basis vectors of
nonzero weight, yielding adapted chart existence.
-/

import P.PureShimura.C.CentralizerKernelsAndProjections
import P.PureShimura.B.BruhatDecompositionViaMonomialElements
import P.PureShimura.E.EigenvectorsAndFixingAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix Complex PureShimura2.LatticeModel PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
section
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} (σ : Std H) {V W : Submodule ℂ (Vec2 n ℂ)} {a : Vec2 n ℂ} {i j : Fin n}
theorem single_of_weight_zero (h : H.wt i = 0) : IsZeroWeightSupported H (Pi.single i 1 : Vec2 n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem ad_commute_of_systems {z : Vec2 n ℂ} (h : IsZeroWeightSupported H a) (k : IsZeroWeightSupported H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((TriBits.ad_apply_eq_sum a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := eq_and_wt_ne_zero_of_structureConst (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem exists_cartan_diagonal_ad (k : Fin l) : ∃ h, IsZeroWeightSupported H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (exists_constant_bound σ ℂ).tripleUltrafilter (ad_degree_commutator (Pi.single k 1))
  exact ⟨h, fun i c => (exists_constant_bound σ ℂ).apply_eq_zero_of_ad_mem (e ▸ degree_mem_weightZero _) c, e.symm.trans (by simp [degree4])⟩
theorem projective_chart_result_of_embedding (st : ∀ h, IsZeroWeightSupported H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, b1, b2, first_index_card_le_two_pow_T⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, b1, b2, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, first_index_card_le_two_pow_T⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := exists_cartan_diagonal_ad σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b b1) (V.smul_mem (H.wt j k : ℂ) b1), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [b2]; ring, sub_self _, by rw [first_index_card_le_two_pow_T r p q]; ring]
theorem single_mem_of_stable_nonzero_weight (st : ∀ h, IsZeroWeightSupported H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, b1, b2, first_index_card_le_two_pow_T⟩ := projective_chart_result_of_embedding σ st m i
  refine (V.smul_mem_iff (b2 ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp b1)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, first_index_card_le_two_pow_T j fun f => d (H.one i j f.symm w).symm]
theorem indicator2 (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := of_equiv2 σ i
    obtain ⟨μ, ν, r⟩ := σ.coordStepRel_spec (co _ m i (by simp)).1 o
    obtain ⟨b, b1, b2⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem b1
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.minimalBreakpoints (exists_constant_bound σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (single_mem_weightSpace2 b)
      rw [r.z (ad_single_mem_weightSpace_add (single_mem_weightSpace2 b) r.hSum8) (.inl (by omega)), ad_mul_vec_antisymm _ (Pi.single b 1), z] at this
      simpa [b2.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b b1 _ m) d f).2 ?_
    rw [H.inducedMap b i d (by simpa [coeff_operator_eigen_eq] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem localShiftPoint (hbStep : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (hContains3 : ∀ h, IsZeroWeightSupported H h → h ∈ W) (ce : ∀ z, IsZeroWeightSupported H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ killingMatrix2 H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : AuxVar2 l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (Vec2 n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ killingMatrix2 H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (killingMatrix2 H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have hAdPreservesP : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← killing_ad_mulVec_left, (hP v).1 p _ (hbStep a m b q)]
  have hSingleMemW : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => hContains3 _ (single_of_weight_zero w)) (single_mem_of_stable_nonzero_weight σ (fun h c => hbStep h (hContains3 h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → killingMatrix2 H.L R i j = 0 := fun R _ i j e => by
    have := killing_eq_trace_ad_mul (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => mul_mem_graded_of_add_mem (S'' := {H.wt i + H.wt j}) (ad_single_mem_graded (S := {H.wt i}) rfl)
      (ad_single_mem_graded (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have hWeightNeZeroAndSingleMemP : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (single_mem_of_stable_nonzero_weight σ (fun h c => hAdPreservesP h (hContains3 h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, b1, b2, first_index_card_le_two_pow_T⟩ := projective_chart_result_of_embedding σ (fun h c => hAdPreservesP h (hContains3 h c)) m i
    refine mul_ne_zero c0 e (b2.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (exists_constant_bound σ ℂ).killingMatrix2.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 b1 _ (hContains3 _ (single_of_weight_zero q))))
      fun q => show ∑ r, killingMatrix2 H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (first_index_card_le_two_pow_T r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (hContains3 _ (single_of_weight_zero w))) ▸ hSingleMemW a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(hWeightNeZeroAndSingleMemP a m.2 i e).1, hSingleMemW a m.1 i e, (hWeightNeZeroAndSingleMemP a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨hbStep a m v p.1, hAdPreservesP a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.real_taggedIndex.killingMatrix2) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have hKillingPairEqAdSum : ∀ u, u ⬝ᵥ killingMatrix2 H.L ℂ *ᵥ permutationTags z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show killingMatrix2 H.L ℂ = (killingMatrix2 H.L ℝ).map ofReal from (TriBits.killingMatrix_map2 ofRealHom).symm, ← complexify_mulVec2, hz]
      simp only [TriBits.ad_apply_eq_sum, dotProduct, permutationTags, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have hZCondition : IsZeroWeightSupported H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.real_taggedIndex.killingMatrix2) (a₁ := HasIntegralGrading H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, killing_commute_zeroProj, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.inducedMap _ _ _ f))).symm])) j
      rwa [HasIntegralGrading, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have hTagsCondition := ce (permutationTags z) (fun j w => ofReal_eq_zero.2 (hZCondition j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← killing_ad_mulVec_left, hKillingPairEqAdSum, ad_bracket_eq_commutator]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.ratio_scalar_descends hZCondition
    have hTraceSumZero := (hKillingPairEqAdSum (permutationTags z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (hTagsCondition _ ((hR r).1 o).1)) r)
    rw [killing_eq_trace_ad_mul, ad_complexify, e, degree4, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at hTraceSumZero
    norm_cast at hTraceSumZero
    obtain rfl : z = 0 := σ.real_taggedIndex.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 hTraceSumZero a (Finset.mem_univ a))).trans diagonal_zero))
    refine indicator2 σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := exists_cartan_diagonal_ad σ k
    have := hKillingPairEqAdSum h
    simp only [f, diagonal_apply_eq, show permutationTags (0 : Vec2 n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, hSingleMemW a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, hWeightSumEq⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := of_equiv2 σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := of_equiv2 σ i
  exact indicator2 σ hWeightNeZeroAndSingleMemP _ M rfl (fun r q => hAdPreservesP _ (m1 r q)) j (op i j o u) (by rw [hWeightSumEq, add_comm, o])
end
variable {D : Datum2} {s : TaggedSlotIndex} {E : Frame2 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : Vec2 D.n ℝ}
theorem coefficientSpace.hSignSq (h : coefficientSpace E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ permutationTags b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ permutationTags b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((ad_bracket_eq_commutator y b).symm.trans (by rw [e, ad_zero]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (LinearGroup.SpecialPointFixing.fiberPerm (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(ad_transpose_killing (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (killingMatrix2 D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.ad_intertwine3, ad_complexify, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.e_mul_s_mul, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (hSignSq : FiniteGrowthAlgebra.tripleNormLimit) {z : Vec2 s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (scaledGradingVec s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), isWeightTriangular s.H s.μ q ∧
      ∀ v, IsZeroWeightSupported s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, hSignSq⟩ := hSignSq _ _ s.H s.hH.1
  obtain ⟨-, s2, hSubspaceBound⟩ := hSignSq ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := exists_factorial_threshold s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [K_eq_G_top γ.two] at h1
  obtain ⟨-, i, i'⟩ := inv_mem_and_mul_inv s.hH.1 h1
  have hm : harm _ h := (isLatticeAutomorphism_of_mem_group h1).1.2
  have k : ∀ v, IsZeroWeightSupported s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.monoElt, ad_commute_of_systems h2 d, mulVec_zero]
  have u := (hm.mul (torusElt_preserves_bracket s.μ γ.two.unit)).mul (hm.inv2 i)
  obtain ⟨w, hWidthBound, hIterateBound⟩ := hSubspaceBound _ (torusElt_mem_T s.μ trivial trivial) _ (γ.tor u (mul_inv_pair (mul_inv_pair i ((tensorPow_mul _ _ _).trans (by
    rw [mul_inv_cancel, tensorPow_one]))) i') (γ.perm_apply_eq_of_fixes_torsion u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ HasIntegralGrading s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [scaledGradingVec, ad_smul, TriBits.TaggedIndex.ad_gradingElement, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.scale2 s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ HasIntegralGrading s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ HasIntegralGrading s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨index, j, j'⟩ := inv_mem_and_mul_inv s.hH.1 hWidthBound.1
  obtain ⟨-, ω, o, -⟩ := γ.mem_goodSet_of_mem_N hWidthBound
  refine ⟨w⁻¹ * h, mul_mem index h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.scale2 s.μ γ.two.unit = s.H.scale2 s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, hIterateBound, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [Transfer4.WeightedLieData.scale2, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem adapted_chart_exists (hSignSq : FiniteGrowthAlgebra.tripleNormLimit) : AdaptedChartExistence := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := exists_iterated_contraction p
  have a := (hRelation3 s).neg2.exp_isLatticeAutomorphism l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := SecondAuxIndex.upper_le_G ((mem_upper_iff_homogeneous (ν := s.μ) (exists_constant_bound s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ FiniteGrowthAlgebra.TaggedSlotIndex s.H ℂ (affineLineGrading (⊤ : AuxVar2 s.l) s.μ 0) := ad_mem_graded_of_support fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (mul_mem_graded_of_add_mem this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := TriBits.inv10 f (TriBits.bounded_det2 a)
  have p₁ := frame_mul_automorphism p (TriBits.nonsing_inv a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := productCoeff_zero_iff2.1 p₁
  obtain ⟨b, b1, b2, first_index_card_le_two_pow_T⟩ := curve_point_gives_solution g
  obtain ⟨q, hqSpec, hScalarFormula, hDeltaLe⟩ := tor hSignSq (h.hSignSq m b2) fun v c => by
    rw [← one_mulVec (scaledGradingVec s), ← nonsing_inv_mul _ (TriBits.bounded_det2 a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.e_mul_s_mul v, ← h.ad_intertwine3]
    exact (congrArg _ (first_index_card_le_two_pow_T _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (inv_mem_and_mul_inv s.hH.1 hqSpec).2.1
  have h' := h.isAut_unipotent_real (isLatticeAutomorphism_of_mem_group hqSpec).1.2 i
  have c : ∀ z, IsZeroWeightSupported s.H z → (S * q⁻¹) *ᵥ z ∈ degreeBlock U := fun z c => (first_index_card_le_two_pow_T _ (by
    rw [← mulVec_mulVec, h.as, hDeltaLe _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := frame_mul_automorphism p₁ (isLatticeAutomorphism_of_mem_group hqSpec).1 hScalarFormula
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem hqSpec (inv_mem_and_mul_inv s.hH.1 k).1, TriBits.isWeightTriangular_mul hScalarFormula f', (fun (F : Frame2 s D) T (h' : coefficientSpace F T) (p₂ : productCoeff s F 0 y)
    (c : ∀ z, IsZeroWeightSupported s.H z → T *ᵥ z ∈ degreeBlock U) => show ∃ Λ, IsAdaptedChartData s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ degreeBlock U, F *ᵥ v ∈ (adKernelInvariantSubmodule U t y).map F.mulVecLin := fun v c => ⟨v, mem_partialHom_iff_genericFiber.2 (mem_genericFiber_of_mem_block g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := localShiftPoint s.hH.1 (W := (adKernelInvariantSubmodule U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, ad_mem_of_mem2 g c d, h'.ad_intertwine3 a b⟩) (fun z d => h'.e_mul_s_mul z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.e_mul_s_mul z, ← h'.ad_intertwine3, ad_eq_zero_of_centralizes g (c z d) (fun v w => eq_zero_of_killing_orthogonal2 (compatible_of_admissible g.1) (map_mem_of_generators_mem2 (mulVecLin _) (fun x j =>
        (congrArg (· ∈ degreeBlock U) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal _ x)).mpr (cast_mem_span_of_mem (realSpan_isSub g.1.2.1 _ (cast_mem_realSpan w) x j))) (c z d)) fun v' w' => ?_)
          (mem_partialHom_iff.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (cast_mem_span_of_mem (cast_mem_realSpan w'))) _ (u _ (cast_mem_span_of_mem (cast_mem_realSpan w))), killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, (ext_iff_mulVec.2 fun x => by
        rw [h'.haStep, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.ad_intertwine3, h'.e_mul_s_mul]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' mem_partialHom_iff_genericFiber.symm) (hΛ z)⟩

end PureShimura2.TangentSymplecticCorrespondence.Q
