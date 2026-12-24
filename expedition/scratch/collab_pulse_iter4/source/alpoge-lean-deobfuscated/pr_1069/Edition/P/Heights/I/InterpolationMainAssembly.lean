/- Reading edition
Shows that two determining point sets yield equivalent vanishing conditions and bounds
heights of scaled tensor monomials. Combines many stated hypotheses, including finite
determining sets in boxes, to obtain the final conclusion.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.I.InterpolationDeterminantArgument
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace CanonicalHeights2.P.InterpolationDeterminantArgument

theorem htPos2 {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem corresponds_and_height_tensor_le (hk : ProjectiveHeightLaws) {ι : Type} [Fintype ι] {k : GroundField} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : Corresponds k u) (hWitness : Corresponds k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : Corresponds k (fun l => c * toTensor2 (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v) (j l)) ∧ ht (fun l => c * toTensor2 (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, partner3, d, d0, rfl⟩ := hu
    obtain ⟨y', hyMem, d', hdMem, rfl⟩ := hWitness
    refine ⟨fun l => toTensor2 (degree_le_of_bounded_shear a y) (degree_le_of_bounded_shear b y') (j l), fun l => mul_mem (prod_mem fun s _ => partner3 _) (prod_mem fun s _ => hyMem _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ hdMem), funext fun l => ?_⟩
    simp only [toTensor2, degree_le_of_bounded_shear, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → degree_le_of_bounded_shear e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * toTensor2 (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v) (j l)) u).2.1 (fun l => toTensor2 (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (toTensor2 (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v)) fun l => toTensor2 (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (degree_le_of_bounded_shear a u) (degree_le_of_bounded_shear b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (vanishing_on_generated_subgroup : BihomogeneousVanishingPropagation) (exists_bounded_related_representative : CommonEvaluationBasisExists) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : BiquadraticMatrix ι} (hAssign : ProjectiveAdditionLaw x L) {S : Set T}
    (dense : ∀ b, b ∈ valClosure x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ boundedSignedSums S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ homogeneousMonomialSpan e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ homogeneousMonomialSpan e x, (∀ a ∈ boundedSignedSums S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ degree_le_of_bounded_shear e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, degree_le_of_bounded_shear]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ toTensor2 (degree_le_of_bounded_shear e (x a)) (degree_le_of_bounded_shear 0 (x a)) = p ⬝ᵥ degree_le_of_bounded_shear e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, toTensor2, degree_le_of_bounded_shear]
    have := vanishing_on_generated_subgroup ι ι T x x L L e 0 (fun J => p J.1) S hAssign hAssign fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := exists_bounded_related_representative T _ _ _ univ (htPos2 _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end CanonicalHeights2.P.InterpolationDeterminantArgument
open CanonicalHeights2 CanonicalHeights2.P.InterpolationDeterminantArgument

theorem CanonicalHeights2.P.conclusion_of_combined_inputs (slot_degree_growth_bounds : TowerGrowthBounds) (hk : ProjectiveHeightLaws) (ql : QuadraticHeightLaws) (mod : DefiningMatrixHeightBound) (height_comparison_of_addition_law : CanonicalHeightComparison) (vanishing_on_generated_subgroup : BihomogeneousVanishingPropagation) (extended_group_law_consequences : SubgroupClosureAndRationality) (hDoublingSpan : DoublingEvaluationSpanFormula) (exists_bounded_related_representative : CommonEvaluationBasisExists) (coordinate_growth_and_slow_step : HilbertFunctionGrowthBounds) (reductionDefect : DiagonalProductLogRatioBound) (matrix_construction_of_height_formula : SectionDefectHeightBounds) : CanonicalHeights2.GeneratingHeightLowerBound := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, ht0, hS, hU⟩ hTSpec dense
  obtain ⟨L, G, eq, hGProp, -⟩ := mod ι T D k R β x ξ τ M
  have hQl := ql T _ (height_comparison_of_addition_law ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, hCZeroNe, ex⟩ := eq.exact
  have hAssign : ProjectiveAdditionLaw x (c₀ • L) := M.ext _ ex
  have hSupported6 : ∀ i, Support2 k ((c₀ • L) i) := fun i j => mul_mem hCZeroNe (eq.hSupported6 i j)
  generalize c₀ • L = L' at hAssign hSupported6
  have expand_local_factors : HasRowSpanning x (slotDegree 2 R) := hDoublingSpan ι T D k R β x ξ τ M
  have c1 := slot_degree_growth_bounds.2.1 2 R
  have hTrans := (slot_degree_growth_bounds.2.2.1 2 R _ le_rfl).trans (slot_degree_growth_bounds.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize slotDegree 2 R = C at expand_local_factors c1 hTrans
  generalize slotDegree 4 R = slotDegreeExponent at hTrans ⊢
  have hBoundTrans := (pow_four_le_tower_factorial (by omega)).trans hTrans
  clear hTrans
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have hZGe : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have hFinrankLe : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, hJBound, hN, hK⟩ := exists_interpolation_parameters R C Z (by omega) c1 hZGe
  have hCardLe : card ι ≤ R := by omega
  obtain ⟨hGrowthPair, finrank_le_add_of_kernel_injection⟩ := coordinate_growth_and_slow_step ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J hAssign.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := finrank_le_add_of_kernel_injection one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) hCardLe).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := expand_local_factors ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have hSuccMulLe : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans hJBound
  generalize 4 ^ ν = s at hJBound hN hK hr hc s0 hSuccMulLe
  have hSumLe : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc hSumLe
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, hWidthBound, hWFinite, hWSpec⟩ := den vanishing_on_generated_subgroup exists_bounded_related_representative hAssign dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ slotDegreeExponent :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hCardLe)) 2).trans ((hK _ hSumLe).trans (Nat.pow_le_pow_right (by omega) hBoundTrans))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = determiningSetScale at hWidthBound n1
  generalize 2 ^ ν = n at hc n1 n0
  have hNSqLe : ((n : ℝ) * determiningSetScale) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ Corresponds k (x a) :=
    ⟨{ carrier := {a | Corresponds k (x a)}
       add_mem' := fun a b => ((extended_group_law_consequences ι T x L' hAssign).2 k hSupported6 _ _ a b).1
       zero_mem' := hGProp
       neg_mem' := fun a => by
         have := ((extended_group_law_consequences ι T x L' hAssign).2 k hSupported6 _ _ hGProp a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, Corresponds k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have hSmallBound := hQl.2.2 S determiningSetScale t t0 (fun b hb => (hS b hb).2) a (hWidthBound ha)
    have hNatBound := hQl.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at hNatBound
    obtain ⟨l, -, hl, rfl⟩ := hWidthBound ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have hSqLe : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have hChain := (mul_le_mul_of_nonneg_left hSmallBound (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right hSqLe (by positivity))
    rw [← mul_assoc, ← mul_pow] at hChain
    linarith [hU (n' • l.sum)]
  have hXProp : spanProductsNonzero x := span_products_nonzero_of_prime_vanishing M.right_base_of_compatible_forms.exists_torsion_mul_eval_ne_zero
  obtain ⟨i0, partner3, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have hColNe : (fun z => x z i0) ≠ 0 := by simpa using hGramZero2 x M.right_base_of_compatible_forms.lin ne.symm 0
  have hDiffMem : ∀ d : Q, (fun z => x z partner3 - d * x z i0) ∈ homogeneousMonomialSpan 1 x := fun d => by
    have := (homogeneousMonomialSpan 1 x).sub_mem (coord_mem_monomialSpan_one partner3) ((homogeneousMonomialSpan 1 x).smul_mem d (coord_mem_monomialSpan_one i0))
    exact this
  obtain ⟨φ, v, hWitness⟩ := exists_embedding_absval_algClosure
  have hKBound := fun d : Q => mul_pow_mem_and_ne_zero hXProp (hDiffMem d) (coord_mem_monomialSpan_one i0) K0
  rw [hK0] at hKBound
  obtain ⟨p, -, ρ, hForget, hAInvariant, hRhoSpec⟩ := exists_radius_separating_two_large_sets {a ∈ W | x a i0 ≠ 0} (hWFinite.subset fun a m => m.1) (fun a => φ (x a partner3 / x a i0))
    (fun Y => ∃ g ∈ homogeneousMonomialSpan (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (hKBound 0).1, (hKBound 0).2 (hGramZero2 x M.right_base_of_compatible_forms.lin ne 0) hColNe, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (hKBound (x p partner3 / x p i0)).1, (hKBound _).2 (hGramZero2 x M.right_base_of_compatible_forms.lin ne _) hColNe, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 hBounds26 using hY
    have q := mul_prod_mem_and_ne_zero hXProp (coord_mem_monomialSpan_one i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 hColNe g2 (hWSpec _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (hBounds26 o a ho))
  replace hAInvariant := fun g m q => by_contra fun q' => hAInvariant ⟨g, m, q', q⟩
  replace hRhoSpec := fun g m q => by_contra fun q' => hRhoSpec ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', hZMem, hZPrimeMem, d1, d2, sp⟩ := exists_bounded_related_representative T _ _ _ _ (htPos2 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => hAInvariant g (hc.le m)) fun g m => hRhoSpec g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := exists_matrices_for_eval_ratio_pow hXProp (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (hDiffMem (x p partner3 / x p i0)) (coord_mem_monomialSpan_one i0) hColNe (fun g m => sp g (hc.ge m))
    fun g m q => hRhoSpec g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a partner3 - x p partner3 / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a partner3 / x a i0) - φ (x p partner3 / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, hWitness, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) partner3 - x p partner3 / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (hZPrimeMem q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (hZPrimeMem q).1.2 _
  have up : ∀ q, v (((x (z' q) partner3 - x p partner3 / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (hZPrimeMem q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hZPrimeMem q).2.2 _
  have E := reductionDefect v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (homogeneousMonomialSpan k' x)) ((ρ ^ (A * s)) ^ finrank Q (homogeneousMonomialSpan k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (hZPrimeMem q).1, (hZPrimeMem q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (hZPrimeMem q).2, (hZPrimeMem q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := pairing5 I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have hDetNe : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      orthogonalityDefect v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have hBounds26 := fun q => corresponds_and_height_tensor_le hk (hAssign.ne _) (hAssign.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((matrix_construction_of_height_formula k r Z _ fd hFinrankLe d fun q => (hBounds26 q).1).2 φ v hWitness).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (hBounds26 q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast hSuccMulLe
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ spanRank2 (k' + A * s) x univ := by
    have a := finrank_span_comp_le (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w partner3 / x w i0) - φ (x p partner3 / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (hZMem.trans_le a).trans (finrank_span_comp_le (fun w (z : (univ : Set T)) => degree_le_of_bounded_shear (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : spanRank2 k' x univ ≤ finrank Q (homogeneousMonomialSpan k' x) := by
    have a := finrank_span_comp_le (fun w z => degree_le_of_bounded_shear k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have hGrowthFst := (hGrowthPair k').1
  refine fin hForget (hGrowthFst.trans_le r2) (by omega) ((r1.trans ((hGrowthPair _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hCardLe).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hSumLe) R)))).trans_lt hN) hJBound s0 hZGe hA le_rfl (hDetNe z (fun q => (hZPrimeMem q).1.1.1) d1) (hDetNe z' (fun q => (hZPrimeMem q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
