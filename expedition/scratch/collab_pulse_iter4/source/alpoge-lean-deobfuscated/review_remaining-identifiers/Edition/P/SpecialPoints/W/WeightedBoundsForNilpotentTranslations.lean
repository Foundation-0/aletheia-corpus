/- Reading edition
Combines single direction weight estimates and compatible sl2 triples to obtain bounded
integral basis changes for translations by nonnegative imaginary parameters.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.N.NilpotentSumAndKillingMatrixEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.NilpotentOrbitEstimates
open PureShimura2 PureShimura2.Datum2 PureShimura2.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : Datum2} {N : Fin a → Vec2 D.n ℚ} {R : ℕ} {x y y' w : Vec2 D.n ℝ}

theorem ad_complex_nilpotent_sum (z : V a) : ad D.L ℂ (coordVal N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [coordVal, ad_sum, ad_smul]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, permutationTags, countable_algebraicClosure_rat, Matrix.sum_apply]
theorem hEstimate13 (h : BoundedNilpotentFamily R N) (z z' thirdVec : V a) : ad D.L ℂ (coordVal N z) * ad D.L ℂ (coordVal N z') * ad D.L ℂ (coordVal N thirdVec) = 0 := by
  simp only [ad_complex_nilpotent_sum, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : BoundedNilpotentFamily R N) (z z' : V a) : D.e2 (coordVal N (z + z')) = D.e2 (coordVal N z) * D.e2 (coordVal N z') := by
  have k : Commute (ad D.L ℂ (coordVal N z)) (ad D.L ℂ (coordVal N z')) := by
    rw [ad_complex_nilpotent_sum, ad_complex_nilpotent_sum]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, (h.2.2 i j i).1, ad_zero])
  show quadraticExp _ = quadraticExp _ * quadraticExp _
  rw [← truncExp_add_of_commute k (hEstimate13 h _ _ _) (hEstimate13 h _ _ _)]
  simp only [ad_complex_nilpotent_sum, Pi.add_apply, add_smul, sum_add_distrib]
theorem composeLeft (h : BoundedNilpotentFamily R N) (hx : x ∈ D.X) {z z' : V a} (t : D.IsAdjointDomainShift (coordVal N z) x y) : D.IsAdjointDomainShift (coordVal N z') y y' ↔ D.IsAdjointDomainShift (coordVal N (z' + z)) x y' := by
  have hCubeZeroConsequence := fun z => (domain_automorphism_properties3 D).1 (coordVal N z) ((pow_three' _).trans (hEstimate13 h z z z))
  have := (((domain_automorphism_properties3 D).2.2 x hx).2.2.2 _ y (hCubeZeroConsequence z) t).2.1 _ y' (hCubeZeroConsequence z')
  rwa [← add h] at this
theorem translate_zero_self (hx : x ∈ D.X) : D.IsAdjointDomainShift (coordVal N 0) x x := ⟨hx, by simp [coordVal, e2, ad_zero]⟩
theorem ex (h : BoundedNilpotentFamily R N) (hOrderAux : ∀ j, SlotIndex (countable_algebraicClosure_rat (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.IsAdjointDomainShift (coordVal N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, translate_zero_self hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := hOrderAux j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (composeLeft h hx t).1 (by simpa [coordVal, Pi.single_apply] using t')⟩
theorem zLast (c : ℂ) (r : Fin a → ℝ) : (coordVal N fun j => c * r j) = c • permutationTags (U (countable_algebraicClosure_rat ∘ N) r) := funext fun i => by
  simp [coordVal, U, permutationTags, mul_sum, mul_assoc]
theorem real_translation_iff_imaginary_sum {r : Fin a → ℝ} : ImaginaryOrbitRelation (countable_algebraicClosure_rat ∘ N) r x y ↔ D.IsAdjointDomainShift (coordVal N fun j => I * r j) x y := by rw [zLast, ImaginaryOrbitRelation]
theorem quadratic_form_le_pow_mul_norm_sq (l : D.n ≤ X) (h : Control X k (D.twistedKillingForm y)) (v : Vec2 D.n ℂ) : supportFiltration D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem hermitian_form_real_cast : supportFiltration D y (permutationTags w) = w ⬝ᵥ D.twistedKillingForm y *ᵥ w := by rw [supportFiltration, ← complexify_mulVec2]; simp [dotProduct, permutationTags]
theorem hsCompat (k1_2 : AdjointPairs) (s1 : WeightedSlTwoNormEstimate) (g : ActionDatum D R) (r : R ≤ X) {e h f : Vec2 D.n ℝ} (hSplit19 : IsSplitGadget e h f) (hSlot3 : SlotIndex e) (n1 : ‖e‖ ≤ X) (neg_one_zpow_mul_self3 : ‖h‖ ≤ X)
    (hSubLe7 : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : Control X 5 (D.twistedKillingForm x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.IsAdjointDomainShift (I • permutationTags (t • e)) x y) {c : ℤ} (hWeight14 : HasAdjointWeight h c w)
    (hPeriod2 : commonBound X 1 w) : (w ⬝ᵥ D.twistedKillingForm y *ᵥ w) * (1 + t) ^ c ≤ slotDegree 6 X := by
  rw [show I • permutationTags (t • e) = (I * t) • permutationTags e from funext fun i => by simp [permutationTags, mul_assoc]] at tr
  have b : ScaleAtLeast65536 X := le_trans g.scaleChain.1 r
  have hXLePowEight : X ≤ X ^ 8 := (pow_one X).symm.trans_le (selectByKeyOrder b (by decide))
  have hCastXLePowEight : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 hXLePowEight
  have hDegreeFive := exponent_le_slotDegree 5 X
  have nb : slotDegree 4 (X ^ 8) * X ^ 2 ≤ slotDegree 6 X := ((Nat.mul_le_mul ((tower_mono7 4 (hPowFiveLeEight b)).trans_eq (tower_add2 4 1 X).symm)
    (Nat.pow_le_pow_left hDegreeFive 2)).trans_eq (pow_succ' ..).symm).trans ((selectByKeyOrder (le_trans b hDegreeFive) (by decide)).trans (hPowFiveLeEight (le_trans b hDegreeFive)))
  rw [← hermitian_form_real_cast]
  refine (s1 D _ _ _ _ _ t (le_trans b hXLePowEight) (small_mono33 g.scaleChain.2 (r.trans hXLePowEight)) (mem_periods_of_mem_domain tr.1) hSplit19 (n1.trans hCastXLePowEight) (neg_one_zpow_mul_self3.trans hCastXLePowEight) (hSubLe7.trans hCastXLePowEight) t0
    (fun v => ((k1_2 D R _ g hSplit19.1 hSlot3 t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (quadratic_form_le_pow_mul_norm_sq (g.scaleChain.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ hWeight14).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (hPeriod2 r).trans_eq (pow_one _)
theorem degree_blockSum_ge {e h f : Vec2 D.n ℚ} (t : IsSplitGadget e h f) : IsSplitGadget (countable_algebraicClosure_rat e) (countable_algebraicClosure_rat h) (countable_algebraicClosure_rat f) :=
  ⟨ad_cube_zero_real_cast t.1, by rw [ad_cast_mulVec_cast, t.2.1], by rw [ad_cast_mulVec_cast, t.2.2.1]; ext; simp [countable_algebraicClosure_rat], by rw [ad_cast_mulVec_cast, t.2.2.2]; ext; simp [countable_algebraicClosure_rat]⟩
theorem basis_bound_of_antitone_parameters (k1_2 : AdjointPairs) (s1 : WeightedSlTwoNormEstimate) (hg : FinitenessEstimates) (sl : CompatibleSlTwoTriples) (g : ActionDatum D R) (norm_mul_le_of_norm_le_one : BoundedNilpotentFamily R N) (hOrderAux : ∀ j, SlotIndex (countable_algebraicClosure_rat (N j)))
    {t : Fin a → ℝ} (hAnalytic2 : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (hNormLe23 : ‖x‖ ≤ R) (tr : D.IsAdjointDomainShift (coordVal N fun j => I * t j) x y) :
    HasBoundedKillingFormReduction (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.scaleChain.1 g.scaleChain.2 norm_mul_le_of_norm_le_one hOrderAux
  have r : R < A 1 R := lt_ack_right 6 R
  have hAckSixLe : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : ScaleAtLeast65536 X := le_trans g.scaleChain.1 r.le
  have b' : 65536 ≤ X := b
  have scaleChain : Small2 D.L X := small_mono33 g.scaleChain.2 r.le
  have n := scaleChain.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have hSqLeSlotDegree : (X : ℝ) ^ 2 ≤ slotDegree 2 X := two_pow_mono b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ slotDegree 2 X := by nlinarith [two_le_cast b]
  have bp : Control X 1 (Siegel2.intMatrixToReal2 P) := fun i j => domainActionMatrix (sp i j)
  have hSlot3 : ∀ k, SlotIndex (U (countable_algebraicClosure_rat ∘ N) (selectCoordinateBlock k)) := fun k w i x hx => zLast w (selectCoordinateBlock k) ▸ ex norm_mul_le_of_norm_le_one hOrderAux hx _ fun j => by
    rw [selectCoordinateBlock]; split_ifs <;> simpa using i
  have hSplit19 : ∀ k, IsSplitGadget (U (countable_algebraicClosure_rat ∘ N) (selectCoordinateBlock k)) (countable_algebraicClosure_rat (h k)) (countable_algebraicClosure_rat (f k)) := fun k => hDecomp7 N k ▸ degree_blockSum_ge (H k).1
  have hWeight14 : ∀ m i, HasAdjointWeight (countable_algebraicClosure_rat (h m)) (l m i) ((Siegel2.intMatrixToReal2 P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [countable_algebraicClosure_rat, matrixCentralizer, Siegel2.intMatrixToReal2]
  have x0 := exponent_le_slotDegree 2 X
  have s : ExpansionTermIndex (slotDegree 2 X) (countable_algebraicClosure_rat ∘ N) (fun k => countable_algebraicClosure_rat (h k)) (Siegel2.intMatrixToReal2 P) (Siegel2.intMatrixToReal2 P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, small_mono33 scaleChain x0, mul_nonsing_inv _ (by rw [det_eq_sum_vandermonde_div]; exact (Int.cast_ne_zero.2 d).isUnit), hWeight14, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (two_pow_mono b (by nlinarith)), (bp.inv2 b n d).up (two_pow_mono b (by nlinarith)),
      (inverse_killing_matrix_bound b scaleChain).up (two_pow_mono b (by nlinarith)),
      fun k => (norm_rat_cast_le_add_one (sh k)).trans x1⟩, fun x hx r => ⟨fun hCoordCond => (ex norm_mul_le_of_norm_le_one hOrderAux hx (fun j => I * r j) fun j => by simpa using hCoordCond j).imp
        fun _ t => real_translation_iff_imaginary_sum.2 t, fun y t r' y' => by simpa only [real_translation_iff_imaginary_sum, Pi.add_def, Complex.ofReal_add, mul_add] using composeLeft norm_mul_le_of_norm_le_one hx (real_translation_iff_imaginary_sum.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (slotDegree 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (hsCompat k1_2 s1 g (r.le.trans (x0.trans c)) (hSplit19 k) (hSlot3 k) ((nu2 (norm_mul_le_of_norm_le_one.1.trans r.le) (fun j => (norm_rat_cast_le_add_one (norm_mul_le_of_norm_le_one.2.1 j)).trans r') k).trans (hSqLeSlotDegree.trans c'))

          (((norm_rat_cast_le_add_one (sh k)).trans x1).trans c') (((norm_rat_cast_le_add_one (sf k)).trans x1).trans c') hx m t0 (by rwa [ImaginaryOrbitRelation, linear_combination_smul] at tr) (hWeight14 k i)
            fun r => bp.up ((two_pow_mono b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (hSplit19 k) (hSlot3 k)⟩
  have v := s.all hx ((matrix_bound_q b scaleChain bp (hNormLe23.trans (by linarith))).up (two_pow_mono b (by nlinarith))) (lower_left_trace_eq_zero hAnalytic2 t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (real_translation_iff_imaginary_sum.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans hAckSixLe)), (s.up (exponent_le_slotDegree _ _)).fin v ?_⟩
  rw [← tower_add2, ← tower_add2]
  exact (tower_le_ack_six (by have := norm_mul_le_of_norm_le_one.1; omega)).trans hAckSixLe
theorem relfinrank_bounds_of_orbit_card (k1_2 : AdjointPairs) (s1 : WeightedSlTwoNormEstimate) (hg : FinitenessEstimates) (sl : CompatibleSlTwoTriples) : AdaptedValuationEstimates := fun D R a N g norm_mul_le_of_norm_le_one hOrderAux t t0 x hx hNormLe23 y tr =>
  basis_bound_of_antitone_parameters (N := N ∘ Tuple.sort (-t)) k1_2 s1 hg sl g ⟨norm_mul_le_of_norm_le_one.1, fun _ => norm_mul_le_of_norm_le_one.2.1 _, fun _ _ _ => norm_mul_le_of_norm_le_one.2.2 _ _ _⟩ (fun _ => hOrderAux _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx hNormLe23
    (by rw [coordVal] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end PureShimuraBounds2.HeightSizeComparisons.NilpotentOrbitEstimates
