/- Reading edition
Constructs, from simultaneous gap approximation, an integer grading compatible with
multiplicative weights and an additive height function with large gaps, then assembles it
into a cell assignment cover and reduction.
-/

import P.PureShimura.W.WeightedGramBoundsAndCellCovers
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitReductionConstantForForms
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
theorem exists_gapped_integer_grading (w : SimultaneousGapApproximation) (ι : Type) [Fintype ι] : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition (Fintype.card ι)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (c₀ : ℕ) => ∀ C : ℕ, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition (Fintype.card ι)).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).imp_of_const fun c₀ w C => (w (C + 7)).imp_of_const fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have hLogProductNonneg : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem cell_assignment_cover_of_gap_approx (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (w : SimultaneousGapApproximation) : CellAssignmentCover := fun n => by
  choose c quarterMin c0 mk using fun m => (R.explicit_reduction_constant_exists gatherAt routing_lower_bound m).ex
  obtain ⟨k, hk, hHeightBound⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.Condition (k m)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ hHeightEq5 hw using fun m => (exists_gapped_integer_grading w (Fin m)).ex
  have hTermLeRangeSum : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have hBaseBound : ∀ m, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition (Fintype.card (Fin (c₀ m)))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 10) := fun m => inferInstance
  have hSegmentBound : ∀ m s, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition (e m s)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 10) := fun m s =>
    have h1 : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) ((PureShimuraBounds2.WeightedTensor.Condition (Fintype.card (Fin m))).conj2 (PureShimuraBounds2.WeightedTensor.Condition (10 * C))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 1) :=
      inferInstance
    PureShimuraBounds2.WeightedTensor.FieldInequalityAt.of_dist_le2 (x := PureShimuraBounds2.WeightedTensor.Control.mono12 (T := PureShimuraBounds2.WeightedTensor.Condition (e m)) (fun _ h => h s)
      (x := PureShimuraBounds2.WeightedTensor.Control.pairSub (x := be m) (y := PureShimuraBounds2.WeightedTensor.Control.pairSub (x := h1) (y := PureShimuraBounds2.WeightedTensor.Control.self))))
  have bs : ∀ m, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition (∑ s, e m s)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 11) := fun m =>
    have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.StructuralData Finset.univ (e m)) _ :=
      PureShimuraBounds2.WeightedTensor.Control.instFamilyOfFintype (x := PureShimuraBounds2.WeightedTensor.Control.pairSub (x := hBaseBound m) (y := PureShimuraBounds2.WeightedTensor.Control.self)) (y := fun s => PureShimuraBounds2.WeightedTensor.Control.pairSub (x := hSegmentBound m s) (y := PureShimuraBounds2.WeightedTensor.Control.self))
    PureShimuraBounds2.WeightedTensor.FieldInequalityAt.of_dist_le2 (x := PureShimuraBounds2.WeightedTensor.Control.sum2 (s := Finset.univ) (f := e m))
  obtain ⟨blockSum, hE, hBlockBound⟩ : ∃ blockSum : ℕ → ℕ, (∀ m, blockSum m = ∑ s, e m s) ∧
    ∀ m, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition (blockSum m)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 11) := ⟨_, fun _ => rfl, bs⟩
  have hProductBound : ∀ m, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition ((k m + m + 1) * (10 * blockSum m))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * blockSum m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (hTermLeRangeSum c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (PrimeFiltrationFamily.twisted_killing_posDef m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ pow_le_pow_of_le6 Y a
  have hULowerBound := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := gram_bounds_of_weighted_reduction (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := height_bound_of_offdiag m
  have d1 : |killingDet D| ≤ u := le_trans (by rw [killingDet]; exact_mod_cast d.trans (by omega)) hULowerBound
  obtain ⟨F, E⟩ := N.A.basisFiltration_valid_and_dual C0 u1.le p up lo rfl a0 h2 (fun i j => basis_repr_int_of_mem_lattice (bracket_mem_lattice (basis_mem_lattice i) (basis_mem_lattice j)))
    (fun i j => killing_pairing_int_on_lattice (basis_mem_lattice i) (basis_mem_lattice j)) (fun i => basis_repr_int_of_mem_lattice (castIntVec_mem_lattice _)) killing_pairing_dual_vector killing_det_ne_zero4 (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.shiftDerivation C0 F E (N.A.grade_mem_range_of_ne_zero C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have hCastPowEqUPow : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : SizeAtMost2 (killingBilin D) (twistTerm D y) (coordinateVector2 P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.exists_gradedPiece_approx C0 F E _ _ (basis_mem_weightSubmodule_self i)
    convert sub_mem (N.A.isStable_filtration_of_graded_eigen C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := hULowerBound.trans (le_self_pow₀ u1.le (by omega))
  have B : BoundedSubdatumReduction D (expAdLinear D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(all_domains D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (all_domains D).cartanForm_exp_invariant h, (all_domains D).inv]
    refine (N.A.height_tower_cover_holds C0 u1.le p up lo S (by positivity) h1 ?_ ((all_domains D).norm_charpoly_root_le h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (succ_le_pow2 le_rfl Y).trans (pu _ (by omega))⟩
  rw [← hCastPowEqUPow] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, expAdLinear D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.squareThickening le_rfl, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain B.1)).2 (cartan_involution_fixed_after_flow g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((all_domains D).inv h y).symm⟩, P, a ∘ some, ψ, (filtration_iff (reduce_integer_eq a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (hTermLeRangeSum (fun m => (k m + m + 1) * (10 * blockSum m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [reduce_integer_eq, ← basis_eq_cast_transpose_row, domainPairMatrix_eq_quadForm]
    exact ⟨B.2.2 i, S.degree_blockSum_ge i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.gap_le_of_lt i j
theorem cell_assignment_reduction_holds (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) : CellAssignmentReduction := fun _ => cell_assignment_cover_of_gap_approx gatherAt routing_lower_bound
end PureShimura2.SubdataAndModularForms.U
