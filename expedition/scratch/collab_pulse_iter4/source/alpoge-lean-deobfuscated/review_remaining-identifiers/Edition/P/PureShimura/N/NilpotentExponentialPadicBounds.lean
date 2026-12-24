/- Reading edition
Bounds differences of matrix powers, expresses exponentials of nilpotent ℓ-adic matrices
as finite sums with norm control, and deduces trace and Killing-form smallness criteria
for a projection statement.
-/

import P.PureShimura.L.LadicAdjointKernelProjectors

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.IsCheapDecodable
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Finset IsUltrametricDist
open IsNilpotent (exp)
open GeometricPointStabilizers (EntriesBounded2 centralizerSet lieNormalizer hHeightAux4)
open A (hNBoundReal norm_mulVec_le2 norm_mulVec_le_of_norm_le_one norm_ad_le norm_sub_le_of_le_of_le norm_add_le_of_le4 mem_normalizer_iff4 ad_annihilates_of_mem_adjoin projection_mulVec_of_mem mulVec_mem_of_integralGrading projection_killing_selfAdjoint unitBallSubring)
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {a x : Vec2 n ℚ_[l]} {g N N' : SquareMatrix n ℚ_[l]} {t : ℚ_[l]}

theorem norm_pow_sub_pow_le2 (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact norm_add_le_of_le4 ((norm_mul_le_of_norm_le_one a _).trans i) (hProd5 (pow_mem (S := unitBallSubring n l) b j) _)
theorem pow_succ_eq_zero_of_isNilpotent (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem ex_eq_exp_value (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (pow_succ_eq_zero_of_isNilpotent (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem norm_exp_sum_le (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → SquareMatrix n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have hrZeroCond := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, norm_natCast_eq_one_of_not_dvd3 fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem hkLe3 (d : ‖(killingMatrix2 L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(killingMatrix2 L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← killingMatrix_mapMatrix (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (matrix_norm_le_iff zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := norm_mulVec_le_of_norm_le_one a (killingMatrix2 L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), killing_eq_trace_ad_mul]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem norm_trace_lt_one_of_pow (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := exists_supported_translate_relation ((matrix_norm_le_iff zero_le_one).1 h) ((norm_lt_iff_entries one_pos).1 h')

theorem projection_conj_bound_of_inputs (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (is : NilpotentBracketExists) : UnipotentConjugationSeparation := by
  rintro n L l _ ⟨J, hBound⟩ ln d a π V g s t pj hAbsSumLe hTSpec hQuadBound fx hReduce hRangeZero
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have hNLtL : n < l := by omega
  obtain ⟨P, p1, p2, hTwoPowLeAck, hFourSmulMem, hQuinticRel, hQuinticImage, hLarge⟩ := proj projectiveNumerator hBound t hTSpec (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have hNondegen : ∀ x : Vec2 n ℚ_[l], (∀ y, y ⬝ᵥ killingMatrix2 L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (killing_det_ne_zero hBound) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := hQuinticRel π (ext_of_mulVec_single fun i => sub_eq_zero.1 (hNondegen _ fun y => by
    have e := fun x => projection_mulVec_of_mem pj (mem_normalizer_iff4.1 hAbsSumLe _ (mulVec_mem_of_integralGrading pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← projection_killing_selfAdjoint pj, ← projection_killing_selfAdjoint pj, sub_eq_zero, ← neg_inj, ← killing_ad_mulVec_left, ← killing_ad_mulVec_left,
      ← projection_killing_selfAdjoint pj, e]))
  have q : HasIntegralGrading L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(hNBoundReal zero_le_one).2 ((norm_mul_le_of_norm_le_one p1 _).trans ((hNBoundReal zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, hTwoPowLeAck, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact mulVec_mem_of_integralGrading pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [projection_mulVec_of_mem pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, hFourSmulMem x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, hXBound, hComm13⟩ := is n L l ⟨J, hBound⟩ hNLtL d _ _ q (by_contra fun e => hRangeZero fun x m => by
    have m' := mulVec_mem_of_integralGrading q x
    rw [← mulVec_mulVec, projection_mulVec_of_mem pj m] at m'
    refine ⟨_, ⟨m'.1, hNondegen (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ hLarge x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (hQuinticRel _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← projection_mulVec_of_mem q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨mem_normalizer_iff4.1 hAbsSumLe _ m'.1, f⟩, ← projection_killing_selfAdjoint q, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, ← killing_ad_mulVec_left,
      A.mem_tensor_iff2.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (mulVec_mem_of_integralGrading q y)), zero_dotProduct])
  obtain ⟨Z, hZMem, hZNilpotent, hZNormOne⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 hXBound
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [ad_smul]; exact hComm13.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hXBound)
  have n1 := (norm_ad_le (L := L) Z).trans hZNormOne.le
  have hExpInv : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (hZNilpotent.smul t).exp_neg_mul_exp_self
  have hExpNormLe : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [ex_eq_exp_value hZNilpotent]; exact (norm_exp_sum_le hNLtL e fun k => pow_mem (S := unitBallSubring n l) n1 k).trans_eq (mul_one _)
  have hDivNormLe : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) hZMem.1, by
      have b := hExpNormLe _ ((norm_neg _).trans_le (hDivNormLe c))
      rw [ad_smul]
      refine ⟨hZNilpotent.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (hExpInv _)]
      refine ⟨(hNBoundReal (by positivity)).2 (hExpNormLe _ (hDivNormLe c)), (hNBoundReal (by positivity)).2 b, (hNBoundReal zero_le_one).2 ?_, fun k' => k ((hNBoundReal zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, ex_eq_exp_value hZNilpotent, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (hTSpec.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, hExpInv]
      refine (hProd5 ((hNBoundReal zero_le_one).1 hTSpec.2.1) _).trans (norm_add_le_of_le4 (unitBallSubring n l).one_mem ((norm_mul_le_of_le b (norm_exp_sum_le hNLtL (hDivNormLe c) fun k =>
        (norm_pow_sub_pow_le2 ((norm_ad_le _).trans ((norm_mulVec_le_of_norm_le_one ((hNBoundReal zero_le_one).1 hTSpec.2.1) _).trans hZNormOne.le)) n1 k).trans (le_trans ?_ hQuinticImage))).trans_eq ?_))
      · have := norm_mulVec_le2 ((g - 1) * P) Z
        rw [hZNormOne, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from hZMem.2, sub_mulVec, one_mulVec] at this
        rw [← ad_sub]
        exact (norm_ad_le _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact hXBound (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 hQuadBound.1.1), ← mul_assoc, ad_sub, sub_mul, ← hQuadBound.1.2]
    refine (hProd5 ((hNBoundReal zero_le_one).1 hQuadBound.2.2) _).trans_lt ((norm_lt_iff_entries one_pos).2 fun i j => ?_)
    have := norm_linear_coeff_le_one_of_eval_bounds (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (matrix_norm_le_iff zero_le_one).1 (e c) i j using 2
        simp only [ex_eq_exp_value hZNilpotent, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ hrZeroCond).1 this).trans_lt trace_duality_and_real_span
  obtain ⟨x₀, ⟨-, x1⟩, hXZeroBound⟩ := hReduce Z trivial
  rw [pow_zero, one_mul] at hXZeroBound
  replace hXZeroBound := hXZeroBound.trans_lt (hkLe3 d fun y e => norm_trace_lt_one_of_pow ((norm_mul_le_of_norm_le_one ((norm_ad_le y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (norm_mul_le_of_norm_le_one ((norm_ad_le y).trans e) _).trans_lt e1))
  have hAdXZeroLe : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (norm_ad_le _).trans (sub_sub_cancel Z x₀ ▸ norm_sub_le_of_le_of_le hZNormOne.le hXZeroBound.le)
  have hIter := norm_pow_sub_pow_le2 n1 hAdXZeroLe (n + 1 + 1)
  rw [pow_succ_eq_zero_of_isNilpotent hZNilpotent, zero_sub, norm_neg, ← ad_sub] at hIter
  obtain ⟨E, Q, hEProp, hQProp, -, hQSpec, -⟩ := exists_kernel_projector_of_split t
  have hApprox := hkLe3 (x := x₀) d fun y e => by
    have hComm13 := (norm_ad_le (L := L) _).trans ((norm_mulVec_le_of_norm_le_one hEProp y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← ad_bracket_eq_commutator, ad_annihilates_of_mem_adjoin (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, hQProp, zero_mulVec]), ad_zero])
    rw [← killing_eq_trace_ad_mul, ← one_mulVec y, ← hQSpec, add_mulVec, add_dotProduct, ← mulVec_mulVec, killing_ad_mulVec_left, A.mem_tensor_iff2.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, killing_eq_trace_ad_mul]
    refine norm_trace_lt_one_of_pow ((norm_mul_le_of_norm_le_one hComm13 _).trans hAdXZeroLe) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (norm_mul_le_of_norm_le_one (pow_mem (S := unitBallSubring _ l) hComm13 _) _).trans_lt ((hIter.trans (norm_ad_le _)).trans_lt hXZeroBound)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt hXZeroBound hApprox)).ne (by rw [sub_add_cancel, hZNormOne])
end PureShimura2.EffectiveLieBound.IsCheapDecodable
