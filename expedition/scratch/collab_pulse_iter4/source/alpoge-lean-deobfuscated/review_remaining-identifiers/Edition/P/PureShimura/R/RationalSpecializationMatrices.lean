/- Reading edition
Specialises integer polynomial matrices at small rationals ν/Q, showing the result is a
rational endomorphism with denominator bounded by (Q^Y·T)² preserving the real span
condition.
-/

import P.PureShimura.I.IntegralRationalEndomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Metric Polynomial PureShimura2.L
open PureShimura2.Transfer4 (queryKey Lower2)
open PureShimura2.SubdataAndModularForms (hMem8)
variable {D : Datum2} {V : RationalSubspace D.n} {y : Vec2 D.n ℝ}

def intCast_mulVec_eq {n : ℕ} (G : SquareMatrix n ℤ[X]) (q : ℤ[X]) (s : ℂ) : SquareMatrix n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def IsApproxIntertwined (N : ℝ) (M : SquareMatrix D.n ℂ) : Prop := ∃ (α : SquareMatrix D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ IsIntegralHom2 D N' α ∧ hMem8 α = M ∧ ∀ x, x - y ∈ project2 V → realMatrix α *ᵥ x - y ∈ project2 V
section
variable {a : Vec2 D.n ℤ} {Y μ : ℕ} {G : SquareMatrix D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : PolynomialCertificate D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem gradedFamily_entry {m : ℕ} (l : Fin m) : StructuralData (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => intCast_mulVec_eq G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    norm_aeval_ge_half_near_zero hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, intCast_mulVec_eq G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : SquareMatrix D.n ℤ) i j : ℤ) : ℂ) = (1 : SquareMatrix D.n ℂ) i j := fun i j => by simp [one_apply]
  have hCoeffZero : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : SquareMatrix D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.jets.1 i j)
  have hCoeffOne : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : SquareMatrix D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.jets.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : SquareMatrix D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have hTNonneg : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (norm_aeval_le (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, aeval_zero2, aeval_zero2, hCoeffZero, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((leading_block_matrix_bound q).fun_inv ((aeval_zero2 q).trans_ne q0)).fun_mul (leading_block_matrix_bound (G i j))).congr_deriv (by
      simp only [aeval_zero2, hCoeffZero, hCoeffOne]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [EntrywiseAnalyticAt.Y.ad_intCast3]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem scaledMatrix_mem_derivSpace (o : D.TorsionMatrixCompatibility V y) (ha : matrixCentralizer a ∈ V) (ν : ℕ) {Q : ℕ} (hQPos19 : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    IsApproxIntertwined V y ((Q ^ Y * T) ^ 2) (intCast_mulVec_eq G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨hzBound, lo⟩ := norm_aeval_ge_half_near_zero hq hT h.sz.2.1 hz
  have up := norm_aeval_le hq hT hzBound
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← aeval_ratCast2] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := exists_int_clear_denominators4 hq.1 ν hQPos19
  choose A hA using fun i j => exists_int_clear_denominators4 (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν hQPos19
  have hkNe : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hQPos19.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 hkNe) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => restrictedStabilizer o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, aeval_ratCast2, aeval_ratCast2, ← c]
    rfl
end
theorem gradedFamily_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → SquareMatrix D.n ℂ} (h : ∀ l, StructuralData δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, StructuralData δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, IsApproxIntertwined V y N (F l z)) → IsApproxIntertwined V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [realMatrix_one, one_mulVec]⟩⟩
    · show realMatrix 1 *ᵥ y ∈ D.X
      rwa [realMatrix_one, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, hCostLe⟩ := r l
    obtain ⟨β, N₂, hScaledLe, hTagCapacity, hIndexCardLe, hCostLe2⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul hTagCapacity, by rw [complexMatrix_mul, a3, hIndexCardLe], fun x hx => by rw [ratMatrixToReal_mul, ← mulVec_mulVec]; exact hCostLe _ (hCostLe2 x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 hScaledLe (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end PureShimura2.GeometricPointStabilizers.bigN
