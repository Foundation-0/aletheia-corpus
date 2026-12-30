import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries.LatticeExponentialSum
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries.SymmetricMatrix

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology SiegelZilberPink.AxSchanuelOnArc.LatticeExpSum SiegelZilberPink.AxSchanuelOnArc.SymMatrix

variable {g : ℕ}

private def intVec (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def thetaForm (n : Fin g → ℤ) : (SymmetricCoordinateSpace g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (intVec n ⬝ᵥ sym e.1 *ᵥ intVec n / 2 + intVec n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, sym_add, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, sym_smul, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma thetaForm_apply (n : Fin g → ℤ) (e : SymmetricCoordinateSpace g × (Fin g → ℂ)) :
    thetaForm n e = 2 * Real.pi * I * (intVec n ⬝ᵥ sym e.1 *ᵥ intVec n / 2 + intVec n ⬝ᵥ e.2) :=
  rfl

private def charUpper (y : NN g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def charLower (y : NN g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def thetaFactor (v : SymmetricCoordinateSpace g) (y : NN g → ℂ) : ℂ :=
  ex (charUpper y ⬝ᵥ sym v *ᵥ charUpper y / 2 + charUpper y ⬝ᵥ charLower y / 2)

private def thetaShift (v : SymmetricCoordinateSpace g) (y : NN g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ charUpper y + charLower y

private lemma analyticAt_fst_apply (k : UpperTriangleIndex g) (q : SymmetricCoordinateSpace g × (NN g → ℂ)) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (SymmetricCoordinateSpace g) (NN g → ℂ))).analyticAt q

private lemma analyticAt_snd_apply (k : NN g) (q : SymmetricCoordinateSpace g × (NN g → ℂ)) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (SymmetricCoordinateSpace g) (NN g → ℂ))).analyticAt q

private lemma analyticAt_sym_apply (i j : Fin g) (q : SymmetricCoordinateSpace g × (NN g → ℂ)) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact analyticAt_fst_apply _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact analyticAt_fst_apply _ q

private lemma analyticAt_thetaShift (q : SymmetricCoordinateSpace g × (NN g → ℂ)) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => thetaShift p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => fun i => thetaShift p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => analyticAt_sym_apply i j q
  have h2 := fun k => analyticAt_snd_apply (g := g) k q
  simp only [thetaShift, Pi.add_apply, mulVec, dotProduct, charUpper, charLower]
  fun_prop

private lemma analyticAt_thetaFactor (q : SymmetricCoordinateSpace g × (NN g → ℂ)) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => thetaFactor p.1 p.2) q := by
  have h1 := fun i j => analyticAt_sym_apply (g := g) i j q
  have h2 := fun k => analyticAt_snd_apply (g := g) k q
  simp only [thetaFactor, ex, mulVec, dotProduct, charUpper, charLower]
  fun_prop


private lemma norm_thetaForm_le (n : Fin g → ℤ) :
    ‖thetaForm n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖intVec n‖ ^ 2 + g * ‖intVec n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [thetaForm_apply]
  have hQ := (norm_dotProduct_le (intVec n) (sym e.1 *ᵥ intVec n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sym_mulVec_le e.1 (intVec n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := norm_dotProduct_le (intVec n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (intVec n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1' : (g : ℝ) ^ 2 * ‖intVec n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖intVec n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖intVec n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖intVec n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hadd : ‖intVec n ⬝ᵥ sym e.1 *ᵥ intVec n / 2 + intVec n ⬝ᵥ e.2‖ ≤
      ‖intVec n ⬝ᵥ sym e.1 *ᵥ intVec n‖ / 2 + ‖intVec n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖intVec n ⬝ᵥ sym e.1 *ᵥ intVec n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma im_intVec_dotProduct_mulVec (A : Pt g) (n : Fin g → ℤ) :
    (intVec n ⬝ᵥ A *ᵥ intVec n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, intVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma norm_intVec (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖intVec n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖intVec n j‖ := fun j => by simp [intVec]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (intVec n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma re_thetaForm_le {v : SymmetricCoordinateSpace g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (thetaForm n (v, z)).re ≤ -(Real.pi * m * ‖intVec n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖intVec n‖ := by
  have hre : (thetaForm n (v, z)).re = -(Real.pi * (intVec n ⬝ᵥ sym v *ᵥ intVec n).im) -
      2 * Real.pi * (intVec n ⬝ᵥ z).im := by
    rw [thetaForm_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [norm_intVec, ← im_intVec_dotProduct_mulVec] at hQ
  have hL : -(intVec n ⬝ᵥ z).im ≤ g * (‖intVec n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_dotProduct_le _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [hre]
  nlinarith

private lemma thetaShift_add_smul (v : SymmetricCoordinateSpace g) (y η : NN g → ℂ) (s : ℂ) :
    thetaShift v (y + s • η) = thetaShift v y + s • thetaShift v η := by
  have h1 : charUpper (y + s • η) = charUpper y + s • charUpper η := by
    ext j; simp only [charUpper, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : charLower (y + s • η) = charLower y + s • charLower η := by
    ext j; simp only [charLower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [thetaShift, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma thetaFactor_add_smul (v : SymmetricCoordinateSpace g) (y η : NN g → ℂ) (s : ℂ) :
    thetaFactor v (y + s • η) = exp (2 * Real.pi * I *
      ((charUpper y ⬝ᵥ sym v *ᵥ charUpper y / 2 + charUpper y ⬝ᵥ charLower y / 2) +
        s * (charUpper η ⬝ᵥ sym v *ᵥ charUpper y +
          (charUpper η ⬝ᵥ charLower y + charUpper y ⬝ᵥ charLower η) / 2) +
        s ^ 2 * (charUpper η ⬝ᵥ sym v *ᵥ charUpper η / 2 + charUpper η ⬝ᵥ charLower η / 2))) := by
  have h1 : charUpper (y + s • η) = charUpper y + s • charUpper η := by
    ext j; simp only [charUpper, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : charLower (y + s • η) = charLower y + s • charLower η := by
    ext j; simp only [charLower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := dotProduct_mulVec_comm_of_isSymm (sym_isSymm v) (charUpper y) (charUpper η)
  rw [thetaFactor, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma dotProduct_J_mulVec (η X : NN g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma thT_eq_thetaFactor_mul_exp (v : SymmetricCoordinateSpace g) (y : NN g → ℂ) (n : Fin g → ℤ) :
    thT (sym v) y n = thetaFactor v y * exp (thetaForm n (v, thetaShift v y)) := by
  have hs := sym_isSymm v
  have e1 : charUpper y = fun j => -y (.inr j) := rfl
  have e2 : charLower y = fun j => y (.inl j) := rfl
  have e3 : intVec n = fun j => (n j : ℂ) := rfl
  simp only [thT, thetaFactor, thetaForm_apply, thetaShift, ex, e1, e2, e3]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma thC_eq_thetaFactor_mul_tsum (v : SymmetricCoordinateSpace g) (y : NN g → ℂ) :
    thC (sym v) y = thetaFactor v y * ∑' n, exp (thetaForm n (v, thetaShift v y)) := by
  simp only [thC, thT_eq_thetaFactor_mul_exp, tsum_mul_left]

private lemma exists_summable_exp_thetaForm {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖intVec n‖) * Real.exp ((thetaForm n (v, z)).re + r * ‖thetaForm n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ siegel g := hv
  obtain ⟨m, hm, hmY⟩ := exists_pos_mul_sq_le_of_posDef hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrg : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((summable_prod_of_summable_int (fun x => (Real.exp_pos _).le)
    (summable_exp_neg_mul_abs hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have hN0 : 0 ≤ ‖intVec n‖ := norm_nonneg _
  have hnorm := norm_thetaForm_le n
  have hre := re_thetaForm_le hmY n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖intVec n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖intVec n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖intVec n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖intVec n j‖ := by simp [intVec]
            rw [hj]
            exact norm_le_pi_norm (intVec n) j
        _ = g * ‖intVec n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg hN0]
  have hprod : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hprod, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖intVec n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖intVec n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖intVec n‖ ^ 2 + (D + 2) * ‖intVec n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖intVec n‖ ^ 2 + (D + 2) * ‖intVec n‖) =
        (Real.pi * m * ‖intVec n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖intVec n‖) * Real.exp ((thetaForm n (v, z)).re + r * ‖thetaForm n‖)
      ≤ Real.exp ‖intVec n‖ * Real.exp ((thetaForm n (v, z)).re + r * ‖thetaForm n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖intVec n‖]
    _ = Real.exp (‖intVec n‖ + ((thetaForm n (v, z)).re + r * ‖thetaForm n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma summable_of_mem_ball {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma wC_eq_thetaFactor_mul_tsum_add (v : SymmetricCoordinateSpace g) (y : NN g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (thetaForm n (v, thetaShift v y)))
    (h2 : Summable fun n => intVec n j * exp (thetaForm n (v, thetaShift v y))) :
    thetaFirstMoment (sym v) y j = thetaFactor v y * (∑' n, intVec n j * exp (thetaForm n (v, thetaShift v y)) +
      charUpper y j * ∑' n, exp (thetaForm n (v, thetaShift v y))) := by
  have hterm : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thT (sym v) y n =
      thetaFactor v y * (intVec n j * exp (thetaForm n (v, thetaShift v y)) +
        charUpper y j * exp (thetaForm n (v, thetaShift v y))) := by
    intro n
    rw [thT_eq_thetaFactor_mul_exp]
    simp only [intVec, charUpper]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thT (sym v) y n = _
  simp_rw [hterm]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma th_eq_thC (τ : Pt g) (y : NN g → ℚ) : th τ y = thC τ fun i => (y i : ℂ) := by
  simp only [th, thC, thT]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma analyticAt_thC (hM : M0a) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (y : NN g → ℂ) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => thC (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := exists_summable_exp_thetaForm hv (thetaShift v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((thetaForm n (v, thetaShift v y)).re + r * ‖thetaForm n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (intVec n)]
  have hG := (hM (SymmetricCoordinateSpace g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) thetaForm
    (v, thetaShift v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => (p.1, thetaShift p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (analyticAt_thetaShift _)
  refine ((analyticAt_thetaFactor (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show thetaFactor p.1 p.2 * ∑' n, 1 * exp (thetaForm n (p.1, thetaShift p.1 p.2)) =
    thC (sym p.1) p.2
  rw [thC_eq_thetaFactor_mul_tsum]
  simp only [one_mul]

private lemma analyticAt_thetaFirstMoment (hM : M0a) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (y : NN g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => thetaFirstMoment (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := exists_summable_exp_thetaForm hv (thetaShift v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((thetaForm n (v, thetaShift v y)).re + r * ‖thetaForm n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (intVec n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖intVec n j‖ * Real.exp ((thetaForm n (v, thetaShift v y)).re + r * ‖thetaForm n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (intVec n) j]
  have hG := (hM (SymmetricCoordinateSpace g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) thetaForm
    (v, thetaShift v y) r hr hs1).1
  have hH := (hM (SymmetricCoordinateSpace g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => intVec n j) thetaForm
    (v, thetaShift v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => (p.1, thetaShift p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (analyticAt_thetaShift _)
  have hu : AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => charUpper p.2 j) (v, y) :=
    (analyticAt_snd_apply _ (v, y)).neg
  refine ((analyticAt_thetaFactor (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, thetaShift p.1 p.2) ∈ Metric.ball (v, thetaShift v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [wC_eq_thetaFactor_mul_tsum_add p.1 p.2 j (by simpa using summable_of_mem_ball hs1 hp) (summable_of_mem_ball hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma fderiv_thC (hM : M0a) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (y : NN g → ℂ) (η : NN g → ℂ) :
    fderiv ℂ (thC (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : Pt g) *ᵥ thetaFirstMoment (sym v) y + (thC (sym v) y / 2) • y)) := by
  have hτ := sym_isSymm v
  obtain ⟨r, hr, hs⟩ := exists_summable_exp_thetaForm hv (thetaShift v y)
  set e0 : SymmetricCoordinateSpace g × (Fin g → ℂ) := (v, thetaShift v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((thetaForm n e0).re + r * ‖thetaForm n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (intVec n)]
  obtain ⟨hA, hD⟩ := hM (SymmetricCoordinateSpace g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) thetaForm e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : SymmetricCoordinateSpace g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (thetaForm n e) with hG
  have hsj : ∀ j, Summable fun n => intVec n j * exp (thetaForm n e0) := fun j =>
    summable_of_mem_ball (c := fun n => intVec n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (intVec n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (thetaForm n e0) := by
    simpa using summable_of_mem_ball hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, intVec n j * exp (thetaForm n e0) with hS
  set P := thetaFactor v y with hP
  have hW : thetaFirstMoment (sym v) y = P • (S + G e0 • charUpper y) := by
    ext j
    rw [wC_eq_thetaFactor_mul_tsum_add v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : thC (sym v) y = P * G e0 := thC_eq_thetaFactor_mul_tsum v y
  set w : SymmetricCoordinateSpace g × (Fin g → ℂ) := (0, thetaShift v η) with hw
  have hDw : fderiv ℂ G e0 w = 2 * Real.pi * I * (thetaShift v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (thetaShift v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [thetaForm_apply, hw, sym_zero, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [intVec]
    ring
  have hdiff : DifferentiableAt ℂ (thC (sym v)) y := by
    have h := (analyticAt_thC hM hv y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : NN g → ℂ => ((v, y') : SymmetricCoordinateSpace g × (NN g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have hline : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => thC (sym v) (y + s • η)) (fderiv ℂ (thC (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
  set Q0 := charUpper y ⬝ᵥ sym v *ᵥ charUpper y / 2 + charUpper y ⬝ᵥ charLower y / 2 with hQ0
  set Q1 := charUpper η ⬝ᵥ sym v *ᵥ charUpper y +
    (charUpper η ⬝ᵥ charLower y + charUpper y ⬝ᵥ charLower η) / 2 with hQ1
  set Q2 := charUpper η ⬝ᵥ sym v *ᵥ charUpper η / 2 + charUpper η ⬝ᵥ charLower η / 2 with hQ2
  have hfun : (fun s : ℂ => thC (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (Q0 + s * Q1 + s ^ 2 * Q2)) * G (e0 + s • w) := by
    funext s
    rw [thC_eq_thetaFactor_mul_tsum, thetaFactor_add_smul, thetaShift_add_smul]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (Q0 + s * Q1 + s ^ 2 * Q2)))
      (exp (2 * Real.pi * I * Q0) * (2 * Real.pi * I * Q1)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (Q0 + s * Q1 + s ^ 2 * Q2))
        (2 * Real.pi * I * Q1) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const Q1).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const Q2)).const_add Q0).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have hline2 : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have hGl : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline2 (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (Q0 + s * Q1 + s ^ 2 * Q2)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * Q0) * (2 * Real.pi * I * Q1) * G e0 +
        exp (2 * Real.pi * I * Q0) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul hGl using 1
    simp
  rw [← hfun] at h2
  rw [h1.unique h2, hDw, hW, hT]
  have hPQ : exp (2 * Real.pi * I * Q0) = P := rfl
  rw [hPQ, dotProduct_J_mulVec]
  have e1 : (fun j => η (Sum.inr j)) = -charUpper η := by ext j; simp [charUpper]
  have e2 : (fun j => η (Sum.inl j)) = charLower η := rfl
  have e3 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : Pt g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • charLower y := by
    intro V c; ext j; simp [fromRows_mulVec, charLower]
  have e4 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : Pt g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • charUpper y := by
    intro V c; ext j; simp [fromRows_mulVec, charUpper, sub_eq_add_neg]
  rw [e1, e2, e3, e4, hQ1]
  have k1 : (sym v *ᵥ charUpper η) ⬝ᵥ S = charUpper η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_isSymm hτ]
  have k2 : charUpper y ⬝ᵥ charLower η = charLower η ⬝ᵥ charUpper y := dotProduct_comm _ _
  simp only [thetaShift, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, k1, k2]
  ring

private lemma thetaFirstMoment_shift {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (y : NN g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      thetaFirstMoment (sym v) (y + fromRows (sym v) (1 : Pt g) *ᵥ t) = κ • (thetaFirstMoment (sym v) y - thC (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := exists_summable_exp_thetaForm hv (thetaShift v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖intVec n‖) →
      Summable fun n => c n * exp (thetaForm n (v, thetaShift v y)) := fun c hc =>
    summable_of_mem_ball (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (thetaForm n (v, thetaShift v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => intVec n j * exp (thetaForm n (v, thetaShift v y)) := fun j =>
    hle (fun n => intVec n j) (fun n => (norm_le_pi_norm (intVec n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => thT (sym v) y n := by
    simp_rw [thT_eq_thetaFactor_mul_exp]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * thT (sym v) y n := by
    intro j
    have hterm : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thT (sym v) y n =
        thetaFactor v y * (intVec n j * exp (thetaForm n (v, thetaShift v y)) +
          charUpper y j * exp (thetaForm n (v, thetaShift v y))) := by
      intro n
      rw [thT_eq_thetaFactor_mul_exp]
      simp only [intVec, charUpper]
      ring
    simp_rw [hterm]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : Pt g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (sym_isSymm v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, thT τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * thT τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [thT, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * thT τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * thT τ y n - t j * thT τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * thT τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, thetaFirstMoment, thC]
  ring

theorem thetaSeriesAnalyticImplication_holds : ThetaSeriesAnalyticImplication := fun hM _ =>
  ⟨fun τ y => th_eq_thC τ y, fun _ hv y =>
    ⟨analyticAt_thC hM hv y, fun j => analyticAt_thetaFirstMoment hM hv y j, fun η => fderiv_thC hM hv y η,
      fun t => thetaFirstMoment_shift hv y t⟩⟩

end SiegelZilberPink.AxSchanuelOnArc
