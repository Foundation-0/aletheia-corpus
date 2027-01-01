import Ising.Shared.HighField.Operator.TorusPair
import Ising.Shared.HighField.Operator.TorusLogZ

/-!
# AOO construction, stage S6 (finite torus): the radial primitive in the incoming algebra

On the parameter ball (`Uh` admissible, `‖Uh‖_L ≤ 1/3`, `|z| ≤ 1/32`, `w ∈ [0, 1]`) the radial
logarithm `aooLogZL` of the layer partition function is the value of one element of the incoming
algebra of the torus:

* `aooTorusLogAlpha`: the series `log(1 + α_i) = Σ_r (-1)^r α_i^{r+1} / (r + 1)`, of norm at
  most `7/25`, with values `log(1 + α_i(n))`;
* `aooTorusForm`: the one-form `Σ_A Vh_A Γ_A(Uh)` (the finite analogue of `ω` and `ν`), bounded
  by `ρ N ‖Vh‖_L`, additive in `Vh` and Lipschitz in the base point with constant
  `C_Γ N ‖Vh‖_L`;
* `aooTorusG`: the radial primitive `Σ_i log(1 + α_i) + ∫₀¹ Σ_A Uh_A Γ_A(t Uh) dt`, whose value
  at every incoming configuration `n` is `aooLogZL L w z (aooPotOf L Uh) n`
  (`aooWl1Eval_aooTorusG`);
* `aooTorus_exp_aooLogZL`: on the ball, `exp (aooLogZL …) = Z_L`.
-/

open Finset MeasureTheory

namespace Ising3D

variable (L : ℕ) [NeZero L]

/-- The series `log(1 + α_i) = Σ_r (-1)^r α_i^{r+1} / (r + 1)` in the incoming algebra of the
torus. -/
noncomputable def aooTorusLogAlpha (w : ℝ) (z : ℂ) (i : AooTL L) : AooWl1 (Finset (AooTL L)) :=
  ∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooTorusAlpha L w z i ^ (r + 1)

/-- The one-form `Σ_{A ≠ ∅} Vh_A Γ_A(Uh)` of the torus, an element of the incoming algebra
(the finite analogue of the one-forms `ω`, `ν`). -/
noncomputable def aooTorusForm (w : ℝ) (z : ℂ) (p : AooTorusNE L → AooTL L)
    (Uh Vh : Finset (AooTL L) → ℂ) : AooWl1 (Finset (AooTL L)) :=
  ∑ A : AooTorusNE L, Vh A.1 • aooTorusMoments L w z Uh p A

/-- The radial primitive `Σ_i log(1 + α_i) + ∫₀¹ Σ_A Uh_A Γ_A(t Uh) dt` in the incoming algebra
of the torus; its values are the radial logarithms `aooLogZL` (`aooWl1Eval_aooTorusG`). -/
noncomputable def aooTorusG (w : ℝ) (z : ℂ) (p : AooTorusNE L → AooTL L)
    (Uh : Finset (AooTL L) → ℂ) : AooWl1 (Finset (AooTL L)) :=
  ∑ i : AooTL L, aooTorusLogAlpha L w z i +
    ∫ t in (0 : ℝ)..1, aooTorusForm L w z p ((t : ℂ) • Uh) Uh

variable {L} {w : ℝ} {z : ℂ}

/-! ### Auxiliary facts -/

omit [NeZero L] in
/-- Each term of the series `log(1 + α_i)` has norm at most `(7/32)^(r+1)` for `|z| ≤ 1/32`,
`w ∈ [0, 1]`. -/
theorem aooTorusLogAlpha_norm_term_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (i : AooTL L) (r : ℕ) :
    ‖((-1 : ℂ) ^ r / (r + 1)) • aooTorusAlpha L w z i ^ (r + 1)‖ ≤ 7 / 32 * (7 / 32) ^ r := by
  have hα : ‖aooTorusAlpha L w z i‖ ≤ 7 / 32 :=
    (norm_aooTorusAlpha_le L hw0 hw1 z i).trans (by linarith)
  have hc : ‖(-1 : ℂ) ^ r / (r + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Nat.cast_add_one,
      Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos r) (by positivity)
  rw [norm_smul, ← pow_succ']
  calc ‖(-1 : ℂ) ^ r / (r + 1)‖ * ‖aooTorusAlpha L w z i ^ (r + 1)‖
      ≤ 1 * ‖aooTorusAlpha L w z i‖ ^ (r + 1) :=
        mul_le_mul hc (norm_pow_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (7 / 32) ^ (r + 1) := by
        rw [one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) hα _

omit [NeZero L] in
/-- The series `log(1 + α_i) = Σ_r (-1)^r α_i^{r+1} / (r + 1)` converges in the incoming
algebra of the torus for `|z| ≤ 1/32`, `w ∈ [0, 1]`. -/
theorem aooTorusLogAlpha_summable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (i : AooTL L) :
    Summable fun r : ℕ ↦ ((-1 : ℂ) ^ r / (r + 1)) • aooTorusAlpha L w z i ^ (r + 1) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (7 / 32 : ℝ))
    fun r ↦ aooTorusLogAlpha_norm_term_le hw0 hw1 hz i r

/-- A sum over the nonempty subsets of the torus is the sum over all subsets of the terms at
the nonempty ones: `Σ_{A ≠ ∅} F(A) = Σ_A [A ≠ ∅] F(A)`. -/
theorem aooTorusLog_sum_ne_eq_sum_ite {M : Type*} [AddCommMonoid M] (F : Finset (AooTL L) → M) :
    ∑ A : AooTorusNE L, F A.1 = ∑ A : Finset (AooTL L), if A.Nonempty then F A else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun A ↦ by simp) F).symm

/-- The coefficients at the nonempty sets have total mass at most `N ‖Vh‖_L`, `N = L²` (sum
over the type of nonempty subsets). -/
theorem aooTorusLog_sum_ne_norm_le (Vh : Finset (AooTL L) → ℂ) :
    ∑ A : AooTorusNE L, ‖Vh A.1‖ ≤ (L : ℝ) ^ 2 * aooNormL L Vh := by
  rw [aooTorusLog_sum_ne_eq_sum_ite fun A ↦ ‖Vh A‖]
  exact aooTorus_sum_norm_le L Vh

/-- For an admissible family in the ball `‖Uh‖_L ≤ 1/3`, the conditional increments satisfy
`‖H_i‖ ≤ 1/3` at every site. -/
theorem aooTorusLog_norm_aooTorusH_le {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh)
    (hUn : aooNormL L Uh ≤ 1 / 3) (i : AooTL L) : ‖aooTorusH L Uh i‖ ≤ 1 / 3 :=
  (norm_aooTorusH_of_inv L hU.2 i).trans_le hUn

/-- The radial segment stays in the parameter ball: `‖t Uh‖_L ≤ 1/3` for `t ∈ [0, 1]` when
`‖Uh‖_L ≤ 1/3`. -/
theorem aooTorusLog_aooNormL_smul_le {Uh : Finset (AooTL L) → ℂ}
    (hUn : aooNormL L Uh ≤ 1 / 3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aooNormL L ((t : ℂ) • Uh) ≤ 1 / 3 := by
  rw [aooNormL_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (aooNormL_nonneg L Uh) ht.2).trans hUn

/-! ### The series `log(1 + α_i)` -/

omit [NeZero L] in
/-- `‖log(1 + α_i)‖ ≤ 7/25` for `|z| ≤ 1/32`, `w ∈ [0, 1]`. -/
theorem norm_aooTorusLogAlpha_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (i : AooTL L) : ‖aooTorusLogAlpha L w z i‖ ≤ 7 / 25 := by
  have hgeo : HasSum (fun r : ℕ ↦ (7 / 32 : ℝ) * (7 / 32) ^ r) (7 / 32 * (1 - 7 / 32)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hL : ‖∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooTorusAlpha L w z i ^ (r + 1)‖ ≤
      7 / 32 * (1 - 7 / 32)⁻¹ :=
    tsum_of_norm_bounded hgeo fun r ↦ aooTorusLogAlpha_norm_term_le hw0 hw1 hz i r
  unfold aooTorusLogAlpha
  norm_num at hL
  exact hL

omit [NeZero L] in
/-- The values of the series `log(1 + α_i)` are the principal logarithms
`log(1 + α_i(n))`. -/
theorem aooWl1Eval_aooTorusLogAlpha (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (i : AooTL L) (n : Finset (AooTL L)) :
    aooWl1Eval n (aooTorusLogAlpha L w z i) = Complex.log (1 + aooAlphaL L w z i n) := by
  have ha : ‖aooAlphaL L w z i n‖ < 1 :=
    (norm_aooAlphaL_le L hw0 hw1 z i n).trans_lt (by linarith)
  have hterm : ∀ r : ℕ, aooWl1EvalCLM n
      (((-1 : ℂ) ^ r / (r + 1)) • aooTorusAlpha L w z i ^ (r + 1)) =
      (-1) ^ (r + 1 + 1) * aooAlphaL L w z i n ^ (r + 1) / ((r + 1 : ℕ) : ℂ) := by
    intro r
    rw [aooWl1EvalCLM_apply, map_smul, map_pow, aooWl1Eval_aooTorusAlpha, smul_eq_mul]
    push_cast
    ring
  have h := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_log ha)
  rw [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at h
  rw [← aooWl1EvalCLM_apply, aooTorusLogAlpha,
    ContinuousLinearMap.map_tsum _ (aooTorusLogAlpha_summable hw0 hw1 hz i)]
  simp only [hterm]
  exact h.tsum_eq

/-! ### The one-form -/

/-- The torus one-form is additive in its argument. -/
theorem aooTorusForm_sub_right (w : ℝ) (z : ℂ) (p : AooTorusNE L → AooTL L)
    (Uh Vh Vh' : Finset (AooTL L) → ℂ) :
    aooTorusForm L w z p Uh Vh - aooTorusForm L w z p Uh Vh' =
      aooTorusForm L w z p Uh (Vh - Vh') := by
  unfold aooTorusForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Pi.sub_apply]
  exact (sub_smul _ _ _).symm

/-- **Bound of the torus one-form**: `‖Σ_A Vh_A Γ_A(Uh)‖ ≤ ρ N ‖Vh‖_L`, `ρ = 21/43`,
`N = L²`, on the parameter ball. -/
theorem norm_aooTorusForm_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    (p : AooTorusNE L → AooTL L) (Vh : Finset (AooTL L) → ℂ) :
    ‖aooTorusForm L w z p Uh Vh‖ ≤ 21 / 43 * ((L : ℝ) ^ 2 * aooNormL L Vh) := by
  have hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3 := aooTorusLog_norm_aooTorusH_le hU hUn
  unfold aooTorusForm
  calc ‖∑ A : AooTorusNE L, Vh A.1 • aooTorusMoments L w z Uh p A‖
      ≤ ∑ A : AooTorusNE L, ‖Vh A.1‖ * (21 / 43) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_aooTorusMoments_le hw0 hw1 hz hH p A)
          (norm_nonneg _)
    _ = 21 / 43 * ∑ A : AooTorusNE L, ‖Vh A.1‖ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ 21 / 43 * ((L : ℝ) ^ 2 * aooNormL L Vh) :=
        mul_le_mul_of_nonneg_left (aooTorusLog_sum_ne_norm_le Vh) (by norm_num)

/-- **Base-point Lipschitz bound of the torus one-form**:
`‖Σ_A Vh_A (Γ_A(Uh) - Γ_A(Uh'))‖ ≤ C_Γ ‖Uh - Uh'‖_L N ‖Vh‖_L`, `C_Γ = 672/473`. -/
theorem norm_aooTorusForm_sub_left_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh Uh' : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    (hU' : AooTorusInv L Uh') (hUn' : aooNormL L Uh' ≤ 1 / 3) (p : AooTorusNE L → AooTL L)
    (Vh : Finset (AooTL L) → ℂ) :
    ‖aooTorusForm L w z p Uh Vh - aooTorusForm L w z p Uh' Vh‖ ≤
      672 / 473 * aooNormL L (Uh - Uh') * ((L : ℝ) ^ 2 * aooNormL L Vh) := by
  have hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3 := aooTorusLog_norm_aooTorusH_le hU hUn
  have hH' : ∀ i, ‖aooTorusH L Uh' i‖ ≤ 1 / 3 := aooTorusLog_norm_aooTorusH_le hU' hUn'
  have hδ : ∀ i, ‖aooTorusH L (Uh - Uh') i‖ ≤ aooNormL L (Uh - Uh') := fun i ↦
    (norm_aooTorusH_of_inv L (aooTorusInv_sub L hU hU').2 i).le
  unfold aooTorusForm
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ A : AooTorusNE L, (Vh A.1 • aooTorusMoments L w z Uh p A -
        Vh A.1 • aooTorusMoments L w z Uh' p A)‖
      ≤ ∑ A : AooTorusNE L, ‖Vh A.1‖ * (672 / 473 * aooNormL L (Uh - Uh')) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left
          (norm_aooTorusMoments_sub_le hw0 hw1 hz hH hH' hδ p A) (norm_nonneg _)
    _ = 672 / 473 * aooNormL L (Uh - Uh') * ∑ A : AooTorusNE L, ‖Vh A.1‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ 672 / 473 * aooNormL L (Uh - Uh') * ((L : ℝ) ^ 2 * aooNormL L Vh) :=
        mul_le_mul_of_nonneg_left (aooTorusLog_sum_ne_norm_le Vh)
          (mul_nonneg (by norm_num) (aooNormL_nonneg L _))

/-- The radial integrand `t ↦ Σ_A Vh_A Γ_A(t Uh)` is interval integrable on `[0, 1]` (it is
Lipschitz in `t`). -/
theorem aooTorusForm_intervalIntegrable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    (p : AooTorusNE L → AooTL L) (Vh : Finset (AooTL L) → ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ aooTorusForm L w z p ((t : ℂ) • Uh) Vh) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  have hinv : ∀ t : ℝ, AooTorusInv L ((t : ℂ) • Uh) := fun t ↦ aooTorusInv_smul L _ hU
  have hC : 0 ≤ 672 / 473 * aooNormL L Uh * ((L : ℝ) ^ 2 * aooNormL L Vh) :=
    mul_nonneg (mul_nonneg (by norm_num) (aooNormL_nonneg L Uh))
      (mul_nonneg (sq_nonneg _) (aooNormL_nonneg L Vh))
  have hlip : LipschitzOnWith
      (Real.toNNReal (672 / 473 * aooNormL L Uh * ((L : ℝ) ^ 2 * aooNormL L Vh)))
      (fun t : ℝ ↦ aooTorusForm L w z p ((t : ℂ) • Uh) Vh) (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ hC, Real.dist_eq]
    refine (norm_aooTorusForm_sub_left_le hw0 hw1 hz (hinv t)
      (aooTorusLog_aooNormL_smul_le hUn ht) (hinv s)
      (aooTorusLog_aooNormL_smul_le hUn hs) p Vh).trans (le_of_eq ?_)
    have e : (t : ℂ) • Uh - (s : ℂ) • Uh = ((t - s : ℝ) : ℂ) • Uh := by
      rw [Complex.ofReal_sub]
      exact (sub_smul _ _ _).symm
    rw [e, aooNormL_smul, Complex.norm_real, Real.norm_eq_abs]
    ring
  exact hlip.continuousOn

/-! ### The radial logarithm -/

/-- **Zero-freeness along the radial segment**: on the parameter ball,
`Z_L(t U; n) ≠ 0` for `t ∈ [0, 1]`. -/
theorem aooZL_smul_ne_zero (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : Finset (AooTL L)) :
    aooZL L w z (fun ξ ↦ (t : ℂ) * aooPotOf L Uh ξ) n ≠ 0 := by
  have hfun : (fun ξ ↦ (t : ℂ) * aooPotOf L Uh ξ) = aooPotOf L ((t : ℂ) • Uh) :=
    funext fun ξ ↦ (aooPotOf_smul L _ Uh ξ).symm
  rw [hfun]
  exact aooZL_ne_zero_of_norm_aooTorusH_le hw0 hw1 hz
    (aooTorusLog_norm_aooTorusH_le (aooTorusInv_smul L _ hU)
      (aooTorusLog_aooNormL_smul_le hUn ht)) n

/-- **The radial logarithm is a logarithm on the parameter ball**:
`exp (aooLogZL L w z U n) = Z_L(U; n)`, `U = aooPotOf L Uh`. -/
theorem aooTorus_exp_aooLogZL (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    (n : Finset (AooTL L)) :
    Complex.exp (aooLogZL L w z (aooPotOf L Uh) n) = aooZL L w z (aooPotOf L Uh) n :=
  aooTorus_exp_aooLogZL_of_ne_zero L hw0 hw1 (hz.trans_lt (by norm_num))
    fun _ ht ↦ aooZL_smul_ne_zero hw0 hw1 hz hU hUn ht n

/-- **Values of the radial one-form**: on the parameter ball, for every valid pivot selector
and `t ∈ [0, 1]`, the value at the incoming configuration `n` of `Σ_A Uh_A Γ_A(t Uh)` is the
logarithmic derivative `(d/dt) Z_L(tU; n) / Z_L(tU; n)`, `U = aooPotOf L Uh`, the integrand of
the radial logarithm `aooLogZL`. -/
theorem aooTorusForm_eval_radial (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    {p : AooTorusNE L → AooTL L} (hp : ∀ A, p A ∈ A.1) (n : Finset (AooTL L)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aooWl1Eval n (aooTorusForm L w z p ((t : ℂ) • Uh) Uh) =
      (∑ ξ : Finset (AooTL L), aooPotOf L Uh ξ * (Complex.exp ((t : ℂ) * aooPotOf L Uh ξ) *
        ∏ i ∈ ξ, aooAlphaL L w z i n)) /
        aooZL L w z (fun ξ ↦ (t : ℂ) * aooPotOf L Uh ξ) n := by
  have hZ := aooZL_smul_ne_zero hw0 hw1 hz hU hUn ht n
  have hfun : (fun ξ ↦ (t : ℂ) * aooPotOf L Uh ξ) = aooPotOf L ((t : ℂ) • Uh) :=
    funext fun ξ ↦ (aooPotOf_smul L _ Uh ξ).symm
  have hH : ∀ i, ‖aooTorusH L ((t : ℂ) • Uh) i‖ ≤ 1 / 3 :=
    aooTorusLog_norm_aooTorusH_le (aooTorusInv_smul L _ hU)
      (aooTorusLog_aooNormL_smul_le hUn ht)
  -- the numerator as a combination of the unnormalised moments
  have hN : ∑ ξ : Finset (AooTL L), aooPotOf L Uh ξ *
      (Complex.exp ((t : ℂ) * aooPotOf L Uh ξ) * ∏ i ∈ ξ, aooAlphaL L w z i n) =
      ∑ A : Finset (AooTL L), Uh A * aooTorusM L w z (aooPotOf L ((t : ℂ) • Uh)) n A := by
    rw [← aooTorus_sum_potOf_mul_wt]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [aooTorusWt, aooPotOf_smul]
  -- the empty set does not contribute, the nonempty ones are `Z_L` times the moments
  have hM : ∑ A : Finset (AooTL L), Uh A * aooTorusM L w z (aooPotOf L ((t : ℂ) • Uh)) n A =
      aooZL L w z (aooPotOf L ((t : ℂ) • Uh)) n * ∑ A : AooTorusNE L,
        Uh A.1 * aooWl1Eval n (aooTorusMoments L w z ((t : ℂ) • Uh) p A) := by
    have h1 : ∑ A : Finset (AooTL L),
        Uh A * aooTorusM L w z (aooPotOf L ((t : ℂ) • Uh)) n A =
        ∑ A : AooTorusNE L, Uh A.1 * aooTorusM L w z (aooPotOf L ((t : ℂ) • Uh)) n A.1 := by
      rw [aooTorusLog_sum_ne_eq_sum_ite
        fun A ↦ Uh A * aooTorusM L w z (aooPotOf L ((t : ℂ) • Uh)) n A]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs with hA
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 hA, hU.1, zero_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [aooTorusM_eq_aooZL_mul hw0 hw1 hz hH hp A n]
    ring
  have hE : aooWl1Eval n (aooTorusForm L w z p ((t : ℂ) • Uh) Uh) = ∑ A : AooTorusNE L,
      Uh A.1 * aooWl1Eval n (aooTorusMoments L w z ((t : ℂ) • Uh) p A) := by
    unfold aooTorusForm
    rw [map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [hfun] at hZ ⊢
  rw [hE, hN, hM, mul_div_cancel_left₀ _ hZ]

/-- **Values of the radial primitive**: on the parameter ball, for every valid pivot selector,
the value of `aooTorusG` at the incoming configuration `n` is the radial logarithm
`aooLogZL L w z (aooPotOf L Uh) n`. -/
theorem aooWl1Eval_aooTorusG (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    {p : AooTorusNE L → AooTL L} (hp : ∀ A, p A ∈ A.1) (n : Finset (AooTL L)) :
    aooWl1Eval n (aooTorusG L w z p Uh) = aooLogZL L w z (aooPotOf L Uh) n := by
  unfold aooTorusG aooLogZL
  rw [map_add, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ aooWl1Eval_aooTorusLogAlpha hw0 hw1 hz i n
  · rw [← aooWl1EvalCLM_apply, ← (aooWl1EvalCLM n).intervalIntegral_comp_comm
      (aooTorusForm_intervalIntegrable hw0 hw1 hz hU hUn p Uh)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact aooTorusForm_eval_radial hw0 hw1 hz hU hUn hp n ht

end Ising3D
