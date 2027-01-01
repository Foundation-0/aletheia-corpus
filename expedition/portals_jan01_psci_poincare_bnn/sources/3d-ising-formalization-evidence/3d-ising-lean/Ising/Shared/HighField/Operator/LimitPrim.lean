import Ising.Shared.HighField.Operator.LimitMoment

/-!
# AOO construction, stage S9: radial primitives and the comparison at a local interaction

In infinite volume the operator and the scalar are read off from one element of the incoming
algebra, the radial primitive

`prim(v) = log(1 + α₀) + ∫₀¹ Σ_{A ∋ 0} (v_A / |A|) Γ_A(t v) dt` (`aooLimitPrim`):

`R(v) = 𝒟(prim(v))` (`aooLimit_aooR_eq`) and `c(v)` is the constant coefficient of `prim(v)`
(`aooLimit_aooC_eq`). On the torus, the radial primitive `aooTorusG` at the periodisation `P_L v`
is the same expression with the exact torus moments, symmetrised over the translations. Hence,
by the comparison of the moments, for a `D`-local `v` with `‖v‖ ≤ 1/4` and `(1 + j) D < L`:

* `aooLimit_norm_aooTorusG_sub_le`: `‖G_L(P_L v) - Sym_L Π_L prim(v)‖ ≤ L² ρ^j ‖v‖`;
* `aooLimit_aooRL_aooLimitPer_le`: `‖R_L(P_L v) - P_L(R v)‖_L ≤ ρ^j ‖v‖ / 2`;
* `aooLimit_aooCL_aooLimitPer_le`: `|c_L(P_L v) - c(v)| ≤ ρ^j ‖v‖`,

with `ρ = 21/43`.
-/

open Finset MeasureTheory

namespace Ising3D

noncomputable section

variable {w : ℝ} {z : ℂ}

/-! ### The source series -/

/-- The series `log(1 + α₀) = Σ_r (-1)^r α₀^{r+1} / (r + 1)` in the incoming algebra. -/
def aooLimitLogSer (w : ℝ) (z : ℂ) : AooAlg :=
  ∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1)

/-- The source term is the orbit sum of the series `log(1 + α₀)`. -/
theorem aooLimit_aooSource_eq (w : ℝ) (z : ℂ) : aooSource w z = aooDop (aooLimitLogSer w z) := rfl

/-- The series `log(1 + α₀)` converges for `|z| ≤ 1/32`, `w ∈ [0, 1]`. -/
theorem aooLimitLogSer_summable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    Summable fun r : ℕ ↦ ((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1) := by
  have hα : ‖aooAlpha w z 0‖ ≤ 7 / 32 := (norm_aooAlpha_le hw0 hw1 z 0).trans (by linarith)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (7 / 32 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (7 / 32 : ℝ)) fun r ↦ ?_
  have hc : ‖(-1 : ℂ) ^ r / (r + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Nat.cast_add_one,
      Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos r) (by positivity)
  rw [norm_smul, ← pow_succ']
  calc ‖(-1 : ℂ) ^ r / (r + 1)‖ * ‖aooAlpha w z 0 ^ (r + 1)‖
      ≤ 1 * ‖aooAlpha w z 0‖ ^ (r + 1) :=
        mul_le_mul hc (norm_pow_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (7 / 32) ^ (r + 1) := by
        rw [one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) hα _

/-- The reduction of the series `log(1 + α₀)` is the torus series `log(1 + α₀)`. -/
theorem aooLimitPi_aooLimitLogSer (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (L : ℕ)
    [NeZero L] : aooLimitPi L (aooLimitLogSer w z) = aooTorusLogAlpha L w z 0 := by
  unfold aooLimitLogSer aooTorusLogAlpha
  rw [(aooLimitPi L).map_tsum (aooLimitLogSer_summable hw0 hw1 hz)]
  refine tsum_congr fun r ↦ ?_
  rw [map_smul, aooLimitPush_pow, aooLimitPi_aooAlpha, map_zero]

/-- The constant coefficient of the series `log(1 + α₀)` is `log(1 + q)`, `q = z w⁶`. -/
theorem aooLimitLogSer_apply_empty (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    (aooLimitLogSer w z).1 ∅ = Complex.log (1 + z * ((w ^ 6 : ℝ) : ℂ)) := by
  have h1 := aooLimitPi_apply_empty 1 (aooLimitLogSer w z)
  rw [aooLimitPi_aooLimitLogSer hw0 hw1 hz 1] at h1
  have h2 := aooWl1Eval_aooTorusLogAlpha (L := 1) hw0 hw1 hz 0 ∅
  have h3 : aooWl1Eval (∅ : Finset (AooTL 1)) (aooTorusLogAlpha 1 w z 0) =
      (aooTorusLogAlpha 1 w z 0).1 ∅ := aooWl1Eval_bot _
  rw [← h1, ← h3, h2]
  congr 2
  unfold aooAlphaL
  simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  ring

/-! ### The one-form in the incoming algebra -/

/-- The one-form `Σ_{A ∋ 0} (v_A / |A|) Γ_A(u)` in the incoming algebra: its orbit sum is
`ω_u(v)` and its constant coefficient is `ν_u(v)`. -/
def aooLimitForm (w : ℝ) (z : ℂ) (u v : AooX) : AooAlg :=
  ∑' A : AooRooted, aooLimitW v A • aooLimitGam w z u A.1

/-- The moment of a rooted set. -/
theorem aooLimitGam_rooted (u : AooX) (A : AooRooted) :
    aooLimitGam w z u A.1 = aooMoments w z u (aooRootedNE A) :=
  aooLimitGam_of_nonempty ⟨0, A.2⟩

/-- The series defining the one-form converges on the parameter domain. -/
theorem aooLimitForm_summable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) :
    Summable fun A : AooRooted ↦ aooLimitW v A • aooLimitGam w z u A.1 :=
  (aooLimitW_tsum_smul_le v fun A ↦ norm_aooLimitGam_le hw0 hw1 hz hu A.1).1

/-- `ω_u(v)` is the orbit sum of the one-form in the incoming algebra. -/
theorem aooLimit_aooOmega_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) : aooOmega w z u v = aooDop (aooLimitForm w z u v) := by
  have h := aooDopCLM.map_tsum (aooLimitForm_summable hw0 hw1 hz hu v)
  rw [aooDopCLM_apply] at h
  unfold aooLimitForm
  rw [h]
  unfold aooOmega
  refine tsum_congr fun A ↦ ?_
  rw [map_smul, aooDopCLM_apply, aooLimitGam_rooted]
  rfl

/-- `ν_u(v)` is the constant coefficient of the one-form in the incoming algebra. -/
theorem aooLimit_aooNu_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) : aooNu w z u v = (aooLimitForm w z u v).1 ∅ := by
  have h := (aooLimitCoeff (∅ : Finset AooL2)).map_tsum (aooLimitForm_summable hw0 hw1 hz hu v)
  rw [aooLimitCoeff_apply] at h
  unfold aooLimitForm
  rw [h]
  unfold aooNu
  refine tsum_congr fun A ↦ ?_
  rw [map_smul, aooLimitCoeff_apply, aooLimitGam_rooted, smul_eq_mul]
  rfl

/-- Base-point Lipschitz bound of the one-form:
`‖form_u(v) - form_{u'}(v)‖ ≤ C_Γ ‖u - u'‖ ‖v‖`, `C_Γ = 672/473`. -/
theorem norm_aooLimitForm_sub_left_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (v : AooX) :
    ‖aooLimitForm w z u v - aooLimitForm w z u' v‖ ≤ 672 / 473 * ‖u - u'‖ * ‖v‖ := by
  unfold aooLimitForm
  rw [← (aooLimitForm_summable hw0 hw1 hz hu v).tsum_sub
    (aooLimitForm_summable hw0 hw1 hz hu' v)]
  have hcongr : ∀ A : AooRooted,
      aooLimitW v A • aooLimitGam w z u A.1 - aooLimitW v A • aooLimitGam w z u' A.1 =
        aooLimitW v A • (aooLimitGam w z u A.1 - aooLimitGam w z u' A.1) := fun A ↦
    (smul_sub _ _ _).symm
  rw [tsum_congr hcongr]
  have h := (aooLimitW_tsum_smul_le v
    (g := fun A : AooRooted ↦ aooLimitGam w z u A.1 - aooLimitGam w z u' A.1)
    (M := 672 / 473 * ‖u - u'‖) (fun A ↦ by
      rw [aooLimitGam_rooted, aooLimitGam_rooted]
      exact norm_aooMoments_sub_le hw0 hw1 hz hu hu' _)).2
  exact h.trans (le_of_eq (by ring))

/-- The radial integrand of the one-form is interval integrable. -/
theorem aooLimitForm_intervalIntegrable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {v : AooX} (hv : ‖v‖ ≤ 1 / 4) :
    IntervalIntegrable (fun t : ℝ ↦ aooLimitForm w z ((t : ℂ) • v) v) volume 0 1 :=
  aoo_radial_intervalIntegrable (Ω := aooLimitForm w z) (b := 672 / 473) (by norm_num)
    (fun _ _ v hu hu' ↦ norm_aooLimitForm_sub_left_le hw0 hw1 hz hu hu' v) hv

/-! ### The radial primitive -/

/-- The radial primitive `log(1 + α₀) + ∫₀¹ Σ_{A ∋ 0} (v_A / |A|) Γ_A(t v) dt` in the incoming
algebra. -/
def aooLimitPrim (w : ℝ) (z : ℂ) (v : AooX) : AooAlg :=
  aooLimitLogSer w z + ∫ t in (0 : ℝ)..1, aooLimitForm w z ((t : ℂ) • v) v

/-- The radial segment of the ball of radius `1/4` lies in the parameter ball. -/
theorem aooLimit_norm_real_smul_lt {v : AooX} (hv : ‖v‖ ≤ 1 / 4) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(t : ℂ) • v‖ < 1 / 3 := by
  rw [aoo_norm_real_smul, abs_of_nonneg ht.1]
  nlinarith [ht.2, ht.1, norm_nonneg v]

/-- **The operator is the orbit sum of the radial primitive**: `R(v) = 𝒟(prim(v))` on the ball
of radius `1/4`. -/
theorem aooLimit_aooR_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {v : AooX}
    (hv : ‖v‖ ≤ 1 / 4) : aooR w z v = aooDop (aooLimitPrim w z v) := by
  have hv3 : ‖v‖ < 1 / 3 := lt_of_le_of_lt hv (by norm_num)
  have hint := aooLimitForm_intervalIntegrable (w := w) (z := z) hw0 hw1 hz hv
  have h1 : ∫ t in (0 : ℝ)..1, aooOmega w z ((t : ℂ) • v) v =
      aooDop (∫ t in (0 : ℝ)..1, aooLimitForm w z ((t : ℂ) • v) v) := by
    have e := aooDopCLM.intervalIntegral_comp_comm hint
    rw [aooDopCLM_apply] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact aooLimit_aooOmega_eq hw0 hw1 hz (aooLimit_norm_real_smul_lt hv ht) v
  unfold aooR aooLimitPrim
  simp only [hv3, ↓reduceIte]
  rw [h1, aooDop_add]
  rfl

/-- **The scalar is the constant coefficient of the radial primitive** on the ball of radius
`1/4`. -/
theorem aooLimit_aooC_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {v : AooX}
    (hv : ‖v‖ ≤ 1 / 4) : aooC w z v = (aooLimitPrim w z v).1 ∅ := by
  have hv3 : ‖v‖ < 1 / 3 := lt_of_le_of_lt hv (by norm_num)
  have hint := aooLimitForm_intervalIntegrable (w := w) (z := z) hw0 hw1 hz hv
  have h1 : ∫ t in (0 : ℝ)..1, aooNu w z ((t : ℂ) • v) v =
      (∫ t in (0 : ℝ)..1, aooLimitForm w z ((t : ℂ) • v) v).1 ∅ := by
    have e := (aooLimitCoeff (∅ : Finset AooL2)).intervalIntegral_comp_comm hint
    rw [aooLimitCoeff_apply] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact aooLimit_aooNu_eq hw0 hw1 hz (aooLimit_norm_real_smul_lt hv ht) v
  unfold aooC aooLimitPrim
  simp only [hv3, ↓reduceIte]
  rw [h1, aooWl1_add_apply, aooLimitLogSer_apply_empty hw0 hw1 hz]

/-! ### The comparison at a local interaction -/

/-- **The radial primitives of the torus and of the infinite volume.** For a `D`-local
interaction `v` with `‖v‖ ≤ 1/4` and `(1 + j) D < L`,
`‖G_L(P_L v) - Sym_L Π_L prim(v)‖ ≤ L² ρ^j ‖v‖`, `ρ = 21/43`. -/
theorem aooLimit_norm_aooTorusG_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {D L : ℕ} [NeZero L] {v : AooX} (hv : aooLimitLocal D v) (hv4 : ‖v‖ ≤ 1 / 4) (j : ℕ)
    (hL : (1 + j) * D < L) :
    ‖aooTorusG L w z (aooTorusPivot L) (aooLimitPer L v) -
      aooLimitSymL L (aooLimitPi L (aooLimitPrim w z v))‖ ≤
        (L : ℝ) ^ 2 * ((21 / 43 : ℝ) ^ j * ‖v‖) := by
  have hv3 : ‖v‖ ≤ 1 / 3 := hv4.trans (by norm_num)
  have hU := aooTorusInv_aooLimitPer L v
  have hUn : aooNormL L (aooLimitPer L v) ≤ 1 / 3 := (aooNormL_aooLimitPer_le L v).trans hv3
  obtain ⟨T, hT⟩ : ∃ T : AooAlg →L[ℂ] AooWl1 (Finset (AooTL L)),
      T = (aooLimitSymL L).comp (aooLimitPi L) := ⟨_, rfl⟩
  have hTapp : ∀ g : AooAlg, T g = aooLimitSymL L (aooLimitPi L g) := fun g ↦ by
    rw [hT]
    rfl
  have hTn : ∀ g : AooAlg, ‖T g‖ ≤ (L : ℝ) ^ 2 * ‖g‖ := fun g ↦ by
    rw [hTapp]
    exact (norm_aooLimitSymL_le _).trans
      (mul_le_mul_of_nonneg_left (norm_aooLimitPush_le _ _) (sq_nonneg _))
  have hint := aooLimitForm_intervalIntegrable (w := w) (z := z) hw0 hw1 hz hv4
  have hintT : IntervalIntegrable (fun t : ℝ ↦ T (aooLimitForm w z ((t : ℂ) • v) v))
      volume 0 1 := ⟨T.integrable_comp hint.1, T.integrable_comp hint.2⟩
  have hintL := aooTorusForm_intervalIntegrable hw0 hw1 hz hU hUn (aooTorusPivot L)
    (aooLimitPer L v)
  have hTprim : aooLimitSymL L (aooLimitPi L (aooLimitPrim w z v)) =
      aooLimitSymL L (aooTorusLogAlpha L w z 0) +
        ∫ t in (0 : ℝ)..1, T (aooLimitForm w z ((t : ℂ) • v) v) := by
    rw [T.intervalIntegral_comp_comm hint, hTapp, ← aooLimitPi_aooLimitLogSer hw0 hw1 hz L,
      ← map_add, ← map_add]
    rfl
  unfold aooTorusG
  rw [hTprim, aooLimit_sum_aooTorusLogAlpha hw0 hw1 hz, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hintL hintT]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (L : ℝ) ^ 2 * ((21 / 43 : ℝ) ^ j * ‖v‖))
    (f := fun t : ℝ ↦ aooTorusForm L w z (aooTorusPivot L) ((t : ℂ) • aooLimitPer L v)
      (aooLimitPer L v) - T (aooLimitForm w z ((t : ℂ) • v) v)) (fun t ht ↦ ?_)
  · rw [sub_zero, abs_one, mul_one] at h
    exact h
  · rw [Set.uIoc_of_le zero_le_one] at ht
    have htv3 : ‖(t : ℂ) • v‖ < 1 / 3 := aooLimit_norm_real_smul_lt hv4 ⟨ht.1.le, ht.2⟩
    have htloc : aooLimitLocal D ((t : ℂ) • v) := aooLimitLocal_smul _ hv
    have hHt : ∀ i' : AooTL L, ‖aooTorusH L (aooLimitPer L ((t : ℂ) • v)) i'‖ ≤ 1 / 3 :=
      aooLimit_norm_aooTorusH_le htv3.le
    have hUt := aooTorusInv_aooLimitPer L ((t : ℂ) • v)
    have e1 : aooTorusForm L w z (aooTorusPivot L) ((t : ℂ) • aooLimitPer L v)
        (aooLimitPer L v) = ∑' A : AooRooted, aooLimitW v A • aooLimitSymL L
          (aooLimitGamL L w z (aooLimitPer L ((t : ℂ) • v)) (aooLimitImg L A.1)) := by
      rw [← aooLimitPer_smul]
      exact aooTorusForm_aooLimitPer hw0 hw1 hz hUt hHt v
    have e2 : T (aooLimitForm w z ((t : ℂ) • v) v) = ∑' A : AooRooted,
        aooLimitW v A • T (aooLimitGam w z ((t : ℂ) • v) A.1) := by
      unfold aooLimitForm
      rw [T.map_tsum (aooLimitForm_summable hw0 hw1 hz htv3 v)]
      exact tsum_congr fun A ↦ map_smul _ _ _
    have hs1 : Summable fun A : AooRooted ↦ aooLimitW v A • aooLimitSymL L
        (aooLimitGamL L w z (aooLimitPer L ((t : ℂ) • v)) (aooLimitImg L A.1)) :=
      (aooLimitW_tsum_smul_le v (M := (L : ℝ) ^ 2 * 1) fun A ↦
        (norm_aooLimitSymL_le _).trans (mul_le_mul_of_nonneg_left
          (norm_aooLimitGamL_le hw0 hw1 hz hHt _) (sq_nonneg _))).1
    have hs2 : Summable fun A : AooRooted ↦
        aooLimitW v A • T (aooLimitGam w z ((t : ℂ) • v) A.1) :=
      (aooLimitW_tsum_smul_le v (M := (L : ℝ) ^ 2 * 1) fun A ↦
        (hTn _).trans (mul_le_mul_of_nonneg_left
          (norm_aooLimitGam_le hw0 hw1 hz htv3 _) (sq_nonneg _))).1
    show ‖aooTorusForm L w z (aooTorusPivot L) ((t : ℂ) • aooLimitPer L v)
      (aooLimitPer L v) - T (aooLimitForm w z ((t : ℂ) • v) v)‖ ≤ _
    rw [e1, e2, ← hs1.tsum_sub hs2]
    have hb : ∀ A : AooRooted, ‖aooLimitW v A • aooLimitSymL L
        (aooLimitGamL L w z (aooLimitPer L ((t : ℂ) • v)) (aooLimitImg L A.1)) -
        aooLimitW v A • T (aooLimitGam w z ((t : ℂ) • v) A.1)‖ ≤
        ‖(v : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * ((L : ℝ) ^ 2 * (21 / 43 : ℝ) ^ j) := by
      intro A
      by_cases hA : aooLimitSmall D A.1
      · rw [← smul_sub, norm_smul, hTapp, ← map_sub]
        refine mul_le_mul (norm_aooLimitW_le v A) ((norm_aooLimitSymL_le _).trans
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (norm_nonneg _) (norm_nonneg _)
        rw [norm_sub_rev]
        exact aooLimit_moment_compare hw0 hw1 hz htloc htv3 j 1 A.1 le_rfl
          (by rwa [one_mul]) hL
      · have h0 : aooLimitW v A = 0 := by
          unfold aooLimitW
          rw [hv A hA, zero_div]
        rw [h0, zero_smul, zero_smul, sub_zero, norm_zero]
        exact mul_nonneg (norm_nonneg _) (by positivity)
    refine (tsum_of_norm_bounded ((aooX_summable v).hasSum.mul_right _) hb).trans
      (le_of_eq ?_)
    rw [← aooX_norm_eq]
    ring

/-- **The torus operator at a periodisation.** For a `D`-local interaction `v` with
`‖v‖ ≤ 1/4` and `(1 + j) D < L`, `‖R_L(P_L v) - P_L(R v)‖_L ≤ ρ^j ‖v‖ / 2`, `ρ = 21/43`. -/
theorem aooLimit_aooRL_aooLimitPer_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {D L : ℕ} [NeZero L] {v : AooX} (hv : aooLimitLocal D v) (hv4 : ‖v‖ ≤ 1 / 4) (j : ℕ)
    (hL : (1 + j) * D < L) :
    aooNormL L (aooRL L w z (aooLimitPer L v) - aooLimitPer L (aooR w z v)) ≤
      (21 / 43 : ℝ) ^ j * ‖v‖ / 2 := by
  have hv3 : ‖v‖ ≤ 1 / 3 := hv4.trans (by norm_num)
  have hU := aooTorusInv_aooLimitPer L v
  have hUn : aooNormL L (aooLimitPer L v) ≤ 1 / 3 := (aooNormL_aooLimitPer_le L v).trans hv3
  have hcoef : ∀ B : Finset (AooTL L), B.Nonempty →
      (aooRL L w z (aooLimitPer L v) - aooLimitPer L (aooR w z v)) B =
        (aooTorusG L w z (aooTorusPivot L) (aooLimitPer L v) -
          aooLimitSymL L (aooLimitPi L (aooLimitPrim w z v))).1 B := by
    intro B hB
    rw [Pi.sub_apply, aooWl1_sub_apply,
      aooRL_apply_eq_aooTorusG hw0 hw1 hz hU hUn (aooTorusPivot_mem L) hB,
      aooLimit_aooR_eq hw0 hw1 hz hv4, aooLimitPer_aooDop_eq_sym _ hB]
  have h1 := aooTorus_aooNormL_le_of_coeff_eq _ hcoef
  have h2 := aooLimit_norm_aooTorusG_sub_le hw0 hw1 hz hv hv4 j hL
  have hN := aooTorusOp_sq_pos L
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact h2.trans (le_of_eq (by ring))

/-- **The torus scalar at a periodisation.** For a `D`-local interaction `v` with `‖v‖ ≤ 1/4`
and `(1 + j) D < L`, `|c_L(P_L v) - c(v)| ≤ ρ^j ‖v‖`, `ρ = 21/43`. -/
theorem aooLimit_aooCL_aooLimitPer_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {D L : ℕ} [NeZero L] {v : AooX} (hv : aooLimitLocal D v) (hv4 : ‖v‖ ≤ 1 / 4) (j : ℕ)
    (hL : (1 + j) * D < L) :
    ‖aooCL L w z (aooLimitPer L v) - aooC w z v‖ ≤ (21 / 43 : ℝ) ^ j * ‖v‖ := by
  have hv3 : ‖v‖ ≤ 1 / 3 := hv4.trans (by norm_num)
  have hU := aooTorusInv_aooLimitPer L v
  have hUn : aooNormL L (aooLimitPer L v) ≤ 1 / 3 := (aooNormL_aooLimitPer_le L v).trans hv3
  have hN := aooTorusOp_sq_pos L
  have hLne : ((L : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have e1 := aooCL_eq_aooTorusG hw0 hw1 hz hU hUn (aooTorusPivot_mem L)
  have e2 : aooC w z v =
      (aooLimitSymL L (aooLimitPi L (aooLimitPrim w z v))).1 ∅ / ((L : ℂ) ^ 2) := by
    rw [aooLimit_aooC_eq hw0 hw1 hz hv4, aooLimitSymL_coeff_empty, aooLimitPi_apply_empty,
      mul_div_cancel_left₀ _ hLne]
  have h1 := aooWl1_norm_apply_le (aooTorusG L w z (aooTorusPivot L) (aooLimitPer L v) -
    aooLimitSymL L (aooLimitPi L (aooLimitPrim w z v))) ∅
  have h2 := aooLimit_norm_aooTorusG_sub_le hw0 hw1 hz hv hv4 j hL
  rw [e1, e2, ← sub_div, ← aooWl1_sub_apply, norm_div, norm_pow, Complex.norm_natCast,
    div_le_iff₀ hN]
  exact h1.trans (h2.trans (le_of_eq (by ring)))

end

end Ising3D
