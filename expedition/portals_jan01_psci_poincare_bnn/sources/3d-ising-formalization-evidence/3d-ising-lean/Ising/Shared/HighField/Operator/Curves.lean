import Ising.Shared.HighField.Operator.Operator
import Ising.Shared.HighField.Operator.Analytic

/-!
# AOO construction, stage S5: holomorphic curves through the operator

Let `U ⊆ {|z| ≤ 1/32}` be open and `z ↦ u(z)` a holomorphic curve in the interaction space with
`‖u(z)‖ ≤ 1/4` on `U`. Then `z ↦ R(z, u(z))` is a holomorphic curve (`aooR_differentiableOn`)
and `z ↦ c(z, u(z))` is a holomorphic function (`aooC_differentiableOn`) on `U`.

The proof follows the construction: the conditional increment is linear and continuous in `u`
(`aooHRowCLM`), the activity is linear in `z` (`aooAlpha_eq_smul`), so `Y = α e^H` and the row
`Y / (1 + Y)` are holomorphic along the curve (`aooRow_differentiableOn`); the iterates of the
moment recursion are holomorphic by induction (series with `ℓ¹`-continuous domination,
`aoo_differentiableOn_tsum`), hence so are the moments, their uniform limit
(`aooMoments_differentiableOn`); the one-forms `ω`, `ν` are again such series
(`aooOmega_differentiableOn`, `aooNu_differentiableOn`), their radial primitives are uniform
limits of Riemann sums (`aoo_radial_differentiableOn`), and the source term is a power series
in `z` (`aooSource_differentiableOn`).
-/

open Filter Topology Set

namespace Ising3D

/-! ### Linear structure of the building blocks -/

/-- The coefficients of arbitrary finite sets are additive in the interaction. -/
theorem aooCoef_add (u u' : AooX) (B : Finset AooL2) :
    aooCoef (u + u') B = aooCoef u B + aooCoef u' B := by
  unfold aooCoef
  split
  · rfl
  · simp

/-- The coefficients of arbitrary finite sets are homogeneous in the interaction. -/
theorem aooCoef_smul (r : ℂ) (u : AooX) (B : Finset AooL2) :
    aooCoef (r • u) B = r * aooCoef u B := by
  unfold aooCoef
  split
  · rfl
  · simp

/-- The conditional increment is additive in the interaction. -/
theorem aooHRow_add (u u' : AooX) (i : AooL2) :
    aooHRow (u + u') i = aooHRow u i + aooHRow u' i := by
  refine Subtype.ext (funext fun p ↦ ?_)
  show (aooHRow (u + u') i).1 p = (aooHRow u i).1 p + (aooHRow u' i).1 p
  rw [aooHRow_apply, aooHRow_apply, aooHRow_apply]
  by_cases h : p.2 = ∅ ∧ i ∉ p.1
  · simp [aooHRowFun, h, aooCoef_add]
  · simp [aooHRowFun, h]

/-- The conditional increment is homogeneous in the interaction. -/
theorem aooHRow_smul (r : ℂ) (u : AooX) (i : AooL2) :
    aooHRow (r • u) i = r • aooHRow u i := by
  refine Subtype.ext (funext fun p ↦ ?_)
  show (aooHRow (r • u) i).1 p = r * (aooHRow u i).1 p
  rw [aooHRow_apply, aooHRow_apply]
  by_cases h : p.2 = ∅ ∧ i ∉ p.1
  · simp [aooHRowFun, h, aooCoef_smul]
  · simp [aooHRowFun, h]

/-- The conditional increment `u ↦ H_i(u)` as a continuous linear map of norm at most `1`. -/
noncomputable def aooHRowCLM (i : AooL2) : AooX →L[ℂ] AooMix :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ aooHRow u i, fun u u' ↦ aooHRow_add u u' i⟩, fun r u ↦ aooHRow_smul r u i⟩ 1
    fun u ↦ by
      rw [one_mul]
      exact norm_aooHRow_le u i

/-- The inclusion of the incoming algebra into the mixed algebra is `ℂ`-linear. -/
theorem aooMixOfAlg_smul (r : ℂ) (f : AooAlg) : aooMixOfAlg (r • f) = r • aooMixOfAlg f := by
  refine Subtype.ext (funext fun p ↦ ?_)
  show (if p.1 = ∅ then r * f.1 p.2 else 0) = r * (if p.1 = ∅ then f.1 p.2 else 0)
  split <;> simp

/-- The outgoing coefficient `F ↦ F_C` as a continuous linear map of norm at most `1`. -/
noncomputable def aooSliceCLM (C : Finset AooL2) : AooMix →L[ℂ] AooAlg :=
  LinearMap.mkContinuous ⟨⟨fun F ↦ aooSlice F C, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun F ↦ by
    rw [one_mul, ← tsum_norm_aooSlice F]
    exact (summable_norm_aooSlice F).le_tsum C fun _ _ ↦ norm_nonneg _

/-- The constant term `f ↦ f_∅` as a continuous linear functional of norm at most `1`. -/
noncomputable def aooAtZeroCLM : AooAlg →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨aooAtZero, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun f ↦ by
    rw [one_mul]
    exact norm_aooAtZero_le f

/-- The coefficient `u ↦ u_A` as a continuous linear functional of norm at most `1`. -/
noncomputable def aooXCoefCLM (A : AooRooted) : AooX →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ (u : lp (fun _ : AooRooted ↦ ℂ) 1) A, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1
    fun u ↦ by
      rw [one_mul]
      exact aooX_norm_apply_le u A

/-- The activity is linear in `z`: `α_i(z) = z • α_i(1)`. -/
theorem aooAlpha_eq_smul (w : ℝ) (z : ℂ) (i : AooL2) :
    aooAlpha w z i = z • aooAlpha w 1 i := by
  unfold aooAlpha
  rw [one_smul]

/-- The terms of the logarithmic series of the source are bounded by a geometric series:
`‖((-1)^r / (r + 1)) α₀^{r+1}‖ ≤ (7/32)^{r+1}`. -/
theorem aoo_norm_logTerm_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    (r : ℕ) : ‖((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1)‖ ≤ (7 / 32) ^ (r + 1) := by
  have hα : ‖aooAlpha w z 0‖ ≤ 7 / 32 := (norm_aooAlpha_le hw0 hw1 z 0).trans (by linarith)
  have hc : ‖(-1 : ℂ) ^ r / (r + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Nat.cast_add_one,
      Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos r) (by positivity)
  rw [norm_smul]
  calc ‖(-1 : ℂ) ^ r / (r + 1)‖ * ‖aooAlpha w z 0 ^ (r + 1)‖
      ≤ 1 * ‖aooAlpha w z 0‖ ^ (r + 1) :=
        mul_le_mul hc (norm_pow_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (7 / 32) ^ (r + 1) := by
        rw [one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) hα _

/-! ### Holomorphic curves -/

section Curves

variable {w : ℝ} {U : Set ℂ} {u : ℂ → AooX}

/-- Along a holomorphic curve `u`, `z ↦ Y_i(z, u(z)) = α_i(z) e^{H_i(u(z))}` is holomorphic. -/
theorem aooRowY_differentiableOn (hu : DifferentiableOn ℂ u U) (i : AooL2) :
    DifferentiableOn ℂ (fun z ↦ aooRowY w z (u z) i) U := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ aooMixOfAlg (aooAlpha w z i)) U := by
    have e : (fun z : ℂ ↦ aooMixOfAlg (aooAlpha w z i)) =
        fun z : ℂ ↦ z • aooMixOfAlg (aooAlpha w 1 i) := by
      funext z
      rw [aooAlpha_eq_smul, aooMixOfAlg_smul]
    rw [e]
    exact differentiableOn_id.smul_const _
  have hexp : Differentiable ℂ (NormedSpace.exp : AooMix → AooMix) := fun x ↦
    (hasFDerivAt_exp (𝕂 := ℂ)).differentiableAt
  have h2 : DifferentiableOn ℂ (fun z ↦ NormedSpace.exp (aooHRow (u z) i)) U :=
    hexp.comp_differentiableOn ((aooHRowCLM i).differentiable.comp_differentiableOn hu)
  exact h1.mul h2

/-- Along a holomorphic curve `u` in the ball `‖u‖ < 1/3`, the row `z ↦ F_i(z, u(z))` is
holomorphic. -/
theorem aooRow_differentiableOn (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32)
    (hu : DifferentiableOn ℂ u U) (hub : ∀ z ∈ U, ‖u z‖ < 1 / 3) (i : AooL2) :
    DifferentiableOn ℂ (fun z ↦ aooRow w z (u z) i) U := by
  have hY := aooRowY_differentiableOn (w := w) hu i
  have hinv : DifferentiableOn ℂ (fun z ↦ Ring.inverse (1 + aooRowY w z (u z) i)) U := by
    intro z hz
    have hunit : IsUnit (1 + aooRowY w z (u z) i) :=
      (aoo_inverse_one_add ((norm_aooRowY_le hw0 hw1 (hzU z hz) (hub z hz) i).trans_lt
        (by norm_num))).1
    exact (differentiableAt_inverse hunit).comp_differentiableWithinAt z
      ((hY z hz).const_add 1)
  exact hY.mul hinv

/-- Along a holomorphic curve `u` in the ball `‖u‖ < 1/3`, every iterate of the moment
recursion is holomorphic. -/
theorem aooMomentIter_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) (hu : DifferentiableOn ℂ u U)
    (hub : ∀ z ∈ U, ‖u z‖ < 1 / 3) (m : ℕ) (A : AooNE) :
    DifferentiableOn ℂ
      (fun z ↦ aooMomentIter (aooMomentRow w z (u z)) aooMomentNext m A) U := by
  induction m generalizing A with
  | zero => exact differentiableOn_const 0
  | succ m ih =>
    simp only [aooMomentIter_succ]
    refine aoo_differentiableOn_tsum hU (b := fun z C ↦ ‖aooMomentRow w z (u z) A C‖)
      (fun C ↦ ?_) (fun z hz C ↦ ?_) (fun z _ ↦ aooMomentRow_summable w z (u z) A)
      (fun z₀ hz₀ ε hε ↦ ?_)
    · refine DifferentiableOn.mul ((aooSliceCLM C).differentiable.comp_differentiableOn
        (aooRow_differentiableOn hw0 hw1 hzU hu hub (aooPivot A))) ?_
      generalize aooMomentNext A C = o
      cases o with
      | none => exact differentiableOn_const 1
      | some B => exact ih B
    · refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      exact aoo_norm_elim_le (fun B ↦ (norm_aooMomentIter_le (aooMomentRow_summable w z (u z))
        (aooMomentRow_tsum_le hw0 hw1 (hzU z hz) (hub z hz)) (by norm_num) (by norm_num)
        m B).trans (by norm_num)) _
    · have hcont : ContinuousAt (fun z ↦ aooRow w z (u z) (aooPivot A)) z₀ :=
        (aooRow_differentiableOn hw0 hw1 hzU hu hub (aooPivot A)).continuousOn.continuousAt
          (hU.mem_nhds hz₀)
      filter_upwards [Metric.continuousAt_iff'.1 hcont ε hε] with z hz
      rw [dist_eq_norm] at hz
      refine le_trans ?_ hz.le
      rw [← tsum_norm_aooSlice
        (aooRow w z (u z) (aooPivot A) - aooRow w z₀ (u z₀) (aooPivot A))]
      refine Summable.tsum_le_tsum (fun C ↦ ?_)
        ((aooMomentRow_summable w z (u z) A).sub (aooMomentRow_summable w z₀ (u z₀) A)).abs
        (summable_norm_aooSlice _)
      rw [aooSlice_sub]
      exact abs_norm_sub_norm_le _ _

/-- Along a holomorphic curve `u` in the ball `‖u‖ < 1/3`, the moments `z ↦ Γ_A(z, u(z))` are
holomorphic (uniform limit of the iterates). -/
theorem aooMoments_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) (hu : DifferentiableOn ℂ u U)
    (hub : ∀ z ∈ U, ‖u z‖ < 1 / 3) (A : AooNE) :
    DifferentiableOn ℂ (fun z ↦ aooMoments w z (u z) A) U := by
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun (m : ℕ) z ↦ aooMomentIter (aooMomentRow w z (u z)) aooMomentNext m A) ?_
    (Eventually.of_forall fun m ↦ aooMomentIter_differentiableOn hU hw0 hw1 hzU hu hub m A) hU
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun m : ℕ ↦ (21 / 43 : ℝ) ^ (m + 1) / (1 - 21 / 43)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 21 / 43)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).div_const (1 - 21 / 43 : ℝ)
    simpa using h
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm z hz
  rw [dist_comm, dist_eq_norm]
  exact (norm_aooMomentIter_sub_lim_le (aooMomentRow_summable w z (u z))
    (aooMomentRow_tsum_le hw0 hw1 (hzU z hz) (hub z hz)) (by norm_num) (by norm_num)
    m A).trans_lt hm

/-- **Holomorphic orbit series.** For a holomorphic curve `v` in the interaction space and a
uniformly bounded family of holomorphic maps `g_A`, the series
`z ↦ Σ_{A ∋ 0} (v(z)_A / |A|) • g_A(z)` is holomorphic. -/
theorem aoo_orbitSeries_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hU : IsOpen U) {v : ℂ → AooX} (hv : DifferentiableOn ℂ v U)
    {g : AooRooted → ℂ → E} {M : ℝ} (hg : ∀ A, DifferentiableOn ℂ (g A) U)
    (hgM : ∀ z ∈ U, ∀ A, ‖g A z‖ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ ∑' A : AooRooted,
      ((v z : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) • g A z) U := by
  set m : ℝ := |M| with hm
  have hm0 : 0 ≤ m := abs_nonneg M
  refine aoo_differentiableOn_tsum hU
    (b := fun z A ↦ ‖(v z : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * m)
    (fun A ↦ ?_) (fun z hz A ↦ ?_) (fun z _ ↦ (aooX_summable (v z)).mul_right _)
    (fun z₀ hz₀ ε hε ↦ ?_)
  · have h1 : DifferentiableOn ℂ
        (fun z ↦ (v z : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) U :=
      ((aooXCoefCLM A).differentiable.comp_differentiableOn hv).div_const _
    exact h1.smul (hg A)
  · rw [norm_smul]
    exact mul_le_mul (aoo_norm_coef_div_le (v z) A) ((hgM z hz A).trans (le_abs_self M))
      (norm_nonneg _) (norm_nonneg _)
  · have hcont : ContinuousAt v z₀ := hv.continuousOn.continuousAt (hU.mem_nhds hz₀)
    have hpos : 0 < m + 1 := by positivity
    filter_upwards [Metric.continuousAt_iff'.1 hcont (ε / (m + 1)) (div_pos hε hpos)]
      with z hz
    rw [dist_eq_norm] at hz
    have hle : ∀ A : AooRooted,
        abs (‖(v z : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * m -
          ‖(v z₀ : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * m) ≤
        ‖((v z - v z₀ : AooX) : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * m := fun A ↦ by
      rw [← sub_mul, abs_mul, abs_of_nonneg hm0, aooX_sub_apply]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hm0
    have h1 := Summable.tsum_le_tsum hle
      (((aooX_summable (v z)).mul_right m).sub ((aooX_summable (v z₀)).mul_right m)).abs
      ((aooX_summable (v z - v z₀)).mul_right m)
    rw [tsum_mul_right, ← aooX_norm_eq] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right hz.le hm0).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith

/-- Along holomorphic curves `u` (in the ball `‖u‖ < 1/3`) and `v`, `z ↦ ω_{z, u(z)}(v(z))` is
holomorphic. -/
theorem aooOmega_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) (hu : DifferentiableOn ℂ u U)
    (hub : ∀ z ∈ U, ‖u z‖ < 1 / 3) {v : ℂ → AooX} (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z ↦ aooOmega w z (u z) (v z)) U :=
  aoo_orbitSeries_differentiableOn hU hv
    (g := fun A z ↦ aooDop (aooMoments w z (u z) (aooRootedNE A)))
    (fun A ↦ aooDopCLM.differentiable.comp_differentiableOn
      (aooMoments_differentiableOn hU hw0 hw1 hzU hu hub (aooRootedNE A)))
    (fun z hz A ↦ norm_aooDop_aooMoments_le hw0 hw1 (hzU z hz) (hub z hz) (aooRootedNE A))

/-- Along holomorphic curves `u` (in the ball `‖u‖ < 1/3`) and `v`, `z ↦ ν_{z, u(z)}(v(z))` is
holomorphic. -/
theorem aooNu_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) (hu : DifferentiableOn ℂ u U)
    (hub : ∀ z ∈ U, ‖u z‖ < 1 / 3) {v : ℂ → AooX} (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z ↦ aooNu w z (u z) (v z)) U :=
  aoo_orbitSeries_differentiableOn hU hv
    (g := fun A z ↦ aooAtZero (aooMoments w z (u z) (aooRootedNE A)))
    (fun A ↦ aooAtZeroCLM.differentiable.comp_differentiableOn
      (aooMoments_differentiableOn hU hw0 hw1 hzU hu hub (aooRootedNE A)))
    (fun z hz A ↦ (norm_aooAtZero_le _).trans
      (norm_aooMoments_le hw0 hw1 (hzU z hz) (hub z hz) (aooRootedNE A)))

/-- **Holomorphic radial primitives.** Let `Ω(z; a, v)` be holomorphic along holomorphic curves
`a` in the ball `‖a‖ < 1/3` (with `v = u`), and base-point Lipschitz with constant `b ‖v‖` on
that ball. Then for a holomorphic curve `u` with `‖u‖ ≤ 1/4`, the radial primitive
`z ↦ ∫₀¹ Ω(z; t u(z), u(z)) dt` is holomorphic. -/
theorem aoo_radial_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℂ ℝ E] [CompleteSpace E] (hU : IsOpen U)
    {Ω : ℂ → AooX → AooX → E} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ a : ℂ → AooX, DifferentiableOn ℂ a U → (∀ z ∈ U, ‖a z‖ < 1 / 3) →
      DifferentiableOn ℂ (fun z ↦ Ω z (a z) (u z)) U)
    (h3 : ∀ z ∈ U, ∀ a a' v : AooX, ‖a‖ < 1 / 3 → ‖a'‖ < 1 / 3 →
      ‖Ω z a v - Ω z a' v‖ ≤ b * ‖a - a'‖ * ‖v‖)
    (hu : DifferentiableOn ℂ u U) (hub4 : ∀ z ∈ U, ‖u z‖ ≤ 1 / 4) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in (0 : ℝ)..1, Ω z ((t : ℂ) • u z) (u z)) U := by
  have hts : ∀ z ∈ U, ∀ r ∈ Icc (0 : ℝ) 1, ‖(r : ℂ) • u z‖ < 1 / 3 := fun z hz r hr ↦ by
    rw [aoo_norm_real_smul, abs_of_nonneg hr.1]
    nlinarith [hr.2, hr.1, hub4 z hz, norm_nonneg (u z)]
  refine aoo_differentiableOn_integral hU (L := b * (1 / 4) * (1 / 4)) (by positivity)
    (fun t ht ↦ hd (fun z ↦ (t : ℂ) • u z) (hu.const_smul (t : ℂ)) (fun z hz ↦ hts z hz t ht))
    (fun z hz s hs t ht ↦ ?_)
  refine (h3 z hz _ _ (u z) (hts z hz t ht) (hts z hz s hs)).trans ?_
  have e : (t : ℂ) • u z - (s : ℂ) • u z = ((t - s : ℝ) : ℂ) • u z := by
    rw [Complex.ofReal_sub]
    exact (sub_smul _ _ _).symm
  rw [e, aoo_norm_real_smul]
  have h4 := hub4 z hz
  have h0 := norm_nonneg (u z)
  have ha2 : ‖u z‖ * ‖u z‖ ≤ 1 / 4 * (1 / 4) := mul_le_mul h4 h4 h0 (by norm_num)
  calc b * (|t - s| * ‖u z‖) * ‖u z‖ = b * |t - s| * (‖u z‖ * ‖u z‖) := by ring
    _ ≤ b * |t - s| * (1 / 4 * (1 / 4)) :=
        mul_le_mul_of_nonneg_left ha2 (mul_nonneg hb (abs_nonneg _))
    _ = b * (1 / 4) * (1 / 4) * |t - s| := by ring

/-- The source term `z ↦ 𝒟[log(1 + α₀(z))]` is holomorphic on an open subset of the disc
`|z| ≤ 1/32`. -/
theorem aooSource_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) : DifferentiableOn ℂ (fun z ↦ aooSource w z) U := by
  have hser : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1)) U := by
    refine aoo_differentiableOn_tsum hU (b := fun _ r ↦ (7 / 32 : ℝ) ^ (r + 1))
      (fun r ↦ ?_) (fun z hz r ↦ aoo_norm_logTerm_le hw0 hw1 (hzU z hz) r) (fun _ _ ↦ ?_)
      (fun z₀ _ ε hε ↦ ?_)
    · have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ aooAlpha w z 0) U := by
        have e : (fun z : ℂ ↦ aooAlpha w z 0) = fun z : ℂ ↦ z • aooAlpha w 1 0 :=
          funext fun z ↦ aooAlpha_eq_smul w z 0
        rw [e]
        exact differentiableOn_id.smul_const _
      exact (h1.pow (r + 1)).const_smul ((-1 : ℂ) ^ r / (r + 1))
    · exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num)
        (by norm_num))
    · exact Eventually.of_forall fun z ↦ by simpa using hε.le
  exact aooDopCLM.differentiable.comp_differentiableOn hser

/-- **Holomorphic curves through `R`.** If `u` is a holomorphic curve with `‖u(z)‖ ≤ 1/4` on an
open subset `U` of the disc `|z| ≤ 1/32`, then `z ↦ R(z, u(z))` is holomorphic on `U`. -/
theorem aooR_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) (hu : DifferentiableOn ℂ u U)
    (hub4 : ∀ z ∈ U, ‖u z‖ ≤ 1 / 4) : DifferentiableOn ℂ (fun z ↦ aooR w z (u z)) U := by
  have hint := aoo_radial_differentiableOn (Ω := fun z a v ↦ aooOmega w z a v) hU
    (b := 336 / 473) (by norm_num)
    (fun a ha hab ↦ aooOmega_differentiableOn hU hw0 hw1 hzU ha hab hu)
    (fun z hz a a' v ha ha' ↦ norm_aooOmega_sub_left_le hw0 hw1 (hzU z hz) ha ha' v) hu hub4
  refine ((aooSource_differentiableOn hU hw0 hw1 hzU).add hint).congr fun z hz ↦ ?_
  have h3 : ‖u z‖ < 1 / 3 := lt_of_le_of_lt (hub4 z hz) (by norm_num)
  unfold aooR
  simp only [h3, ↓reduceIte]
  rfl

/-- **Holomorphic curves through `c`.** If `u` is a holomorphic curve with `‖u(z)‖ ≤ 1/4` on
an open subset `U` of the disc `|z| ≤ 1/32`, then `z ↦ c(z, u(z))` is holomorphic on `U`. -/
theorem aooC_differentiableOn (hU : IsOpen U) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hzU : ∀ z ∈ U, ‖z‖ ≤ 1 / 32) (hu : DifferentiableOn ℂ u U)
    (hub4 : ∀ z ∈ U, ‖u z‖ ≤ 1 / 4) : DifferentiableOn ℂ (fun z ↦ aooC w z (u z)) U := by
  have hint := aoo_radial_differentiableOn (Ω := fun z a v ↦ aooNu w z a v) hU
    (b := 672 / 473) (by norm_num)
    (fun a ha hab ↦ aooNu_differentiableOn hU hw0 hw1 hzU ha hab hu)
    (fun z hz a a' v ha ha' ↦ norm_aooNu_sub_left_le hw0 hw1 (hzU z hz) ha ha' v) hu hub4
  have hlog : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (1 + z * ((w ^ 6 : ℝ) : ℂ))) U := by
    refine DifferentiableOn.clog ((differentiableOn_id.mul_const _).const_add 1)
      (fun z hz ↦ Complex.mem_slitPlane_of_norm_lt_one ?_)
    have hw6 : w ^ 6 ≤ 1 := pow_le_one₀ hw0 hw1
    have hw6' : 0 ≤ w ^ 6 := by positivity
    show ‖z * ((w ^ 6 : ℝ) : ℂ)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw6']
    nlinarith [hzU z hz, norm_nonneg z]
  refine (hlog.add hint).congr fun z hz ↦ ?_
  have h3 : ‖u z‖ < 1 / 3 := lt_of_le_of_lt (hub4 z hz) (by norm_num)
  unfold aooC
  simp only [h3, ↓reduceIte]
  rfl

end Curves

end Ising3D
