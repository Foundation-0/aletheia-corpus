import Ising.PaperII.Results.Definitions.FieldIdentification
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.Arithmetic.Folding.Boundary
import Ising.Shared.HighField.Operator.Main
import Ising.Shared.HighField.Operator.Moments

set_option autoImplicit false

/-!
# Paper II challenge: C42 to C44 (section 6, the layer equation)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-- Two bounded solutions of a moment recursion whose rows have `ℓ¹` norm at most `ρ < 1`
coincide. -/
theorem chLy_aux_moment_unique {ν γ 𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]
    {S : ν → γ → 𝔸} {nxt : ν → γ → Option ν} {ρ : ℝ}
    (hs : ∀ a, Summable fun c ↦ ‖S a c‖) (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {G G' : ν → 𝔸} (hG : ∃ M : ℝ, ∀ a, ‖G a‖ ≤ M)
    (hG' : ∃ M : ℝ, ∀ a, ‖G' a‖ ≤ M)
    (heq : ∀ a, G a = ∑' c, S a c * (nxt a c).elim 1 G)
    (heq' : ∀ a, G' a = ∑' c, S a c * (nxt a c).elim 1 G') : G = G' := by
  obtain ⟨M, hM⟩ := hG
  obtain ⟨M', hM'⟩ := hG'
  have hel : ∀ (H : ν → 𝔸) (N : ℝ), (∀ a, ‖H a‖ ≤ N) → ∀ o : Option ν,
      ‖o.elim 1 H‖ ≤ max ‖(1 : 𝔸)‖ N := by
    intro H N hN o
    cases o with
    | none => exact le_max_left _ _
    | some b => exact (hN b).trans (le_max_right _ _)
  have hbd : ∀ n : ℕ, ∀ a, ‖G a - G' a‖ ≤ ρ ^ n * (M + M') := by
    intro n
    induction n with
    | zero =>
      intro a
      rw [pow_zero, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hM a) (hM' a))
    | succ n ih =>
      intro a
      have hn0 : 0 ≤ ρ ^ n * (M + M') := (norm_nonneg _).trans (ih a)
      have h1 := Ising3D.aoo_row_tsum_le (hs a) (hρ a) ((norm_nonneg _).trans (le_max_left _ _))
        (fun c ↦ hel G M hM (nxt a c))
      have h2 := Ising3D.aoo_row_tsum_le (hs a) (hρ a) ((norm_nonneg _).trans (le_max_left _ _))
        (fun c ↦ hel G' M' hM' (nxt a c))
      have h3 := Ising3D.aoo_row_tsum_le (hs a) (hρ a) hn0
        (fun c ↦ Ising3D.aoo_norm_elim_sub_le hn0 ih (nxt a c))
      rw [heq a, heq' a, ← h1.1.tsum_sub h2.1]
      simp only [← mul_sub]
      refine h3.2.trans (le_of_eq ?_)
      ring
  funext a
  have hlim : Tendsto (fun n : ℕ ↦ ρ ^ n * (M + M')) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (M + M')
  have h0 : ‖G a - G' a‖ ≤ 0 := ge_of_tendsto' hlim fun n ↦ hbd n a
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- `√y ∈ [0, 1]` for `y ≤ 1`. -/
theorem chLy_aux_sqrt_le_one {y : ℝ} (hy1 : y ≤ 1) : Real.sqrt y ≤ 1 :=
  (Real.sqrt_le_sqrt hy1).trans_eq Real.sqrt_one

/-- `e^{-2K} = √y` for `K = -¼ log y`. -/
theorem chLy_aux_exp_eq {y : ℝ} (hy0 : 0 < y) :
    Real.exp (-2 * Ising3D.p2D_K y) = Real.sqrt y := by
  rw [sqrt_eq_exp_couplingOf hy0, couplingOf_eq_p2D_K]

/-- The layer maps satisfy the hypotheses `BoundaryData` of C17. -/
theorem chLy_aux_boundaryData {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    BoundaryData y (layerR (Real.sqrt y)) (layerC (Real.sqrt y)) := by
  have hD := Ising3D.p2S_boundaryData_aoo hy0 hy1
  rw [chLy_aux_exp_eq hy0] at hD
  rw [layerR_eq, layerC_eq]
  exact ⟨hD.maps_ball, hD.contraction, hD.lipschitz, fun t ht U hU hfix ↦
    (hD.physical t ht U hU hfix).trans
      (ch_fy_eq y hy0 hy1 (mem_ball_zero_iff.2 (ht.trans (by norm_num)))).symm⟩

/-- The physical `f_y` is admissible. -/
theorem chLy_aux_admissible {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : IsAdmissible (fy y) := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1).1
  have hC := Ising3D.hfScalar_mem_class hK
  have hfy := ch_fy_eq y hy0 hy1
  have hmag : ∀ t : ℂ, ‖t‖ < 1 →
      magnetizationOf (fy y) t = Ising3D.hfScalarMag (Ising3D.p2D_f y) t := by
    intro t ht
    have hev : fy y =ᶠ[𝓝 t] Ising3D.p2D_f y :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)) hfy
    rw [magnetizationOf, Ising3D.hfScalarMag, hev.deriv_eq]
  have hs : ∀ s : ℝ, 0 < s → s < 1 → ‖(s : ℂ)‖ < 1 := fun s hs0 hs1 ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact hs1
  refine ⟨hC.differentiableOn.congr hfy, (hfy (mem_ball_self one_pos)).trans hC.map_zero,
    fun t ht ↦ ?_, fun s hs0 hs1 ↦ ?_⟩
  · rw [hmag t ht]
    exact hC.mag_re_nonneg t ht
  · rw [hmag s (hs s hs0 hs1)]
    refine ⟨hC.mag_im_eq_zero s hs0 hs1, ?_, hC.mag_re_le_one s hs0 hs1⟩
    exact hC.mag_re_nonneg s (hs s hs0 hs1)

/-- A fixed point of a `1/2`-contraction of `D_X` is unique. -/
theorem chLy_aux_fixed_unique {X : Type*} [NormedAddCommGroup X] {R : X → X}
    (hR : ∀ U W : X, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 → ‖R U - R W‖ ≤ 1 / 2 * ‖U - W‖)
    {U W : X} (hU : ‖U‖ ≤ 1 / 4) (hW : ‖W‖ ≤ 1 / 4) (hUf : U = R U) (hWf : W = R W) :
    U = W := by
  have h := hR U W hU hW
  rw [← hUf, ← hWf] at h
  have h0 : ‖U - W‖ ≤ 0 := by linarith [norm_nonneg (U - W)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- `R_0(0) = 0`: the activity vanishes at `t = 0`. -/
theorem chLy_aux_aooR_zero (w : ℝ) : Ising3D.aooR w 0 0 = 0 := by
  have hdop : Ising3D.aooDop 0 = 0 := by
    simpa using Ising3D.aooDop_smul 0 0
  have hα : Ising3D.aooAlpha w 0 0 = 0 := by
    rw [Ising3D.aooAlpha_eq_smul, zero_smul]
  have hΩ : Ising3D.aooOmega w 0 0 0 = 0 := by
    simp [Ising3D.aooOmega]
  simp [Ising3D.aooR, Ising3D.aooSource, hα, hΩ, hdop]

/-- The fixed point `U_*` is holomorphic on `|t| < 1/32`. -/
theorem chLy_aux_ustar_differentiableOn {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    DifferentiableOn ℂ (Ising3D.aooUStar w) (ball 0 (1 / 32)) := by
  have hzU : ∀ z ∈ ball (0 : ℂ) (1 / 32), ‖z‖ ≤ 1 / 32 := fun z hz ↦
    (mem_ball_zero_iff.1 hz).le
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun (n : ℕ) z ↦ (Ising3D.aooR w z)^[n] 0) ?_
    (Eventually.of_forall fun n ↦ Ising3D.aooR_iterate_differentiableOn hw0 hw1 n) isOpen_ball
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (1 / 2 : ℝ)
    simpa using h
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (Ising3D.norm_aooR_iterate_sub_aooUStar_le hw0 hw1 (hzU z hz) n) hn

/-- An injective sequence tending to `0` tends to `0` in the punctured neighbourhood filter. -/
theorem chLy_aux_tendsto_punctured {tj : ℕ → ℂ} (hinj : Function.Injective tj)
    (hlim : Tendsto tj atTop (𝓝 0)) : Tendsto tj atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
  have h := hinj.tendsto_cofinite.eventually (eventually_cofinite_ne 0)
  rw [Nat.cofinite_eq_atTop] at h
  exact h

set_option linter.unusedVariables false in
/-- **C42 (eq:layer-moments, the moments of the layer transformation).** For `0 < y ≤ 1`,
`|t| ≤ 1/32` and `U ∈ D_X`, the moments `Γ_A(U; n)` satisfy (eq:layer-moments),
`Γ_A = Σ_C P_{i,C}(U; n) Γ_{(A \ {i}) ∪ C}` with `i = min A` and `Γ_∅ = 1`; they form the unique
bounded solution, and `sup_{A ≠ ∅} ‖Γ_A‖_𝒜 ≤ 1/2`. -/
theorem layer_moments (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (t : ℂ) (ht : ‖t‖ ≤ 1 / 32)
    (U : LayerX) (hU : ‖U‖ ≤ 1 / 4) :
    (∀ A : LayerNE, layerMoments (Real.sqrt y) t U A =
      ∑' C : Finset LayerSite, layerSlice (layerP (Real.sqrt y) t U (layerPivot A)) C *
        (if h : ((A.1.erase (layerPivot A)) ∪ C).Nonempty then
          layerMoments (Real.sqrt y) t U ⟨(A.1.erase (layerPivot A)) ∪ C, h⟩ else 1)) ∧
    (∀ A : LayerNE, ‖layerMoments (Real.sqrt y) t U A‖ ≤ 1 / 2) ∧
    ∀ Γ : LayerNE → LayerAlg, (∃ M : ℝ, ∀ A, ‖Γ A‖ ≤ M) →
      (∀ A : LayerNE, Γ A =
        ∑' C : Finset LayerSite, layerSlice (layerP (Real.sqrt y) t U (layerPivot A)) C *
          (if h : ((A.1.erase (layerPivot A)) ∪ C).Nonempty then
            Γ ⟨(A.1.erase (layerPivot A)) ∪ C, h⟩ else 1)) →
      Γ = layerMoments (Real.sqrt y) t U := by
  have hw0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hw1 := chLy_aux_sqrt_le_one hy1
  have hU3 : ‖U‖ < 1 / 3 := lt_of_le_of_lt hU (by norm_num)
  rw [layerMoments_eq]
  refine ⟨fun A ↦ Ising3D.aooMoments_eq hw0 hw1 ht hU3 A,
    fun A ↦ (Ising3D.norm_aooMoments_le hw0 hw1 ht hU3 A).trans (by norm_num),
    fun Γ hΓ hΓeq ↦ ?_⟩
  refine chLy_aux_moment_unique (nxt := Ising3D.aooMomentNext)
    (Ising3D.aooMomentRow_summable _ t U) (Ising3D.aooMomentRow_tsum_le hw0 hw1 ht hU3)
    (by norm_num) (by norm_num) hΓ ⟨21 / 43, Ising3D.norm_aooMoments_le hw0 hw1 ht hU3⟩
    (fun A ↦ ?_) (fun A ↦ ?_)
  · exact (hΓeq A).trans
      (tsum_congr fun C ↦ (congrArg (_ * ·) (Ising3D.aooMomentNext_elim Γ A C)).symm)
  · exact (Ising3D.aooMoments_eq hw0 hw1 ht hU3 A).trans
      (tsum_congr fun C ↦ (congrArg (_ * ·) (Ising3D.aooMomentNext_elim _ A C)).symm)

/-- **C43 (Theorem `thm:layer-pressure`, uniqueness from the layer equation).** For every finite
`K ≥ 0` (`0 < y ≤ 1`, `w = e^{-2K} = √y`) and `|t| ≤ 1/32`, the map `R_t` of (eq:layer-maps) takes
`D_X` into itself, and for `U, W ∈ D_X` (eq:boundary-contraction)
`‖R_t(U) - R_t(W)‖_X ≤ ½ ‖U - W‖_X`, `|c_t(U) - c_t(W)| ≤ ‖U - W‖_X`; so `R_t` has a unique fixed
point in `D_X`. The fixed point `U_*(t)` is holomorphic for `|t| < 1/32`, vanishes at `t = 0` and
satisfies `U_*(t) = R_t(U_*(t))`, `f_y(t) = c_t(U_*(t))` (eq:boundary-identification). Let `F` be
holomorphic on the disk `𝔻`. If for a sequence of distinct `t_j → 0` with `|t_j| < 1/32` there are
`U_j ∈ D_X` with `U_j = R_{t_j}(U_j)` and `F(t_j) = c_{t_j}(U_j)`, then `F = f_y` on `𝔻` and
`3K + F(1⁻) = ψ_3D(y, 0)`. -/
theorem layer_pressure (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U : LayerX, ‖U‖ ≤ 1 / 4 → ‖layerR (Real.sqrt y) t U‖ ≤ 1 / 4) ∧
    (∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U W : LayerX, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 →
      ‖layerR (Real.sqrt y) t U - layerR (Real.sqrt y) t W‖ ≤ 1 / 2 * ‖U - W‖ ∧
      ‖layerC (Real.sqrt y) t U - layerC (Real.sqrt y) t W‖ ≤ ‖U - W‖) ∧
    (∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∃! U : LayerX, ‖U‖ ≤ 1 / 4 ∧ U = layerR (Real.sqrt y) t U) ∧
    (∃ Ustar : ℂ → LayerX, DifferentiableOn ℂ Ustar (ball 0 (1 / 32)) ∧ Ustar 0 = 0 ∧
      ∀ t : ℂ, ‖t‖ < 1 / 32 → ‖Ustar t‖ ≤ 1 / 4 ∧
        Ustar t = layerR (Real.sqrt y) t (Ustar t) ∧
        fy y t = layerC (Real.sqrt y) t (Ustar t)) ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
    ∀ tj : ℕ → ℂ, Function.Injective tj → Tendsto tj atTop (𝓝 0) → (∀ j, ‖tj j‖ < 1 / 32) →
    ∀ Uj : ℕ → LayerX, (∀ j, ‖Uj j‖ ≤ 1 / 4 ∧ Uj j = layerR (Real.sqrt y) (tj j) (Uj j) ∧
        F (tj j) = layerC (Real.sqrt y) (tj j) (Uj j)) →
      Set.EqOn F (fy y) (ball 0 1) ∧
      ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
        3 * couplingOf y + ℓ = pressure3D y 0 := by
  have hw0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hw1 := chLy_aux_sqrt_le_one hy1
  have hD := chLy_aux_boundaryData hy0 hy1
  have hfy := ch_fy_eq y hy0 hy1
  have huniq : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U : LayerX, ‖U‖ ≤ 1 / 4 →
      U = layerR (Real.sqrt y) t U → U = Ising3D.aooUStar (Real.sqrt y) t := by
    intro t ht U hU hfix
    refine chLy_aux_fixed_unique (hD.contraction t ht) hU
      (Ising3D.aooUStar_mem_closed hw0 hw1 ht) hfix ?_
    rw [layerR_eq]
    exact Ising3D.aooUStar_fixed_closed hw0 hw1 ht
  refine ⟨hD.maps_ball, fun t ht U W hU hW ↦ ⟨hD.contraction t ht U W hU hW,
    hD.lipschitz t ht U W hU hW⟩, fun t ht ↦ ?_, ?_, ?_⟩
  · refine ⟨Ising3D.aooUStar (Real.sqrt y) t, ⟨Ising3D.aooUStar_mem_closed hw0 hw1 ht, ?_⟩,
      fun U hU ↦ huniq t ht U hU.1 hU.2⟩
    rw [layerR_eq]
    exact Ising3D.aooUStar_fixed_closed hw0 hw1 ht
  · have h0 : ‖(0 : ℂ)‖ ≤ 1 / 32 := by norm_num
    have hfix : ∀ t : ℂ, ‖t‖ < 1 / 32 → Ising3D.aooUStar (Real.sqrt y) t =
        layerR (Real.sqrt y) t (Ising3D.aooUStar (Real.sqrt y) t) := fun t ht ↦ by
      rw [layerR_eq]
      exact Ising3D.aooUStar_fixed_closed hw0 hw1 ht.le
    refine ⟨Ising3D.aooUStar (Real.sqrt y), chLy_aux_ustar_differentiableOn hw0 hw1, ?_,
      fun t ht ↦ ⟨Ising3D.aooUStar_mem_closed hw0 hw1 ht.le, hfix t ht, ?_⟩⟩
    · refine (huniq 0 h0 0 (by norm_num) ?_).symm
      rw [layerR_eq]
      exact (chLy_aux_aooR_zero _).symm
    · exact (hD.physical t ht _ (Ising3D.aooUStar_mem_closed hw0 hw1 ht.le) (hfix t ht)).symm
  · intro F hF tj hinj hlim htj Uj hUj
    have hval : ∀ j, F (tj j) = Ising3D.p2D_f y (tj j) := fun j ↦ by
      obtain ⟨hU, hfix, hFc⟩ := hUj j
      rw [hFc, hD.physical (tj j) (htj j) (Uj j) hU hfix]
      exact hfy (mem_ball_zero_iff.2 ((htj j).trans (by norm_num)))
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = Ising3D.p2D_f y z :=
      (chLy_aux_tendsto_punctured hinj hlim).frequently (Frequently.of_forall hval)
    have hEq := (Ising3D.p2D_identity hy0 hy1 hF).1 0 (by norm_num) hfreq
    refine ⟨fun t ht ↦ (hEq ht).trans (hfy ht).symm, ?_⟩
    obtain ⟨-, h2⟩ := Ising3D.p2D_field_of_eqOn hy0 hy1 hEq
    refine ⟨_, h2, ?_⟩
    rw [chU_aux_K, chU_aux_psi hy0 hy1]
    ring

/-- **C44 (Theorem `thm:boundary-stability` for the layer maps, stability of the normalized
pressure).** Let `R_t`, `c_t` be the maps of C43, at `0 < y ≤ 1`. They satisfy the hypotheses
`BoundaryData` of C17, and the physical `f_y` is admissible (eq:scalar-positivity). Let `F` be
admissible. Its real radial limit `F(1⁻)` exists. Fix `0 < r₀ < 1/32` and `v(t) ∈ D_X` on
`|t| ≤ r₀`, with no continuity assumption, and let `ε, η, δ = η + 2ε` be the residuals
(eq:boundary-residuals). For `r₀ < r < R < 1` and `θ = log(R/r)/log(R/r₀)`,
`sup_{|t| ≤ r} |F(t) - f_y(t)| ≤ δ^θ [-2 log(1 - R)]^{1-θ}` (eq:scalar-stability); with
`A = log(1/r₀)` and `θ_h = h/(A - h)`, for `0 < h < A/2`,
`|3K + F(1⁻) - ψ_3D(y, 0)| ≤ h + δ^{θ_h} [-2 log(1 - e^{-h})]^{1-θ_h}` (eq:scalar-endpoint). If both
residuals vanish, `F = f_y` on `𝔻` and the zero-field pressures agree. For fixed `r₀` the error
at zero field is `O(log log(1/δ)/log(1/δ))` as `δ ↓ 0`, uniformly in `K`. -/
theorem layer_boundary_stability :
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      BoundaryData y (layerR (Real.sqrt y)) (layerC (Real.sqrt y)) ∧ IsAdmissible (fy y) ∧
      ∀ F : ℂ → ℂ, IsAdmissible F →
        ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
          ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 32 → ∀ v : ℂ → LayerX,
            (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4) →
          ∀ ε η δ : ℝ,
            ε = sSup ((fun t : ℂ ↦ ‖v t - layerR (Real.sqrt y) t (v t)‖) '' closedBall 0 r₀) →
            η = sSup ((fun t : ℂ ↦ ‖F t - layerC (Real.sqrt y) t (v t)‖) '' closedBall 0 r₀) →
            δ = η + 2 * ε →
            (BddAbove ((fun t : ℂ ↦ ‖v t - layerR (Real.sqrt y) t (v t)‖) '' closedBall 0 r₀) ∧
              BddAbove ((fun t : ℂ ↦ ‖F t - layerC (Real.sqrt y) t (v t)‖) '' closedBall 0 r₀)) ∧
            (∀ r ρ : ℝ, r₀ < r → r < ρ → ρ < 1 → ∀ θ : ℝ,
              θ = Real.log (ρ / r) / Real.log (ρ / r₀) →
              (∀ t : ℂ, ‖t‖ ≤ r →
                ‖F t - fy y t‖ ≤ δ ^ θ * (-2 * Real.log (1 - ρ)) ^ (1 - θ)) ∧
              sSup ((fun t : ℂ ↦ ‖F t - fy y t‖) '' closedBall 0 r) ≤
                δ ^ θ * (-2 * Real.log (1 - ρ)) ^ (1 - θ)) ∧
            (∀ A h θ : ℝ, A = Real.log (1 / r₀) → θ = h / (A - h) → 0 < h → h < A / 2 →
              |3 * couplingOf y + ℓ - pressure3D y 0| ≤
                h + δ ^ θ * (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - θ)) ∧
            (δ = 0 → Set.EqOn F (fy y) (ball 0 1) ∧ 3 * couplingOf y + ℓ = pressure3D y 0)) ∧
    ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 32 → ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧
      ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ F : ℂ → ℂ, IsAdmissible F →
      ∀ v : ℂ → LayerX, (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4) →
      ∀ δ : ℝ,
        δ = sSup ((fun t : ℂ ↦ ‖F t - layerC (Real.sqrt y) t (v t)‖) '' closedBall 0 r₀) +
          2 * sSup ((fun t : ℂ ↦ ‖v t - layerR (Real.sqrt y) t (v t)‖) '' closedBall 0 r₀) →
        0 < δ → δ < δ₀ →
        ∀ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) →
          |3 * couplingOf y + ℓ - pressure3D y 0| ≤
            C * (Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) := by
  refine ⟨fun y hy0 hy1 ↦ ?_, fun r₀ hr₀ hr₀' ↦ ?_⟩
  · have hD := chLy_aux_boundaryData hy0 hy1
    obtain ⟨-, hrest⟩ := (boundary_stability.{0}).1 LayerX y hy0 hy1 _ _ hD
    refine ⟨hD, chLy_aux_admissible hy0 hy1, fun F hF ↦ ?_⟩
    obtain ⟨ℓ, hℓ, H⟩ := (hrest F hF.differentiableOn hF.map_zero).2 hF
    refine ⟨ℓ, hℓ, fun r₀ hr0 hr032 v hv ε η δ hε hη hδ ↦ ?_⟩
    obtain ⟨hb, h1, h2, h3⟩ := H r₀ hr0 hr032 v hv ε η δ hε hη hδ
    exact ⟨hb, h1, h2, fun hδ0 ↦ ⟨(h3 hδ0).1, (h3 hδ0).2.2⟩⟩
  · obtain ⟨C, δ₀, hC, hδ₀, H⟩ := (boundary_stability.{0}).2 r₀ hr₀ hr₀'
    exact ⟨C, δ₀, hC, hδ₀, fun y hy0 hy1 F hF v hv δ hδ h0 h1 ℓ hℓ ↦
      H LayerX y hy0 hy1 _ _ (chLy_aux_boundaryData hy0 hy1) F hF v hv δ hδ h0 h1 ℓ hℓ⟩

end IsingGalois
