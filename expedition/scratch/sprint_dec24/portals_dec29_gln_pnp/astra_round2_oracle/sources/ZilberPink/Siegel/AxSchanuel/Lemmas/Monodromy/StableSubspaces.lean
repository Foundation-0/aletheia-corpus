import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private lemma adjugate_conj_sub {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have hXa : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have hYa : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [hXa, hYa, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma smul_conj {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma linear_form_eq_sum {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma spR_mul_inv {g : ℕ} (γ : Sp g) : spR ℂ γ * spR ℂ γ⁻¹ = 1 := by
  have h1 : (γ : Mat g ℤ) * ((γ⁻¹ : Sp g) : Mat g ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  simp only [spR]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem T1_of_holds : T1_of := by
  unfold T1_of T1 Mov
  intro hU1 thirdComplexityCondition g m d _ _ U v1 C h S Γ 𝔥 s gm w0 hcov hpre hΓ hΩ hs hgm h0 hev γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : Mat g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (AdR ℂ γ b - b) = 0
  let Ex : Tot g d (NN g × NN g) → Mat g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let Mx : Tot g d (NN g × NN g) → Mat g ℂ := fun p =>
    Ex p * (C.Gt p.2.1).adjugate * b * C.Gt p.2.1 * (Ex p).adjugate -
      ((Ex p).det * (C.Gt p.2.1).det) • b
  let F : Tot g d (NN g × NN g) → ℂ := fun p => ℓ (Mx p)
  have hFan : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, hdet⟩ := hU1 ℂ (Tot g d (NN g × NN g)) {p}
    have hE : MatrixAnalyticOnNhd ℂ Ex {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : NN g × NN g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : MatrixAnalyticOnNhd ℂ (fun q : Tot g d (NN g × NN g) => C.Gt q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : Tot g d (NN g × NN g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (SymmetricCoordinateSpace g) (NN g × NN g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (Fib g (NN g × NN g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : Tot g d (NN g × NN g) => r.2.1)
        (C.anG i j q.2.1 (hΩ q hp)) hpr
    have hbc : MatrixAnalyticOnNhd ℂ (fun _ : Tot g d (NN g × NN g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨hdetE, hadjE, -⟩ := hdet _ Ex hE
    obtain ⟨hdetG, hadjG, -⟩ := hdet _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE hadjG).1 hbc).1
      hG).1 hadjE).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => Mx q i j) p := fun i j => by
      simp only [Mx, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((hdetE p rfl).mul (hdetG p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, Mx q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => linear_form_eq_sum ℓ (Mx q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → Fib g (NN g × NN g) := fun w => (s w, fun e => gm w e.1 e.2)
  have hσ : ContinuousAt σ w0 :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 w0 rfl).continuousAt)
  have hEσ : ∀ w, Ex (w, σ w) = gm w := fun w => by ext i j; rfl
  have hsec : ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [hev] with w ⟨hwS, hwW, hc⟩
    refine ⟨hwS, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) hwW
    have hcdet := hc.1
    have hX : (gm w).det ≠ 0 := by
      rw [Matrix.det_mul] at hcdet
      exact left_ne_zero_of_mul hcdet
    have hYu : IsUnit (C.Gt (s w)).det := isUnit_iff_ne_zero.mpr hY
    have hXu : IsUnit (gm w).det := isUnit_iff_ne_zero.mpr hX
    have hGinv : (C.G (s w))⁻¹ = C.μ (s w) • (C.Gt (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [Conn.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ hYu])
    have hconj : gm w * (C.G (s w))⁻¹ * b * (gm w * (C.G (s w))⁻¹)⁻¹ =
        gm w * (C.Gt (s w))⁻¹ * b * (C.Gt (s w) * (gm w)⁻¹) := by
      rw [hGinv, Matrix.mul_smul]
      refine smul_conj _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hYu, Matrix.mul_nonsing_inv _ hXu]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, Mx, hEσ]
    rw [adjugate_conj_sub _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have hzero := thirdComplexityCondition g d (NN g × NN g) h S Γ hcov hpre F hFan ⟨w0, σ, hσ, hsec⟩
  obtain ⟨hp0, hW0, hc0⟩ := hev.self_of_nhds
  have hγi : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.stable γ⁻¹ hγi (w0, σ w0) hp0
  have hFq := hzero _ hq
  obtain ⟨κ, hκ, hGt⟩ := C.equi γ⁻¹ (hΓ hγi) (s w0) (hΩ _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s w0) hW0
  set A := C.Gt (s w0) with hAdef
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : spR ℂ γ⁻¹ * spR ℂ γ = 1 := by
    simpa using spR_mul_inv γ⁻¹
  have hX : (gm w0).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have hPidet : (spR ℂ γ⁻¹).det ≠ 0 := by
    intro h0'
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, h0', zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (spR ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero hPidet hA)
  have hXe : gm w0 = (C.μ (s w0))⁻¹ • A := h0
  have hXinv : (gm w0)⁻¹ = C.μ (s w0) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ hAu])
  have hUInvertiblePart : (κ • (spR ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * spR ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hAu, hPi])
  have hXY : gm w0 * (κ • (spR ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s w0))⁻¹ * κ⁻¹) • spR ℂ γ := by
    rw [hUInvertiblePart, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ hAu]
  have hYX : κ • (spR ℂ γ⁻¹ * A) * (gm w0)⁻¹ = (κ * C.μ (s w0)) • spR ℂ γ⁻¹ := by
    rw [hXinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hAu]
  simp only [F, Mx, actF] at hFq
  rw [show Ex (w0, actV γ⁻¹ (σ w0).1, (σ w0).2) = gm w0 from by ext i j; rfl,
    show (σ w0).1 = s w0 from rfl, hGt, adjugate_conj_sub _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at hFq
  have hconj : ((C.μ (s w0))⁻¹ * κ⁻¹) • spR ℂ γ * b * ((κ * C.μ (s w0)) • spR ℂ γ⁻¹) =
      AdR ℂ γ b := by
    simp only [AdR, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s w0) * ((C.μ (s w0))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at hFq
  exact (mul_eq_zero.mp hFq).resolve_left (mul_ne_zero hX hY)

end SiegelZilberPink.AxSchanuelOnArc
