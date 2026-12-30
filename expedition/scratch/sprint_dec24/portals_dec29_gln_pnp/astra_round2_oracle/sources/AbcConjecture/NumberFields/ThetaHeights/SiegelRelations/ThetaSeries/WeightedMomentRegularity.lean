module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ThetaSeries

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def quadraticForm (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma quadraticForm_apply (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    quadraticForm u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [quadraticForm]

private lemma pi_mul_dotProduct_mulVec (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = quadraticForm u τ := by
  rw [quadraticForm_apply]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma eval_quadraticWeight (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (quadraticWeight D) = quadraticForm u (Matrix.of.symm D) := by
  rw [quadraticForm_apply]
  simp only [quadraticWeight, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def characterPhase {M : ℕ} (c : Characteristic g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma thetaTerm_eq (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : Characteristic g M) (n : Fin g → ℤ) :
    weightedThetaTerm M P (Matrix.of τ) c n = eval (thetaShift c n) P *
      exp (quadraticForm (thetaShift c n) τ + characterPhase c (thetaShift c n)) := by
  rw [weightedThetaTerm, pi_mul_dotProduct_mulVec, characterPhase]

private lemma thetaTerm_mul (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) (n : Fin g → ℤ) :
    weightedThetaTerm M (P * Q) τ c n =
      eval (thetaShift c n) Q * weightedThetaTerm M P τ c n := by
  simp only [weightedThetaTerm, eval_mul]
  ring

private lemma hasFDerivAt_thetaTerm (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : Characteristic g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => weightedThetaTerm M P (Matrix.of τ) c n)
      (weightedThetaTerm M P (Matrix.of τ) c n • quadraticForm (thetaShift c n)) τ := by
  simp_rw [thetaTerm_eq]
  have := (((quadraticForm (thetaShift c n)).hasFDerivAt (x := τ)).add_const
    (characterPhase c (thetaShift c n))).cexp.const_mul (eval (thetaShift c n) P)
  convert this using 1
  rw [smul_smul]

private lemma norm_quadraticForm_le (u : Fin g → ℂ) :
    ‖quadraticForm u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [quadraticForm_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma norm_fderiv_thetaTerm_le (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) (n : Fin g → ℤ) :
    ‖weightedThetaTerm M P τ c n • quadraticForm (thetaShift c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖weightedThetaTerm M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_quadraticForm_le _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, thetaTerm_mul, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma hasFDerivAt_thetaMoment (hS : ThetaMomentSummable) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : Characteristic g M) (τ₀ : Fin g → Fin g → ℂ)
    (hτ₀ : Matrix.of τ₀ ∈ siegelDomain g) :
    Summable (fun n =>
      weightedThetaTerm M P (Matrix.of τ₀) c n • quadraticForm (thetaShift c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => weightedThetaSeries M P (Matrix.of τ) c)
      (∑' n, weightedThetaTerm M P (Matrix.of τ₀) c n • quadraticForm (thetaShift c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, hbU⟩ := hS g M P (Matrix.of τ₀) hτ₀
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) hτ₀
  have hof : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have hev : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (hof.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖weightedThetaTerm M P (Matrix.of τ) c n • quadraticForm (thetaShift c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (norm_fderiv_thetaTerm_le M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => hasFDerivAt_thetaTerm M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => hbU _ (hball τ₀ h₀).1 c n) h₀

public theorem thetaMomentRegularOf_holds : ThetaMomentRegularOf := by
  intro hS g M P c
  have hD : ∀ τ ∈ siegelDomain g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => weightedThetaSeries M P (τ + t • D) c)
        (weightedThetaSeries M (P * quadraticWeight D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ siegelDomain g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := hasFDerivAt_thetaMoment hS M P c _ hτ'
    have hline : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hline (by simp)
    have hval := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at hval
    rw [← hval] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold weightedThetaSeries
      refine tsum_congr fun n => ?_
      rw [thetaTerm_mul, eval_quadraticWeight, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ siegelDomain g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((hasFDerivAt_thetaMoment hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := siegelDomain g)
    simpa [Function.comp_def] using this
  · exact (hasFDerivAt_thetaMoment hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end AbcNumberFields.ThetaHeights
