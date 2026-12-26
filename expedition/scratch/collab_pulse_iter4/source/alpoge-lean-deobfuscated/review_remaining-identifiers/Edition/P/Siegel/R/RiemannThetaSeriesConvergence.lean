/- Reading edition
Defines the Riemann theta series with characteristics, bounds its terms by a summable
product majorant using positive definiteness of Im τ, proves holomorphy, nonvanishing and
quasi-periodicity, and packages it as a theta datum.
-/

import P.Siegel.T.ThetaDatumCharactersAndProducts
import P.Siegel.T.TorusAveragesOfPeriodicFunctions
import P.Siegel.S.SiegelDomainLieStructureInputs
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : CoordinateFamily g) (y : SymplecticIndex g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((matrixCentralizer n - y ∘ .inr) ⬝ᵥ τ *ᵥ (matrixCentralizer n - y ∘ .inr) / 2 + (matrixCentralizer n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def complexEquality (τ : CoordinateFamily g) (y : SymplecticIndex g → ℂ) : ℂ := ∑' n, term τ y n
def ratIndicator (m : SymplecticIndex g → ℤ) : ℂ := ex (matrixCentralizer (m ∘ .inl) ⬝ᵥ matrixCentralizer (m ∘ .inr) / 2)
def thetaTerm3 (τ : CoordinateFamily g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (matrixCentralizer n ⬝ᵥ τ *ᵥ matrixCentralizer n / 2 + matrixCentralizer n ⬝ᵥ z)
theorem epsilon_eq_first_offset_mul_ratio (τ : CoordinateFamily g) (y : SymplecticIndex g → ℚ) : exceptionRateNNReal τ y = complexEquality τ fun i => (y i : ℂ) := by
  unfold exceptionRateNNReal complexEquality term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, intVecToComplex_apply, sub_eq_add_neg, neg_div]
theorem pairing_J_eq (x y : SymplecticIndex g → ℂ) : logDeriv2 (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [logDeriv2, J, dotProduct, mulVec, intToComplex_apply, one_apply]
theorem standard_J_symplecticForm : CoordDual (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem realCast_J : realSquareMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, intToReal_apply, one_apply]
theorem intCast_dotProduct {κ : Type} [Fintype κ] (a b : κ → ℤ) : matrixCentralizer a ⬝ᵥ matrixCentralizer b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, intVecToComplex_apply]
theorem dotProduct_mulVec_symm2 {τ : CoordinateFamily g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem theta_add_lattice_shift2 (τ : CoordinateFamily g) (m : SymplecticIndex g → ℤ) (y : SymplecticIndex g → ℂ) :
    complexEquality τ (y + matrixCentralizer m) = ratIndicator m * ex (logDeriv2 (J (Fin g) ℤ) (matrixCentralizer m) y / 2) * complexEquality τ y := by
  rw [complexEquality, complexEquality, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + matrixCentralizer m) ∘ .inl = y ∘ .inl + matrixCentralizer (m ∘ .inl) := rfl
  have e2 : (y + matrixCentralizer m) ∘ .inr = y ∘ .inr + matrixCentralizer (m ∘ .inr) := rfl
  have hCompInl : (matrixCentralizer m) ∘ .inl = matrixCentralizer (m ∘ .inl) := rfl
  have hCompInr : (matrixCentralizer m) ∘ .inr = matrixCentralizer (m ∘ .inr) := rfl
  simp only [term, ratIndicator, ← ex_add, Equiv.coe_addRight, e1, e2, hCompInl, hCompInr, map_add, add_sub_add_right_eq_sub, pairing_J_eq]
  refine ex_add_int2 (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← intCast_dotProduct]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (matrixCentralizer (m ∘ .inl))]
  ring
theorem theta_fixedByStabilizer {τ : CoordinateFamily g} (h : τ.IsSymm) (w : Fin g → ℂ) : Invariant2 (J (Fin g) ℤ) (complexEquality τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [complexEquality, complexEquality, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← ex_add, e1, e2, pairing_J_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize matrixCentralizer n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    dotProduct_mulVec_symm2 h w u]
  ring
theorem theta_term_eq {τ : CoordinateFamily g} (h : τ.IsSymm) (y : SymplecticIndex g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * thetaTerm3 τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, thetaTerm3, ← ex_add]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_mulVec_symm2 h (y ∘ .inr) (matrixCentralizer n)]
  ring
theorem summable_prod_of_summable2 {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem posDef_quadratic_lower_bound {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def thetaTermMajorant (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem summable_majorant {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (thetaTermMajorant (g := g) c R) :=
  summable_prod_of_summable2 (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem norm_thetaTerm_le_majorant {τ : CoordinateFamily g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖thetaTerm3 τ z n‖ ≤ thetaTermMajorant c R n := by
  rw [thetaTerm3, norm_ex2, thetaTermMajorant, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (matrixCentralizer n ⬝ᵥ τ *ᵥ matrixCentralizer n / 2 + matrixCentralizer n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, intVecToComplex_apply]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem summable_norm_thetaTerm2 {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (z : Fin g → ℂ) : Summable fun n => ‖thetaTerm3 τ z n‖ := by
  obtain ⟨c, hc, H⟩ := posDef_quadratic_lower_bound h.2
  exact (summable_majorant hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_thetaTerm_le_majorant H le_rfl)
theorem summable_norm_term2 {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (y : SymplecticIndex g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [theta_term_eq h.1, norm_mul]; exact (summable_norm_thetaTerm2 h _).mul_left _
theorem lineHolomorphic_of_differentiable {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : IsSeparatelyHolomorphic f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem lineHolomorphic_thetaSeries {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : IsSeparatelyHolomorphic fun z => ∑' n, thetaTerm3 τ z n := by
  obtain ⟨c, hc, H⟩ := posDef_quadratic_lower_bound h.2
  have ht : ∀ n, IsSeparatelyHolomorphic fun z => thetaTerm3 τ z n := fun n => lineHolomorphic_of_differentiable (by unfold thetaTerm3 dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (summable_majorant hc _)
      fun n x hx => norm_thetaTerm_le_majorant H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (summable_majorant hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => norm_thetaTerm_le_majorant H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem lineHolomorphic_theta {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : IsSeparatelyHolomorphic (complexEquality τ) := by
  unfold complexEquality
  simp only [theta_term_eq h.1, tsum_mul_left]
  refine (lineHolomorphic_of_differentiable (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (lineHolomorphic_thetaSeries h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → SymplecticIndex g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem theta_ne_zero2 {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : complexEquality τ ≠ 0 := by
  intro h0
  have := fourier_coeff_hasSum_zero (summable_norm_thetaTerm2 h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (realPeriodCoords t) 0))
    simp [complexEquality, term, thetaTerm3, ex_add]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [thetaTerm3, ex_zero] at h2
theorem eigen_iff_exists_tau_vector (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (v : SymplecticIndex g → ℂ) :
    local_rules (hcLe2 τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, local_rules (hcLe2 τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun hWitness => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : local_rules (hcLe2 τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, hWitness, h1, smul_sub]
  have h3 : local_rules (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [hcLe2, mulVec, dotProduct, realToComplex_apply] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (local_rules (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem theta_datum (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : ActionCompatibilityData (J (Fin g) ℤ) ratIndicator (hcLe2 τ) (complexEquality τ) := by
  have hH : complexEquality τ ∈ polarizedHolomorphicSubmodule (J (Fin g) ℤ) (hcLe2 τ) := ⟨lineHolomorphic_theta h, fun v hWitness => by
    obtain ⟨w, rfl⟩ := (eigen_iff_exists_tau_vector l1 h v).1 hWitness; exact theta_fixedByStabilizer h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (matrixCentralizer m) (complexEquality τ) = ratIndicator m • complexEquality τ := fun m => translate_eq_smul_iff.2 (theta_add_lattice_shift2 τ m)
  have A : ∀ f ∈ polarizedHolomorphicSubmodule (J (Fin g) ℤ) (hcLe2 τ), (∀ m, L (J (Fin g) ℤ) (matrixCentralizer m) f = ratIndicator m • f) →
      IsSeparatelyHolomorphic (fun z => f (Sum.elim z 0)) ∧ IsLatticePeriodic2 (fun z => f (Sum.elim z 0)) ∧
        (torusAverage (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((eigen_iff_exists_tau_vector l1 h _).2 ⟨w, rfl⟩)
    have a1 : IsSeparatelyHolomorphic (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : IsLatticePeriodic2 (fun z => f (Sum.elim z 0)) := fun z m => by
      have := translate_eq_smul_iff.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : matrixCentralizer (Sum.elim m 0 : SymplecticIndex g → ℤ) = Sum.elim (matrixCentralizer m) 0 := by ext (i | i) <;> simp [intVecToComplex_apply]
      rw [e, pairing_J_eq] at this
      simpa [← Sum.elim_add_add, ratIndicator, ex_zero] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := eq_zero_of_average_zero a1 a2 (fun n => ⟨ex (matrixCentralizer n ⬝ᵥ τ *ᵥ matrixCentralizer n / 2), τ *ᵥ (-matrixCentralizer n), fun z => by
      have b1 := translate_eq_smul_iff.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : matrixCentralizer (Sum.elim 0 n : SymplecticIndex g → ℤ) = Sum.elim (0 : Fin g → ℂ) (matrixCentralizer n) := by ext (i | i) <;> simp [intVecToComplex_apply]
      have b2 := hx (-matrixCentralizer n) (Sum.elim z (matrixCentralizer n))
      rw [e, pairing_J_eq] at b1
      rw [pairing_J_eq] at b2
      simp only [← Sum.elim_add_add, ratIndicator, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, ex_zero, neg_zero, one_mul, add_neg_cancel] at b1 b2
      rw [add_comm, b2, b1, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ matrixCentralizer n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨standard_J_symplecticForm, ((l1 g).1 τ h).1, by rw [realCast_J]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, theta_ne_zero2 h,
    fun f hf hl => ?_⟩
  · rw [ratIndicator, ← ex_add, add_halves, intCast_dotProduct, ex_intCast]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨b1, b2, -⟩ := A f hf hl
    have h0 := fun h' => theta_ne_zero2 h (a3 h')
    set c := torusAverage (fun z => f (Sum.elim z 0)) 0 / torusAverage (fun z => complexEquality τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (integrable_hat b1.1 b2 0) ((integrable_hat a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change torusAverage _ 0 - c * torusAverage _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end Siegel2.GaloisActionOnDomainPoints
