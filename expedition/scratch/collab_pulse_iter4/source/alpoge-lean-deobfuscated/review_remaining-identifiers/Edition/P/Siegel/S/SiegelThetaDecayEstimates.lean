/- Reading edition
Proves symplectic group action lemmas on Siegel space and elementary real inequalities,
combining them to show theta-weighted modular expressions decay by half outside a compact
set in the domain.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.L.LieDomainTransportBySymplecticConjugation
import P.Siegel.U.UnipotentShiftsStayInSpecialDomain
import P.Siegel.S.SiegelTranslationsAndCompactReduction
import P.Siegel.F.FiniteTranslatesMeetingReducedSet
import P.Siegel.T.ThetaLevelGroupStructure
import P.Siegel.H.HalfPlaneBoundaryBound
import P.Siegel.T.ThetaNormInvarianceUnderModularMaps
import P.Siegel.S.SiegelHolomorphyClosure

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex
variable {g : ℕ}

private lemma intToRat_mul2 (a b : MatrixFamily g ℤ) : intToRat (a * b) = intToRat a * intToRat b := by
  simp only [intToRat]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma intToRat_one : intToRat (1 : MatrixFamily g ℤ) = 1 := by
  simp [intToRat]

private lemma arithmeticAction_mul5 (a b : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (a * b).1 τ = act2 a.1 (act2 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [h1, h1, h1, Submonoid.coe_mul, intToRat_mul2]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma arithmeticAction_mem_siegel3 (a : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 a.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma arithmeticAction_one3 {τ : CoordinateFamily g} : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := gram_bounds g
  rw [h1, OneMemClass.coe_one, intToRat_one]
  exact (h3 τ).1

private lemma arithmeticAction_inv_action (a : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 a⁻¹.1 (act2 a.1 τ) = τ := by
  rw [← arithmeticAction_mul5 _ _ hτ, inv_mul_cancel, arithmeticAction_one3]

private lemma arithmeticAction_action_inv (a : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 a.1 (act2 a⁻¹.1 τ) = τ := by
  rw [← arithmeticAction_mul5 _ _ hτ, mul_inv_cancel, arithmeticAction_one3]

private lemma continuousOn_arithmeticAction (a : SubFamily g) : ContinuousOn (act2 a.1) (siegelProof g) := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [show act2 a.1 = rationalSymplecticAction (intToRat a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma imaginaryTrace_add_line_add_int (σ : CoordinateFamily g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    imaginaryTrace (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = imaginaryTrace σ + z.im * S.trace := by
  simp [imaginaryTrace, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma pow_mul_exp_neg_le {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have hOneLeQ : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have hOneLeA : 1 ≤ a := one_le_pow₀ hOneLeQ
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have hScaledLogLe : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have hExpNegLeInvPow : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQPowLeAPow : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ hOneLeQ (by nlinarith)
  rw [hC₁, mul_pow]
  have hDeltaPowPos : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) hDeltaPowPos.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma pow_mul_sq_div_le {D X Y normU normN BoundedEquationFamily : ℝ} (m k : ℕ) (hD : 0 < D) (hUNonneg5 : 0 ≤ normU)
    (hN : normN ^ 2 = D * Y ^ 2) (hU : normU ≤ BoundedEquationFamily * normN ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * normU ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * BoundedEquationFamily ^ 2 * (Y ^ 2) ^ k := by
  have hSquareLeProduct : normU ^ 2 ≤ BoundedEquationFamily ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc normU ^ 2 ≤ (BoundedEquationFamily * normN ^ k) ^ 2 := pow_le_pow_left₀ hUNonneg5 hU 2
      _ = BoundedEquationFamily ^ 2 * (normN ^ 2) ^ k := by ring
      _ = BoundedEquationFamily ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * normU ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (BoundedEquationFamily ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left hSquareLeProduct (by positivity)
    _ = (X ^ 2) ^ (k + 1) * BoundedEquationFamily ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma sq_div_pow_le_of_le_mul_pow {D Y normF normN s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ normF)
    (hN : normN ^ 2 = D * Y ^ 2) (hFLe11 : normF ≤ s * normN ^ n) : normF ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc normF ^ 2 ≤ (s * normN ^ n) ^ 2 := pow_le_pow_left₀ hF hFLe11 2
    _ = s ^ 2 * (normN ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma le_half_mul_pow_of_sq_div_le {D Y normF normN s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : normN ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ normF) (hNNonneg7 : 0 ≤ normN)
    (h : normF ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : normF ≤ s / 2 * normN ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : normF ^ 2 ≤ (s / 2 * normN ^ n) ^ 2 := by
    calc normF ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (normN ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * normN ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem exists_radius_bound_ratIndicator {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : SubFamily g, ∀ τ ∈ siegelProof g,
      ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖thetaConstantAtLevel M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (LayeredIndex g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : SubFamily g) (σ : CoordinateFamily g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ imaginaryTrace σ →
      η * imaginaryTrace σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        IsReduced3 c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : CoordinateFamily g → ℂ) (s : ℝ), IsBoundedThetaForm M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖ratIndicator M T (act2 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (act2 γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖thetaConstantAtLevel M (act2 γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖ratIndicator M T (act2 γ.1 σ) ^ (k + 1) * u (act2 γ.1 σ)‖ ≤
        s / 2 * ‖thetaConstantAtLevel M (act2 γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, hDecay⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS hCover37 k u s hu hs hSize
  set C₁ := max C δ with hC₁
  have hCOnePos : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨hLogALe, hGammaSpec14, -, hL2Def⟩ := gram_bounds g
  have hact : ∀ τ ∈ siegelProof g, act2 γ.1 τ ∈ siegelProof g := by
    intro τ hτ; rw [hLogALe]; exact ((hL2Def _ (hGammaSpec14 γ).1).2 τ hτ).1
  obtain ⟨BoundedEquationFamily, hUniformBound⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with hLamBound
  have hShiftMem : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ siegelProof g := fun z hz => by
    obtain ⟨B, hBs, hzInB⟩ := hCover37 z hz
    exact (ThetaNormInvariance.add_symm_int_mem_siegel_iff _ hBs).1 hzInB.1
  have hDenDetNeZero : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((hGammaSpec14 γ).2 _ (hShiftMem z hz)).1
  obtain ⟨T', hT', hTransformRelation⟩ := ThetaNormInvariance.theta_norm_transforms_under_group hB hT γ
  have hShiftNormLeCOne : ∀ z : ℂ, -η ≤ z.im → ‖thetaConstantAtLevel M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, hzInB⟩ := hCover37 z hz
    obtain ⟨_, _, hn'⟩ := ThetaNormInvariance.norm_invariant_of_symm_translate siegel_translation_and_compactness hB h7 hBs hT'
    rw [(hn' _ (hShiftMem z hz)).2]
    exact (pi_norm_le_iff_of_nonneg hCOnePos.le).2 fun i => ((hDecay _ hzInB).2.1 i).trans (le_max_left _ _)
  have hTransformNormLe : ∀ z : ℂ, -η ≤ z.im → ‖ratIndicator M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (imaginaryTrace σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, hzInB⟩ := hCover37 z hz
    obtain ⟨T'', hT'', hn'⟩ := ThetaNormInvariance.norm_invariant_of_symm_translate siegel_translation_and_compactness hB h7 hBs hT'
    rw [(hn' _ (hShiftMem z hz)).1, ← imaginaryTrace_add_line_add_int σ S z B]
    exact ((hDecay _ hzInB).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have hNegEtaLeZeroIm : -η ≤ (0 : ℂ).im := by simp; linarith
  have hDeltaLeNorm : δ ≤ ‖thetaConstantAtLevel M σ‖ := by
    obtain ⟨B, hBs, hzInB⟩ := hCover37 0 hNegEtaLeZeroIm
    obtain ⟨_, _, hn'⟩ := ThetaNormInvariance.norm_invariant_of_symm_translate siegel_translation_and_compactness hB h7 hBs hT'
    rw [h0] at hzInB
    have hs0 := hShiftMem 0 hNegEtaLeZeroIm
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (hDecay _ hzInB).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : IsHolomorphicOnSiegel (fun τ => ratIndicator M T τ ^ (k + 1) * u τ) :=
    SiegelHolomorphy.holomorphic_mul2 (SiegelHolomorphy.holomorphic_pow3 (SiegelHolomorphy.base_property hB T) (k + 1))
      hu.holomorphic
  set Φ : ℂ → ℂ := fun z => (ratIndicator M T (act2 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (act2 γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have hEventuallyShiftMem : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ siegelProof g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => hShiftMem w (le_of_lt hw)
    have h1 := SiegelHolomorphy.differentiableAt_comp_action_line gram_bounds γ σ (S.map ofReal) hf hEventuallyShiftMem
    have h2 := SiegelHolomorphy.differentiableAt_den_det γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (hDenDetNeZero z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖ratIndicator M T (act2 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (act2 γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖ratIndicator M T (act2 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (act2 γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖ratIndicator M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max BoundedEquationFamily 0 ^ 2 *
        (‖thetaConstantAtLevel M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (hDenDetNeZero z hz)
    have hU : ‖u (act2 γ.1 (σ + z • S.map ofReal))‖ ≤
        max BoundedEquationFamily 0 * ‖thetaConstantAtLevel M (act2 γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (hUniformBound _ (hact _ (hShiftMem z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left BoundedEquationFamily 0) (pow_nonneg (norm_nonneg _) _))
    have := pow_mul_sq_div_le (X := ‖ratIndicator M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (hShiftMem z hz)) hU
    rw [← hTransformRelation _ (hShiftMem z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * imaginaryTrace σ)) * max BoundedEquationFamily 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (imaginaryTrace σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * imaginaryTrace σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [hLamBound]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖ratIndicator M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max BoundedEquationFamily 0 ^ 2 *
          (‖thetaConstantAtLevel M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (imaginaryTrace σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max BoundedEquationFamily 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖ratIndicator M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (imaginaryTrace σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hTransformNormLe z hz') 2) _
          have hY : (‖thetaConstantAtLevel M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hShiftNormLeCOne z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (imaginaryTrace σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max BoundedEquationFamily 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * imaginaryTrace σ)) * max BoundedEquationFamily 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have hPhiShiftNormLe : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (hDenDetNeZero z hz')
    have he := sq_div_pow_le_of_le_mul_pow n hD (norm_nonneg _) (h7 γ _ (hShiftMem z hz')) (hSize z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hShiftNormLeCOne z hz') 2) n) (sq_nonneg s)
  have hPL := HalfPlaneMaximumPrinciple.norm_at_zero_le_boundary_bound (F := Φ) (by positivity) hdiff hA hPhiShiftNormLe
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have hMaxDeltaBound := pow_mul_exp_neg_le (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := hDenDetNeZero 0 hNegEtaLeZeroIm; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := hShiftMem 0 hNegEtaLeZeroIm
  rw [h0] at hs0
  refine le_half_mul_pow_of_sq_div_le n hD0 (h7 γ σ hs0) hδ.le hDeltaLeNorm hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [hLamBound]; exact hMaxDeltaBound) (sq_nonneg s)

theorem derivation_descent_proof : hFamilyBound2 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, hLFirstBound, hLSecondBound, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := theta_level_group_properties g M 𝒯 hL
  set W := lieLocus 𝔩 τ₀ with hW
  have hWs : W ⊆ siegelProof g := fun τ hτ => hτ.1
  have hSupportFinite : (translatesMeeting W {τ | IsReduced3 c τ}).Finite := finite_translates_meeting_reduced_set2 g c 𝔩 τ₀ hc hN
  have hDataZ : ∀ Z ∈ translatesMeeting W {τ | IsReduced3 c τ}, ∃ (liePrime : Lie g) (τ' : CoordinateFamily g), TorsionMatrixCompatibility liePrime τ' ∧ Z = lieLocus liePrime τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨hLogALe, hGammaSpec14, -, -⟩ := gram_bounds g
    obtain ⟨hExistsConjugateLie, -, hLieTransfer⟩ := lie_domain_transport g (intToRat γ.1) (hGammaSpec14 γ).1
    obtain ⟨liePrime, hConjugateLie⟩ := hExistsConjugateLie 𝔩
    obtain ⟨hIdealProp, -, -, hCompat, -⟩ := (hLieTransfer 𝔩 liePrime hConjugateLie).2.2 τ₀ hN.1
    refine ⟨liePrime, _, hIdealProp hN, ?_⟩
    rw [show act2 γ.1 = rationalSymplecticAction (intToRat γ.1) from funext (hLogALe γ.1), hCompat]
  choose! auxSet2 auxIndex3 hZSpec21 hSetEq12 using hDataZ
  choose radius19 hCoverSpec9 using fun Z : Set (CoordinateFamily g) => hLSecondBound (project2 (auxSet2 Z)) (hcLe2 (auxIndex3 Z))
  obtain ⟨R₁, hR₁⟩ := (hSupportFinite.image radius19).bddAbove
  obtain ⟨R₀, hR₀⟩ := exists_radius_bound_ratIndicator hB h7 hη hT
  set R := max R₀ R₁
  set boundedTauSet := {τ : CoordinateFamily g | IsReduced3 c τ ∧ imaginaryTrace τ ≤ R}
  have hKc : IsCompact boundedTauSet := (siegel_translation_and_compactness g).2.2.1 c R hc
  have hCompact : ∀ Z ∈ translatesMeeting W {τ | IsReduced3 c τ}, IsCompact (Z ∩ boundedTauSet) := by
    intro Z hDataZ
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ boundedTauSet := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [hSetEq12 Z hDataZ] at hx' ⊢
    exact (locus_structure_properties g _ _ (hZSpec21 Z hDataZ)).2.2.1 x hxK.1.1 hx'
  have : Finite (SubFamily g ⧸ diagonal_equalizer_stable g M) := Subgroup.finite_quotient_of_finiteIndex
  have hExistsRep : ∀ (Z : Set (CoordinateFamily g)) (q : SubFamily g ⧸ diagonal_equalizer_stable g M), ∃ x : SubFamily g,
      (∃ y : SubFamily g, act2 y.1 '' W = Z ∧ (y : SubFamily g ⧸ diagonal_equalizer_stable g M) = q) →
        act2 x.1 '' W = Z ∧ (x : SubFamily g ⧸ diagonal_equalizer_stable g M) = q := by
    intro Z q
    by_cases h : ∃ y : SubFamily g, act2 y.1 '' W = Z ∧ (y : SubFamily g ⧸ diagonal_equalizer_stable g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick hExistsRep using hExistsRep
  set Q := fun Z : Set (CoordinateFamily g) => {q : SubFamily g ⧸ diagonal_equalizer_stable g M | ∃ y : SubFamily g, act2 y.1 '' W = Z ∧ (y : SubFamily g ⧸ diagonal_equalizer_stable g M) = q}
  refine ⟨⋃ Z ∈ translatesMeeting W {τ | IsReduced3 c τ}, ⋃ q ∈ Q Z, act2 (pick Z q)⁻¹.1 '' (Z ∩ boundedTauSet), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, hDataZ, q, hq, y, ⟨hYMem, -⟩, rfl⟩ := hx
    rw [← (hExistsRep Z q hq).1] at hYMem
    obtain ⟨w, hw, rfl⟩ := hYMem
    rw [arithmeticAction_inv_action _ (hWs hw)]
    exact hw
  · exact hSupportFinite.isCompact_biUnion fun Z hDataZ => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (hCompact Z hDataZ).image_of_continuousOn ((continuousOn_arithmeticAction _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := hLFirstBound τ hτ.1
  have hActionImageMem : act2 γ.1 '' W ∈ translatesMeeting W {τ | IsReduced3 c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ imaginaryTrace (act2 γ.1 τ)
  · right
    set Z := act2 γ.1 '' W
    have hActionMem : act2 γ.1 τ ∈ lieLocus (auxSet2 Z) (auxIndex3 Z) := hSetEq12 Z hActionImageMem ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, hSProp, hCover37⟩ := hCoverSpec9 Z (act2 γ.1 τ) hγ hActionMem.2
      ((hR₁ ⟨Z, hActionImageMem, rfl⟩).trans ((le_max_right _ _).trans hR))
    have hActionPointProp := (locus_structure_properties g _ _ (hZSpec21 Z hActionImageMem)).2.1 _ hActionMem
    have key := hR₀ γ⁻¹ (act2 γ.1 τ) S ((le_max_left _ _).trans hR) hSProp hCover37 k u s hu hs ?_
    · rwa [arithmeticAction_inv_action _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, hzInB⟩ := hCover37 z hz
    have hmem : act2 γ.1 τ + z • S.map ofReal ∈ siegelProof g :=
      (ThetaNormInvariance.add_symm_int_mem_siegel_iff _ hBs).mp hzInB.1
    have hws := complex_shift_mem_domain g _ _ S hActionPointProp.1 hSU z hmem
    rw [hActionPointProp.2.1, ← hSetEq12 Z hActionImageMem] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', arithmeticAction_inv_action _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨hXMem, hxq⟩ := hExistsRep (act2 γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (act2 γ.1 '' W) γ)⁻¹ * γ ∈ diagonal_equalizer_stable g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (act2 γ.1 '' W) γ, ?_, act2 (pick (act2 γ.1 '' W) γ)⁻¹.1 (act2 γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, hActionImageMem, γ, ⟨γ, rfl, rfl⟩, act2 γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [arithmeticAction_mul5 _ _ (arithmeticAction_mem_siegel3 _ (arithmeticAction_mem_siegel3 _ hτ.1)), arithmeticAction_action_inv _ (arithmeticAction_mem_siegel3 _ hτ.1),
        arithmeticAction_inv_action _ hτ.1]

end Siegel2
