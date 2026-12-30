import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.RationalTransport
import ZilberPink.Siegel.WeaklySpecial.NilpotentShift
import ZilberPink.Siegel.WeaklySpecial.TranslationsAndCompacts
import ZilberPink.Siegel.WeaklySpecial.SiegelSetFiniteness
import ZilberPink.Siegel.WeaklySpecial.ThetaTransformation
import ZilberPink.Siegel.WeaklySpecial.CuspDecay.PhragmenLindelofHalfPlane
import ZilberPink.Siegel.WeaklySpecial.CuspDecay.ThetaCuspTransport
import ZilberPink.Siegel.WeaklySpecial.CuspDecay.HolomorphyOnLines

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex
variable {g : ℕ}

private lemma toQ_mul (a b : Mat g ℤ) : toQ (a * b) = toQ a * toQ b := by
  simp only [toQ]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma toQ_one : toQ (1 : Mat g ℤ) = 1 := by
  simp [toQ]

private lemma act_mul (a b : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (a * b).1 τ = act a.1 (act b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  rw [h1, h1, h1, Submonoid.coe_mul, toQ_mul]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma act_mem (a : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act a.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma act_one {τ : Pt g} : act (1 : Sp g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := L2_holds g
  rw [h1, OneMemClass.coe_one, toQ_one]
  exact (h3 τ).1

private lemma act_inv_act (a : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act a⁻¹.1 (act a.1 τ) = τ := by
  rw [← act_mul _ _ hτ, inv_mul_cancel, act_one]

private lemma act_act_inv (a : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act a.1 (act a⁻¹.1 τ) = τ := by
  rw [← act_mul _ _ hτ, mul_inv_cancel, act_one]

private lemma continuousOn_act (a : Sp g) : ContinuousOn (act a.1) (siegel g) := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  rw [show act a.1 = rationalSiegelAction (toQ a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma trIm_ray (σ : Pt g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    trIm (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = trIm σ + z.im * S.trace := by
  simp [trIm, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma cusp_gain {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have ha1 : 1 ≤ a := one_le_pow₀ hq1
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have hlog : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have hexp : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hpow : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by nlinarith)
  rw [hC₁, mul_pow]
  have hδn : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) hδn.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma half_plane_bound {D X Y Uv Nv Cu : ℝ} (m k : ℕ) (hD : 0 < D) (hUv : 0 ≤ Uv)
    (hN : Nv ^ 2 = D * Y ^ 2) (hU : Uv ≤ Cu * Nv ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * Uv ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * Cu ^ 2 * (Y ^ 2) ^ k := by
  have hU2 : Uv ^ 2 ≤ Cu ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc Uv ^ 2 ≤ (Cu * Nv ^ k) ^ 2 := pow_le_pow_left₀ hUv hU 2
      _ = Cu ^ 2 * (Nv ^ 2) ^ k := by ring
      _ = Cu ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * Uv ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (Cu ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left hU2 (by positivity)
    _ = (X ^ 2) ^ (k + 1) * Cu ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma edge_bound {D Y Fv Nv s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ Fv)
    (hN : Nv ^ 2 = D * Y ^ 2) (hFb : Fv ≤ s * Nv ^ n) : Fv ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc Fv ^ 2 ≤ (s * Nv ^ n) ^ 2 := pow_le_pow_left₀ hF hFb 2
    _ = s ^ 2 * (Nv ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma final_step {D Y Fv Nv s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : Nv ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ Fv) (hNv : 0 ≤ Nv)
    (h : Fv ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : Fv ≤ s / 2 * Nv ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : Fv ^ 2 ≤ (s / 2 * Nv ^ n) ^ 2 := by
    calc Fv ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (Nv ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * Nv ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem ray_estimate {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : Sp g, ∀ τ ∈ siegel g,
      ‖thetaNull₂ M (act γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖thetaNull₂ M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (LevelCharacteristic g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : Sp g) (σ : Pt g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ trIm σ →
      η * trIm σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        Reduced c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : Pt g → ℂ) (s : ℝ), IsThetaLikeForm M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖chi M T (act γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (act γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖thetaNull₂ M (act γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖chi M T (act γ.1 σ) ^ (k + 1) * u (act γ.1 σ)‖ ≤
        s / 2 * ‖thetaNull₂ M (act γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, hdec⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS hray k u s hu hs hbd
  set C₁ := max C δ with hC₁
  have hC₁0 : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨hL2a, hL2b, -, hL2d⟩ := L2_holds g
  have hact : ∀ τ ∈ siegel g, act γ.1 τ ∈ siegel g := by
    intro τ hτ; rw [hL2a]; exact ((hL2d _ (hL2b γ).1).2 τ hτ).1
  obtain ⟨Cu, hCu⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with hlam
  have hsieg : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ siegel g := fun z hz => by
    obtain ⟨B, hBs, hBr⟩ := hray z hz
    exact (ThetaCuspTransport.add_mem_siegel_iff _ hBs).1 hBr.1
  have hd0 : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((hL2b γ).2 _ (hsieg z hz)).1
  obtain ⟨T', hT', hchi⟩ := ThetaCuspTransport.exists_norm_chi_act hB hT γ
  have hnul : ∀ z : ℂ, -η ≤ z.im → ‖thetaNull₂ M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, hBr⟩ := hray z hz
    obtain ⟨_, _, hn'⟩ := ThetaCuspTransport.translate siegel_translations_and_compact_sets hB h7 hBs hT'
    rw [(hn' _ (hsieg z hz)).2]
    exact (pi_norm_le_iff_of_nonneg hC₁0.le).2 fun i => ((hdec _ hBr).2.1 i).trans (le_max_left _ _)
  have hchiz : ∀ z : ℂ, -η ≤ z.im → ‖chi M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (trIm σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, hBr⟩ := hray z hz
    obtain ⟨T'', hT'', hn'⟩ := ThetaCuspTransport.translate siegel_translations_and_compact_sets hB h7 hBs hT'
    rw [(hn' _ (hsieg z hz)).1, ← trIm_ray σ S z B]
    exact ((hdec _ hBr).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have hη0 : -η ≤ (0 : ℂ).im := by simp; linarith
  have hlow : δ ≤ ‖thetaNull₂ M σ‖ := by
    obtain ⟨B, hBs, hBr⟩ := hray 0 hη0
    obtain ⟨_, _, hn'⟩ := ThetaCuspTransport.translate siegel_translations_and_compact_sets hB h7 hBs hT'
    rw [h0] at hBr
    have hs0 := hsieg 0 hη0
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (hdec _ hBr).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : HolomorphicOnSiegel (fun τ => chi M T τ ^ (k + 1) * u τ) :=
    HolomorphyOnLines.holomorphicOnSiegel_mul (HolomorphyOnLines.holomorphicOnSiegel_pow (HolomorphyOnLines.holomorphicOnSiegel_thetaProduct hB T) (k + 1))
      hu.hol
  set Φ : ℂ → ℂ := fun z => (chi M T (act γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (act γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have hev : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ siegel g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => hsieg w (le_of_lt hw)
    have h1 := HolomorphyOnLines.differentiableAt_comp_act L2_holds γ σ (S.map ofReal) hf hev
    have h2 := HolomorphyOnLines.differentiableAt_det_den γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (hd0 z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖chi M T (act γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (act γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖chi M T (act γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (act γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖chi M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max Cu 0 ^ 2 *
        (‖thetaNull₂ M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (hd0 z hz)
    have hU : ‖u (act γ.1 (σ + z • S.map ofReal))‖ ≤
        max Cu 0 * ‖thetaNull₂ M (act γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (hCu _ (hact _ (hsieg z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (pow_nonneg (norm_nonneg _) _))
    have := half_plane_bound (X := ‖chi M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (hsieg z hz)) hU
    rw [← hchi _ (hsieg z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * trIm σ)) * max Cu 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (trIm σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * trIm σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [hlam]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖chi M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max Cu 0 ^ 2 *
          (‖thetaNull₂ M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (trIm σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max Cu 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖chi M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (trIm σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hchiz z hz') 2) _
          have hY : (‖thetaNull₂ M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hnul z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (trIm σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max Cu 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * trIm σ)) * max Cu 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have hedge : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (hd0 z hz')
    have he := edge_bound n hD (norm_nonneg _) (h7 γ _ (hsieg z hz')) (hbd z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hnul z hz') 2) n) (sq_nonneg s)
  have hPL := PhragmenLindelofHalfPlane.norm_le_at_zero (F := Φ) (by positivity) hdiff hA hedge
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have hgain := cusp_gain (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := hd0 0 hη0; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := hsieg 0 hη0
  rw [h0] at hs0
  refine final_step n hD0 (h7 γ σ hs0) hδ.le hlow hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [hlam]; exact hgain) (sq_nonneg s)

theorem form_decay_in_cusp_weaklySpecial : A5 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, hred, hRay, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := A2_holds g M 𝒯 hL
  set W := ws 𝔩 τ₀ with hW
  have hWs : W ⊆ siegel g := fun τ hτ => hτ.1
  have hfinZ : (meets W {τ | Reduced c τ}).Finite := finiteTranslatesMeetSiegelSet_holds g c 𝔩 τ₀ hc hN
  have hZ : ∀ Z ∈ meets W {τ | Reduced c τ}, ∃ (𝔩' : Lie g) (τ' : Pt g), Nor 𝔩' τ' ∧ Z = ws 𝔩' τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨hL2a, hL2b, -, -⟩ := L2_holds g
    obtain ⟨h12a, -, h12c⟩ := lieTransportOfStructure_holds g (toQ γ.1) (hL2b γ).1
    obtain ⟨𝔩', h𝔩'⟩ := h12a 𝔩
    obtain ⟨hnor, -, -, himg, -⟩ := (h12c 𝔩 𝔩' h𝔩').2.2 τ₀ hN.1
    refine ⟨𝔩', _, hnor hN, ?_⟩
    rw [show act γ.1 = rationalSiegelAction (toQ γ.1) from funext (hL2a γ.1), himg]
  choose! 𝔩Z τZ hNZ hZeq using hZ
  choose Rf hRf using fun Z : Set (Pt g) => hRay (rs (𝔩Z Z)) (cx (τZ Z))
  obtain ⟨R₁, hR₁⟩ := (hfinZ.image Rf).bddAbove
  obtain ⟨R₀, hR₀⟩ := ray_estimate hB h7 hη hT
  set R := max R₀ R₁
  set Kc := {τ : Pt g | Reduced c τ ∧ trIm τ ≤ R}
  have hKc : IsCompact Kc := (siegel_translations_and_compact_sets g).2.2.1 c R hc
  have hZK : ∀ Z ∈ meets W {τ | Reduced c τ}, IsCompact (Z ∩ Kc) := by
    intro Z hZ
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ Kc := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [hZeq Z hZ] at hx' ⊢
    exact (L9_holds g _ _ (hNZ Z hZ)).2.2.1 x hxK.1.1 hx'
  have : Finite (Sp g ⧸ stab g M) := Subgroup.finite_quotient_of_finiteIndex
  have hpick : ∀ (Z : Set (Pt g)) (q : Sp g ⧸ stab g M), ∃ x : Sp g,
      (∃ y : Sp g, act y.1 '' W = Z ∧ (y : Sp g ⧸ stab g M) = q) →
        act x.1 '' W = Z ∧ (x : Sp g ⧸ stab g M) = q := by
    intro Z q
    by_cases h : ∃ y : Sp g, act y.1 '' W = Z ∧ (y : Sp g ⧸ stab g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick hpick using hpick
  set Q := fun Z : Set (Pt g) => {q : Sp g ⧸ stab g M | ∃ y : Sp g, act y.1 '' W = Z ∧ (y : Sp g ⧸ stab g M) = q}
  refine ⟨⋃ Z ∈ meets W {τ | Reduced c τ}, ⋃ q ∈ Q Z, act (pick Z q)⁻¹.1 '' (Z ∩ Kc), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, hZ, q, hq, y, ⟨hyZ, -⟩, rfl⟩ := hx
    rw [← (hpick Z q hq).1] at hyZ
    obtain ⟨w, hw, rfl⟩ := hyZ
    rw [act_inv_act _ (hWs hw)]
    exact hw
  · exact hfinZ.isCompact_biUnion fun Z hZ => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (hZK Z hZ).image_of_continuousOn ((continuousOn_act _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := hred τ hτ.1
  have hZmem : act γ.1 '' W ∈ meets W {τ | Reduced c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ trIm (act γ.1 τ)
  · right
    set Z := act γ.1 '' W
    have hτ'Z : act γ.1 τ ∈ ws (𝔩Z Z) (τZ Z) := hZeq Z hZmem ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, hStr, hray⟩ := hRf Z (act γ.1 τ) hγ hτ'Z.2
      ((hR₁ ⟨Z, hZmem, rfl⟩).trans ((le_max_right _ _).trans hR))
    have hL9 := (L9_holds g _ _ (hNZ Z hZmem)).2.1 _ hτ'Z
    have key := hR₀ γ⁻¹ (act γ.1 τ) S ((le_max_left _ _).trans hR) hStr hray k u s hu hs ?_
    · rwa [act_inv_act _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, hBr⟩ := hray z hz
    have hmem : act γ.1 τ + z • S.map ofReal ∈ siegel g :=
      (ThetaCuspTransport.add_mem_siegel_iff _ hBs).mp hBr.1
    have hws := nilpotentTranslationStable_holds g _ _ S hL9.1 hSU z hmem
    rw [hL9.2.1, ← hZeq Z hZmem] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', act_inv_act _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨hxZ, hxq⟩ := hpick (act γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (act γ.1 '' W) γ)⁻¹ * γ ∈ stab g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (act γ.1 '' W) γ, ?_, act (pick (act γ.1 '' W) γ)⁻¹.1 (act γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, hZmem, γ, ⟨γ, rfl, rfl⟩, act γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [act_mul _ _ (act_mem _ (act_mem _ hτ.1)), act_act_inv _ (act_mem _ hτ.1),
        act_inv_act _ hτ.1]

end SiegelZilberPink
