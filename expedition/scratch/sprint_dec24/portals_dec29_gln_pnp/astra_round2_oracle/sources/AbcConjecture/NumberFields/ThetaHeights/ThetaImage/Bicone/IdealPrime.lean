module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def symCoord (Δ : Matrix (Fin g) (Fin g) ℂ) : SiegelIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then Δ p.1.1 p.1.1 / 2 else Δ p.1.1 p.1.2

private theorem siegelDirection_apply (p : SiegelIndex g) (i j : Fin g) :
    siegelDirection p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [siegelDirection, Matrix.single_apply]

private theorem sum_symCoord_smul {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, symCoord Δ p • siegelDirection p = Δ := by
  ext i j
  rw [Matrix.sum_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [symCoord, siegelDirection_apply, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      simp only [Matrix.smul_apply, siegelDirection_apply, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
      · rintro ⟨rfl, rfl⟩
        exact hne rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [symCoord, siegelDirection_apply]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      simp only [Matrix.smul_apply, siegelDirection_apply, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact hne rfl
      · rintro ⟨rfl, rfl⟩
        exact hne rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [symCoord, siegelDirection_apply, h.ne, h.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      simp only [Matrix.smul_apply, siegelDirection_apply, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact hne rfl
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
    · simp

private theorem eventually_siegel_differentiableAt (hs : ThetaFunctionSmooth) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (z₀ w : Fin g → ℂ) {μ₀ : ℂ}
    (h₀ : Siegel (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, Siegel (τ₀ + μ • Δ) ∧ ∀ c : Characteristic g M,
      DifferentiableAt ℂ (fun ν => thetaFunction M (τ₀ + ν • Δ) (z₀ + ν • w) c) μ := by
  obtain ⟨ε, hε0, hε, hθ⟩ := hs g M _ h₀
  let T : ℂ → (SiegelIndex g → ℂ) × (Fin g → ℂ) := fun ν => ((ν - μ₀) • symCoord Δ, z₀ + ν • w)
  have comp_eq_chart : ∀ ν, siegelChart (τ₀ + μ₀ • Δ) (T ν).1 = τ₀ + ν • Δ := by
    intro ν
    have e : ∑ p, ((ν - μ₀) • symCoord Δ) p • siegelDirection p = (ν - μ₀) • Δ := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, sum_symCoord_smul hΔ]
    change τ₀ + μ₀ • Δ + ∑ p, ((ν - μ₀) • symCoord Δ) p • siegelDirection p = _
    rw [e, sub_smul]
    abel
  have hT : Differentiable ℂ T := by
    intro ν
    exact (((differentiableAt_id).sub_const μ₀).smul_const _).prodMk
      ((differentiableAt_const _).add ((differentiableAt_id).smul_const _))
  have hO : IsOpen (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hT0 : T μ₀ ∈ Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    simp [T, hε0]
  filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hT0)] with ν hν
  refine ⟨?_, fun c => ?_⟩
  · rw [← comp_eq_chart]
    exact hε _ (by simpa using (Set.mem_prod.1 hν).1)
  · have hd := ((hθ c).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hν)
    refine (hd.comp ν (hT ν)).congr_of_eventuallyEq (Eventually.of_forall fun ν' => ?_)
    change _ = thetaFunction M (siegelChart (τ₀ + μ₀ • Δ) (T ν').1) (T ν').2 c
    rw [comp_eq_chart]

private theorem differentiableAt_aeval {σ : Type} {x : ℂ → σ → ℂ} {μ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun ν => x ν i) μ) (P : MvPolynomial σ ℂ) :
    DifferentiableAt ℂ (fun ν => aeval (x ν) P) μ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx i)

private def biconePoint (M : ℕ) (s r : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (s • thetaVector M τ) (r • fun c => thetaFunction M τ z c)

private theorem eventually_line (hs : ThetaFunctionSmooth) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (s₀ s₁ r₀ r₁ : ℂ) (z₀ w : Fin g → ℂ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) {μ₀ : ℂ}
    (h₀ : Siegel (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, Siegel (τ₀ + μ • Δ) ∧ DifferentiableAt ℂ (fun ν => aeval
      (biconePoint M (s₀ + ν * s₁) (r₀ + ν * r₁) (τ₀ + ν • Δ) (z₀ + ν • w)) P) μ := by
  filter_upwards [eventually_siegel_differentiableAt hs M hΔ z₀ w h₀,
    eventually_siegel_differentiableAt hs M hΔ 0 0 h₀] with μ hμ hμ'
  refine ⟨hμ.1, differentiableAt_aeval (fun i => ?_) P⟩
  rcases i with c | c
  · have := ((differentiableAt_const s₀).add ((differentiableAt_id).mul_const s₁)).mul (hμ'.2 c)
    simp only [smul_zero, add_zero] at this
    exact this
  · have := ((differentiableAt_const r₀).add ((differentiableAt_id).mul_const r₁)).mul (hμ.2 c)
    exact this

private theorem convex_siegel_line {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : τ₀.IsSymm)
    (hΔ : Δ.IsSymm) : Convex ℝ {μ : ℂ | Siegel (τ₀ + μ • Δ)} := by
  intro a ha b hb u v hu hv huv
  refine ⟨hτ₀.add (hΔ.smul _), ?_⟩
  have e : (τ₀ + (u • a + v • b) • Δ).map Complex.im =
      u • (τ₀ + a • Δ).map Complex.im + v • (τ₀ + b • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re]
    linear_combination (-(τ₀ i j).im) * huv
  rw [e]
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv
    subst huv
    simpa using hb.2
  · exact (ha.2.smul hu').add_posSemidef (hb.2.posSemidef.smul hv)

private theorem siegel_I_smul_one : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem thetaBiconeIdealPrimeOf_holds : ThetaBiconeIdealPrimeOf := by
  intro hs g M
  have hmem : ∀ {s r : ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}, Siegel τ →
      biconePoint M s r τ z ∈ thetaBicone g M := fun {s r τ z} hτ => ⟨τ, hτ, z, s, r, rfl⟩
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) ∈
        thetaBiconeIdeal g M := htop ▸ Submodule.mem_top
    simp only [thetaBiconeIdeal, mem_vanishingIdeal_iff] at h1
    simpa using h1 _ (hmem (s := 0) (r := 0) (z := 0) siegel_I_smul_one)
  · rw [or_iff_not_imp_left]
    intro hP
    simp only [thetaBiconeIdeal, mem_vanishingIdeal_iff, not_forall] at hP hPQ ⊢
    obtain ⟨x₁, ⟨τ₁, hτ₁, z₁, s₁, r₁, rfl⟩, hx₁⟩ := hP
    rintro x ⟨τ, hτ, z, s, r, rfl⟩
    have hΔ : (τ - τ₁).IsSymm := hτ.1.sub hτ₁.1
    let L : ℂ → Characteristic g M ⊕ Characteristic g M → ℂ := fun ν =>
      biconePoint M (s₁ + ν * (s - s₁)) (r₁ + ν * (r - r₁)) (τ₁ + ν • (τ - τ₁))
        (z₁ + ν • (z - z₁))
    let D : Set ℂ := {μ | Siegel (τ₁ + μ • (τ - τ₁))}
    have hL : ∀ (R : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) μ, μ ∈ D →
        ∀ᶠ ν in 𝓝 μ, ν ∈ D ∧ DifferentiableAt ℂ (fun ν => aeval (L ν) R) ν :=
      fun R μ h => eventually_line hs M hΔ s₁ (s - s₁) r₁ (r - r₁) z₁ (z - z₁) R h
    have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun μ h => (hL Q μ h).mono fun _ h => h.1
    have hDQ : DifferentiableOn ℂ (fun ν => aeval (L ν) Q) D :=
      fun μ h => (hL Q μ h).self_of_nhds.2.differentiableWithinAt
    have h0 : (0 : ℂ) ∈ D := by simpa [D] using hτ₁
    have h1 : (1 : ℂ) ∈ D := by simpa [D] using hτ
    have hev : (fun ν => aeval (L ν) Q) =ᶠ[𝓝 0] 0 := by
      have hne : ∀ᶠ ν in 𝓝 (0 : ℂ), aeval (L ν) P ≠ 0 :=
        (hL P 0 h0).self_of_nhds.2.continuousAt.eventually_ne (by simpa [L, biconePoint] using hx₁)
      filter_upwards [hne, hD.mem_nhds h0] with ν hν hνD
      have h := hPQ (L ν) (hmem hνD)
      rw [map_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hν
    have h := (hDQ.analyticOnNhd hD).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_siegel_line hτ₁.1 hΔ).isPreconnected h0 hev h1
    simpa [L, biconePoint] using h

end AbcNumberFields.ThetaHeights
