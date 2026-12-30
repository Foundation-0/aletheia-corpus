module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Filter Topology

private def jacobianConePoint {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Characteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * thetaConstant M τ c) (fun f => s ^ frameDegree g * frameJacobian M τ f)

private lemma siegelDirection_entry {g : ℕ} (p : SiegelIndex g) (a b : Fin g) :
    siegelDirection p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [siegelDirection, Matrix.single_apply]

private lemma exists_sum_smul_siegelDirection {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : SiegelIndex g → ℂ, ∑ q, t q • siegelDirection q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, siegelDirection_entry]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : SiegelIndex g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : SiegelIndex g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma siegel_I_smul_one (g : ℕ) : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma siegel_convex_combination {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : Siegel A)
    (hB : Siegel B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Siegel (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma line_local {g M : ℕ} (hθ : ThetaConstantSmooth) (hW : FrameJacobianSmooth)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : Siegel (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, Siegel (τ₀ + z • D)) ∧
    (∀ c : Characteristic g M,
      DifferentiableAt ℂ (fun z => thetaConstant M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => frameJacobian M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := exists_sum_smul_siegelDirection hD
  set σ := τ₀ + z₀ • D with hσ
  have hline : ∀ z : ℂ, τ₀ + z • D = siegelChart σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • siegelDirection p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [siegelChart, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : SiegelIndex g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [hline]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => thetaConstant M (siegelChart σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => thetaConstant M (τ₀ + z • D) c) =
        (fun u => thetaConstant M (siegelChart σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, hline z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => frameJacobian M (siegelChart σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => frameJacobian M (τ₀ + z • D) f) =
        (fun u => frameJacobian M (siegelChart σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, hline z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma differentiableAt_aeval {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma aeval_eq_zero_of_mul {g M : ℕ} (hθ : ThetaConstantSmooth) (hW : FrameJacobianSmooth)
    {P Q : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ jacobianCone g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (hτ₀ : Siegel τ₀) (hτ₁ : Siegel τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (jacobianConePoint M s₀ τ₀) P ≠ 0) : aeval (jacobianConePoint M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with hDdef
  have hD : D.IsSymm := hτ₁.1.sub hτ₀.1
  set Ω : Set ℂ := {z | Siegel (τ₀ + z • D)} with hΩ
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (line_local (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show Siegel _
    rw [e]
    exact siegel_convex_combination hz hw ha hb hab
  have hfun : ∀ R : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (jacobianConePoint M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := line_local (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (differentiableAt_aeval (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set fP := fun z => aeval (jacobianConePoint M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set fQ := fun z => aeval (jacobianConePoint M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [hΩ] using hτ₀
  have h1 : (1 : ℂ) ∈ Ω := by simpa [hΩ, hDdef] using hτ₁
  have hprod : ∀ z ∈ Ω, fP z * fQ z = 0 := by
    intro z hz
    have := hPQ (jacobianConePoint M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [fP, fQ, jacobianConePoint] using this
  have hP0 : fP 0 ≠ 0 := by simpa [fP] using hP
  have hPnear : ∀ᶠ z in 𝓝 (0 : ℂ), fP z ≠ 0 :=
    ((hfun P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have hQnear : fQ =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hPnear, hopen.mem_nhds h0] with z hz hzΩ
    exact (mul_eq_zero.1 (hprod z hzΩ)).resolve_left hz
  have hzero := ((hfun Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 hQnear h1
  simpa [fQ, hDdef] using hzero

public theorem jacobianConeIdealPrimeOf_holds : JacobianConeIdealPrimeOf := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ) ∈ jacobianConeIdeal g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [jacobianConeIdeal, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, siegel_I_smul_one g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [jacobianConeIdeal, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, hτ₀, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact aeval_eq_zero_of_mul hθ hW hPQ hτ₀ hτ₁ s₁ hx₀

end AbcNumberFields.ThetaHeights
