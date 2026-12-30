module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Filter Topology

private theorem mem_nullIdeal_iff {g M : ℕ} (P : MvPolynomial (Characteristic g M) ℂ) :
    P ∈ nullIdeal g M ↔
      ∀ (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → eval (s • thetaConstant M τ) P = 0 := by
  have key : ∀ σ : ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ},
      nullEval g M P σ = eval (σ.1 • thetaConstant M σ.2.1) P := by
    intro σ
    induction P using MvPolynomial.induction_on with
    | C a => simp [nullEval]
    | add p q hp hq => simp [hp, hq]
    | mul_X p c hp =>
      rw [map_mul, Pi.mul_apply, hp]
      simp [nullEval]
  rw [nullIdeal, RingHom.mem_ker]
  constructor
  · intro h s τ hτ
    rw [← key ⟨s, ⟨τ, hτ⟩⟩]
    exact congrFun h ⟨s, ⟨τ, hτ⟩⟩
  · intro h
    funext σ
    rw [key]
    exact h σ.1 σ.2.1 σ.2.2

private theorem siegel_I_smul_one (g : ℕ) :
    Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij]
  rw [h]
  exact PosDef.one

private def lineForm {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (x : Fin g → ℝ) : ℝ :=
  x ⬝ᵥ (τ.map Complex.im *ᵥ x) + t.re * (x ⬝ᵥ (Δ.map Complex.im *ᵥ x)) +
    t.im * (x ⬝ᵥ (Δ.map Complex.re *ᵥ x))

private def lineRegion {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {t | ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < lineForm τ Δ t x}

variable {g : ℕ}

private theorem map_im_add_smul (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (τ + t • Δ).map Complex.im =
      τ.map Complex.im + t.re • Δ.map Complex.im + t.im • Δ.map Complex.re := by
  ext i j
  simp [Complex.mul_im]
  ring

private theorem dotProduct_map_im_mulVec (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (x : Fin g → ℝ) :
    x ⬝ᵥ ((τ + t • Δ).map Complex.im *ᵥ x) = lineForm τ Δ t x := by
  rw [map_im_add_smul]
  simp [lineForm, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem lineForm_smul (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (c : ℝ)
    (x : Fin g → ℝ) : lineForm τ Δ t (c • x) = c ^ 2 * lineForm τ Δ t x := by
  simp only [lineForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem mem_lineRegion_of_siegel {τ Δ : Matrix (Fin g) (Fin g) ℂ} {t : ℂ}
    (h : Siegel (τ + t • Δ)) : t ∈ lineRegion τ Δ := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [← dotProduct_map_im_mulVec]
  simpa using h.2.dotProduct_mulVec_pos hx0

private theorem siegel_of_mem_lineRegion {τ Δ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hΔ : Δ.IsSymm) {t : ℂ} (ht : t ∈ lineRegion τ Δ) : Siegel (τ + t • Δ) := by
  have hs : (τ + t • Δ).IsSymm := hτ.add (hΔ.smul t)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · change ((τ + t • Δ).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs.eq]
  · rw [star_trivial, dotProduct_map_im_mulVec]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn]
    have hpos := ht _ hy
    have e : lineForm τ Δ t x = ‖x‖ ^ 2 * lineForm τ Δ t (‖x‖⁻¹ • x) := by
      rw [lineForm_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
    rw [e]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hx) 2) hpos

private theorem isOpen_lineRegion (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    IsOpen (lineRegion τ Δ) := by
  have hq : ∀ A : Matrix (Fin g) (Fin g) ℝ,
      Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A *ᵥ p.2) := fun A =>
    continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hc : Continuous fun p : ℂ × (Fin g → ℝ) => lineForm τ Δ p.1 p.2 :=
    ((hq _).add ((Complex.continuous_re.comp continuous_fst).mul (hq _))).add
      ((Complex.continuous_im.comp continuous_fst).mul (hq _))
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun s x => 0 < lineForm τ Δ s x) fun x hx =>
      (isOpen_lt continuous_const hc).mem_nhds (ht x hx)

private theorem convex_lineRegion (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ (lineRegion τ Δ) := by
  intro s hs t ht a b ha hb hab x hx
  have e : lineForm τ Δ (a • s + b • t) x = a * lineForm τ Δ s x + b * lineForm τ Δ t x := by
    simp only [lineForm, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    linear_combination (-(x ⬝ᵥ (τ.map Complex.im *ᵥ x))) * hab
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ht x hx
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hs x hx)) (mul_nonneg hb (ht x hx).le)

private theorem differentiableOn_eval_line (hθ : ThetaConstantLineHolomorphic) {M : ℕ}
    (a b : ℂ) (τ Δ : Matrix (Fin g) (Fin g) ℂ) (hΔ : Δ.IsSymm)
    (P : MvPolynomial (Characteristic g M) ℂ) :
    DifferentiableOn ℂ (fun t : ℂ => eval ((a + t * b) • thetaConstant M (τ + t • Δ)) P)
      {t | Siegel (τ + t • Δ)} := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiableOn_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p c hp =>
    simp only [eval_mul, eval_X, Pi.smul_apply, smul_eq_mul]
    exact hp.mul (((differentiableOn_const a).add (differentiableOn_id.mul
      (differentiableOn_const b))).mul (hθ g M c τ Δ hΔ))

theorem nullIdealPrimeOf_holds : NullIdealPrimeOf := by
  intro hθ g M
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Characteristic g M) ℂ) ∈ nullIdeal g M := htop ▸ Submodule.mem_top
    have := (mem_nullIdeal_iff 1).1 h1 1 _ (siegel_I_smul_one g)
    simp at this
  · by_contra hne
    obtain ⟨hP, hQ⟩ := not_or.1 hne
    simp only [mem_nullIdeal_iff, not_forall] at hP hQ
    obtain ⟨s₁, τ₁, hτ₁, hP₁⟩ := hP
    obtain ⟨s₂, τ₂, hτ₂, hQ₂⟩ := hQ
    have hΔ : (τ₂ - τ₁).IsSymm := hτ₂.1.sub hτ₁.1
    have hUS : lineRegion τ₁ (τ₂ - τ₁) ⊆ {t | Siegel (τ₁ + t • (τ₂ - τ₁))} :=
      fun t ht => siegel_of_mem_lineRegion hτ₁.1 hΔ ht
    have h0 : (0 : ℂ) ∈ lineRegion τ₁ (τ₂ - τ₁) := mem_lineRegion_of_siegel (by simpa using hτ₁)
    have h1 : (1 : ℂ) ∈ lineRegion τ₁ (τ₂ - τ₁) := mem_lineRegion_of_siegel (by simpa using hτ₂)
    have hUo := isOpen_lineRegion τ₁ (τ₂ - τ₁)
    have hf := (differentiableOn_eval_line hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ P).mono hUS
    have hh := (differentiableOn_eval_line hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ Q).mono hUS
    have hf0 : eval ((s₁ + (0 : ℂ) * (s₂ - s₁)) • thetaConstant M (τ₁ + (0 : ℂ) • (τ₂ - τ₁))) P
        ≠ 0 := by simpa using hP₁
    have hev : (fun t : ℂ => eval ((s₁ + t * (s₂ - s₁)) •
        thetaConstant M (τ₁ + t • (τ₂ - τ₁))) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(hf.continuousOn.continuousAt (hUo.mem_nhds h0)).eventually_ne hf0,
        hUo.mem_nhds h0] with t hft htU
      have hz := (mem_nullIdeal_iff (P * Q)).1 hPQ (s₁ + t * (s₂ - s₁)) _ (hUS htU)
      rw [eval_mul] at hz
      exact (mul_eq_zero.1 hz).resolve_left hft
    have hzero := (hh.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_lineRegion τ₁ (τ₂ - τ₁)).isPreconnected h0 hev h1
    exact hQ₂ (by simpa using hzero)

end AbcNumberFields.ThetaHeights
