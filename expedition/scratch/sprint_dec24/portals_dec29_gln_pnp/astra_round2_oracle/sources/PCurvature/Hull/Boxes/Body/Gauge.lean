import PCurvature.Hull.Boxes.Body.Words

noncomputable section
namespace PCurvatureTheory.Hull.Boxes.Body
open Filter NumberField Real
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {σ α : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {ι : F →+* ℂ} {b : ℝ}

structure Gauge (ι : F →+* ℂ) (α : Type) (b : ℝ) (ν : ∀ M, Seminorm ℂ ((σ → Fin M) → ℂ)) : Prop where
  word {t t' : ℝ} : t < t' → ∃ G : Word F σ Cut α, ∀ᶠ s in late F α b, ∀ x,
    exp (t * s.N) * ν s.M x ≤ ‖s.act ι G x‖ ∧ ‖s.act ι G x‖ ≤ exp (t' * s.N) * ν s.M x
  le_norm : ∃ C : ℝ, ∀ᶠ s in late F α b, ∀ x, ν s.M x ≤ exp (C * s.N) * ‖x‖
  norm_le : ∃ C : ℝ, ∀ᶠ s in late F α b, ∀ x, ‖x‖ ≤ exp (C * s.N) * ν s.M x

omit [Nonempty σ] in
theorem body_lemma8 {u C : ℝ} (hu : 0 ≤ u) (h : card σ * u * b < C) :
    ∀ᶠ s in late F α b, ∀ (x : (σ → Fin s.M) → ℂ) z, (∀ l, ‖z l‖ ≤ exp u) → ‖value z x‖ ≤ exp (C * s.N) * ‖x‖ := by
  have hε := half_pos (sub_pos.2 h)
  filter_upwards [boxes_lemma8 (card σ * u) hε, boxes_lemma9 1 (card σ) hε] with s h1 h2 x z hz
  rw [one_mul] at h2
  grw [norm_value_le hu hz, h2, ← exp_add]
  gcongr
  linarith [(abs_le.1 h1).2]

omit [Nonempty σ] in
theorem body_lemma2 (r : σ → ℝ) :
    ∃ C : ℝ, ∀ᶠ s in late F α b, ∀ (x : (σ → Fin s.M) → ℂ) z, (∀ l, ‖z l‖ ≤ r l) → ‖value z x‖ ≤ exp (C * s.N) * ‖x‖ :=
  ⟨_, (body_lemma8 (norm_nonneg r) (lt_add_one _)).mono fun s h x z hz => h x z fun l => by
    linarith [hz l, le_norm_self (r l), norm_le_pi_norm r l, add_one_le_exp ‖r‖]⟩

theorem exists_inside (hι : ¬ComplexEmbedding.IsReal ι) (c : ℂ) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) : ∃ a ρ : F, ρ ≠ 0 ∧
    (∀ z, ‖z‖ = 1 → dist (ι a + ι ρ * z) c ≤ r) ∧ ∀ z, dist z c ≤ r → ‖(z - ι a) / ι ρ‖ ≤ exp u := by
  obtain ⟨ρ, h1, h2⟩ := exists_norm hι (by positivity) (div_lt_self hr (one_lt_exp_iff.2 hu))
  have h0 : 0 < ‖ι ρ‖ := lt_trans (by positivity) h1
  rw [div_lt_iff₀' (exp_pos _)] at h1
  obtain ⟨a, ha⟩ := (denseRange hι).exists_dist_lt c (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
  rw [lt_min_iff] at ha
  refine ⟨a, ρ, by simpa using h0, fun z hz => ?_, fun z hz => ?_⟩
  · have := dist_triangle_right (ι a + ι ρ * z) c (ι a)
    rw [dist_self_add_left, norm_mul, hz] at this
    linarith
  · rw [norm_div, div_le_iff₀ h0, ← dist_eq_norm]
    linarith [dist_triangle z c (ι a)]

theorem gauge_disc (hι : ¬ComplexEmbedding.IsReal ι) (hb : 0 < b) (c : σ → ℂ) {r : σ → ℝ} (hr : ∀ l, 0 < r l) : Gauge ι α b (discNorm c r) where
  word {t t'} h := by
    obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, t' = t + 3 * ε := ⟨(t' - t) / 3, by linarith, by ring⟩
    have hσ : 0 < card σ := Fintype.card_pos
    have hu : 0 < ε / (card σ * b) := by positivity
    choose a ρ hρ h1 h2 using fun l => exists_inside hι (c l) (hr l) hu
    obtain ⟨G, hG⟩ := body_lemma4 α hι hb a ρ hρ (show t + 2 * ε < t + 3 * ε by linarith)
    use G
    filter_upwards [hG, body_lemma8 (σ := σ) (C := 2 * ε) hu.le (by field_simp; simp), (boxes_lemma1 hb).eventually_gt_atTop 0] with s hG hv hM x
    obtain ⟨y, hy, lo, hi⟩ := hG x
    have : discNorm c r s.M x ≤ exp (2 * ε * s.N) * ‖y‖ := (discNorm_le (by positivity)).2 fun z hz => by
      simpa [hy, mul_div_cancel₀, hρ] using hv y _ fun l => h2 l _ (hz l)
    constructor
    · grw [this, ← lo, add_mul, exp_add, mul_assoc (exp _)]
    · grw [hi, norm_le_of_value (x := y) hM fun z hz => hy z ▸ le_discNorm fun l => h1 l _ (hz l)]
  le_norm := (body_lemma2 fun l => ‖c l‖ + r l).imp fun C h => h.mono fun s h x =>
    (discNorm_le (by positivity)).2 fun z hz => h x z fun l => norm_le_of_mem_closedBall (hz l)
  norm_le := by
    choose a ρ hρ h1 h2 using fun l => exists_inside hι (c l) (hr l) one_pos
    obtain ⟨G, hG⟩ := body_lemma4 α hι hb a ρ hρ one_pos
    obtain ⟨C, hC⟩ := body_lemma2 (F := F) (α := α) (b := b) fun l => (1 + ‖ι (a l)‖) / ‖ι (ρ l)‖
    use C
    filter_upwards [hG, hC, (boxes_lemma1 hb).eventually_gt_atTop 0] with s hG hv hM x
    obtain ⟨y, hy, -⟩ := hG x
    grw [← norm_le_of_value (x := y) (u := discNorm c r s.M x) hM fun z hz => hy z ▸ le_discNorm fun l => h1 l _ (hz l)]
    refine norm_le_of_value hM fun z hz => ?_
    simpa [hy, mul_div_cancel₀, hρ] using hv y (fun l => (z l - ι (a l)) / ι (ρ l)) fun l => by grw [norm_div, norm_sub_le, hz]

theorem gauge_norm (hι : ¬ComplexEmbedding.IsReal ι) (hb : 0 < b) : Gauge ι α b fun M => normSeminorm ℂ ((σ → Fin M) → ℂ) where
  word {t t'} h := by
    obtain ⟨u, h1, h2⟩ := exists_between h
    obtain ⟨G, hG⟩ := (gauge_disc (α := α) hι hb (0 : σ → ℂ) fun _ => one_pos).word h1
    use G
    filter_upwards [hG, body_lemma8 (σ := σ) (C := t' - u) le_rfl (by simpa), (boxes_lemma1 hb).eventually_gt_atTop 0] with s hG hv hM x
    rw [coe_normSeminorm]
    constructor
    · grw [← (hG x).1, ← norm_le_of_value hM fun z hz => le_discNorm (c := 0) (r := fun _ => 1) (x := x) (by simp [hz])]
    · grw [(hG x).2, (discNorm_le (c := 0) (r := fun _ => 1) (by positivity)).2 fun z hz => hv x z (by simpa using hz), ← mul_assoc, ← exp_add,
        ← add_mul, add_sub_cancel]
  le_norm := ⟨0, by simp⟩
  norm_le := ⟨0, by simp⟩

end PCurvatureTheory.Hull.Boxes.Body
