import ZilberPink.Siegel.PointCounting.IdempotentFiltration

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count
open Matrix Filter Topology IdempotentFiltration

variable {g : ℕ}

def Low (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m

def Good (c C c' : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  τ.IsSymm ∧ (∀ a b, |(τ a b).re| ≤ 1) ∧ Low c' τ ∧ ∃ y : Fin g → ℝ, (∀ a, 0 < y a) ∧
    (∀ a b, |(τ a b).im| ≤ C * y a) ∧
    ∀ m : Fin g → ℝ, c * ∑ a, y a * m a ^ 2 ≤ ∑ a, ∑ b, m a * (τ a b).im * m b

def Disc (Q : (I8 g → ℂ) → Matrix (Fin g) (Fin g) ℂ → Prop) (d₀ : I8 g → ℤ)
    (p : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (τ : ℂ → Matrix (Fin g) (Fin g) ℂ) (d : ℂ → I8 g → ℂ),
    (∀ a b, DifferentiableOn ℂ (fun t => τ t a b) (Metric.ball 0 1)) ∧
    (∀ e, DifferentiableOn ℂ (fun t => d t e) (Metric.ball 0 1)) ∧ τ 0 = p ∧
    d 0 = (fun e => (d₀ e : ℂ)) ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0) ∧
    (∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval ![d t e, d t e'] H = 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t).IsSymm ∧ ((τ t).map Complex.im).PosDef ∧ Q (d t) (τ t)

theorem posDef_near {c : ℝ} (hc : 0 < c) {τ σ : Matrix (Fin g) (Fin g) ℂ} (h : Low c τ)
    (hσ : σ.IsSymm) (hd : ∀ a b, ‖σ a b - τ a b‖ < c / (g + 1)) : (σ.map Complex.im).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_
  · ext a b
    simp [hσ.apply a b]
  have hpos : 0 < ∑ a, m a ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hm
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
  set δ : ℝ := c / (g + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * g + δ = c := by rw [hδ]; field_simp
  have h1 : m ⬝ᵥ τ.map Complex.im *ᵥ m - ∑ a, ∑ b, δ / 2 * (m a ^ 2 + m b ^ 2) ≤
      m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have := abs_le.1 ((Complex.abs_im_le_norm _).trans (hd a b).le)
    rw [Complex.sub_im] at this
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sq_nonneg (m a + m b)),
      mul_nonneg (sub_nonneg.2 this.2) (sq_nonneg (m a - m b))]
  have h2 : ∑ a, ∑ b, δ / 2 * (m a ^ 2 + m b ^ 2) = δ * g * ∑ a, m a ^ 2 := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := h m
  rw [star_trivial]
  nlinarith [mul_pos hδ0 hpos]

theorem tau_symm {K : ℕ} (w : Fin K → Fin g → ℤ) (ζ : Fin K → ℂ) : (tau w ζ).IsSymm := by
  ext a b
  simp [tau, mul_comm]

theorem disc_of_germ {K : ℕ} (w : Fin K → Fin g → ℤ) (hw : Function.Injective (tau w)) {c : ℝ}
    (hc : 0 < c) (Q : (I8 g → ℂ) → Matrix (Fin g) (Fin g) ℂ → Prop) (d₀ : I8 g → ℤ) (p : Fin K → ℂ)
    (hp : Low c (tau w p)) (h : Germ (fun d ζ => Q d (tau w ζ)) d₀ p) : Disc Q d₀ (tau w p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  choose H hH0 hH using h7
  have ha : ∀ a b, AnalyticAt ℂ (fun s => tau w (ζ s) a b) 0 := fun a b =>
    Finset.analyticAt_fun_sum (f := fun j s => ζ s j * ((w j a : ℂ) * (w j b : ℂ))) Finset.univ
      fun j _ => (analyticAt_pi_iff.1 h2 j).fun_mul analyticAt_const
  have hn : ∀ a b, ∀ᶠ s in 𝓝 (0 : ℂ), ‖tau w (ζ s) a b - tau w p a b‖ < c / (g + 1) := by
    intro a b
    have := Metric.tendsto_nhds.1 (ha a b).continuousAt.tendsto (c / (g + 1)) (by positivity)
    simpa only [dist_eq_norm, h3] using this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all.2 fun a => eventually_all.2 fun b => (ha a b).eventually_analyticAt).and
      (h1.eventually_analyticAt.and (h6.and
        ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
          (eventually_all.2 fun a => eventually_all.2 fun b => hn a b)))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => tau w (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', hH0 e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨tau_symm _ _,
      posDef_near hc hp (tau_symm _ _) (hb _ (hm t ht)).2.2.2.2, (hb _ (hm t ht)).2.2.1⟩⟩
  · exact (((hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t
      (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra hne
    refine hcon ⟨s / r, ?_, fun e => hne ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := hw e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

def CountOn {α : Type} [Fintype α] (β : Type) (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) (ε : ℝ)
    (𝔊 : Set (Matrix (Fin g) (Fin g) ℂ)) : Prop :=
  ∃ C : ℝ, ∀ (a : β → α → ℂ) (T : ℝ) (S : Finset (Matrix (Fin g) (Fin g) ℂ))
    (v : Matrix (Fin g) (Fin g) ℂ → I8 g → ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ 𝔊 ∧ (∀ k, ∑ i, a k i * θ i p = 0) ∧ PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => (v p e : ℂ)) (PeriodIdempotent p) ∧
      ∀ e, |(v p e : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S,
      Disc (fun d τ => (∀ k, ∑ i, a k i * θ i τ = 0) ∧ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent τ)) (v p') p

theorem count_chart (h0 : ChartCountUniform) {α : Type} [Fintype α] (β : Type) [Fintype β]
    (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : Function.Injective (tau w)) {c : ℝ} (hc : 0 < c) (B : ℝ)
    (hθ : ∀ i, ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (qe ζ) = θ i (tau w ζ)) ∧
      ∀ q ∈ closure (qe '' {ζ | Low c (tau w ζ)}), AnalyticAt ℂ F q) :
    CountOn β θ ε (tau w '' {ζ | Low c (tau w ζ) ∧ (∀ a b, |(tau w ζ a b).re| ≤ 1) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  classical
  choose F hF hFa using hθ
  obtain ⟨R, hR⟩ := keep_poly w
  obtain ⟨c₁, hc₁, hA⟩ := keep_lin w c hc
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) (I8 g) (Fin 3 × I8 g) (I8 g) α β F
    {ζ | Low c (tau w ζ) ∧ (∀ a b, |(tau w ζ a b).re| ≤ 1) ∧ ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B} B
    (fun ζ h => h.2.2) (fun q hq i => hFa i q
      (closure_mono (Set.image_mono fun ζ h => h.1) hq)) ε hε
  refine ⟨C * c₁ ^ ε, fun a T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := Finset.subset_set_image_iff.1 fun p hp => (hS p hp).1
  have hS2 := fun ζ (h : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ h)
  have hE : ∀ ζ, ExponentialLinearRelations F a ζ ↔ ∀ k, ∑ i, a k i * θ i (tau w ζ) = 0 := fun ζ => by
    simp only [ExponentialLinearRelations, hF]
  have hT' : T ≤ c₁ * T := le_mul_of_one_le_left (by linarith) hc₁
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c₁ * T) S' (fun ζ => v (tau w ζ)) a R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => ⟨hS' hp, (hE p).2 (hS2 p hp).2.1, (hR _ _).2 (hS2 p hp).2.2.1,
      fun e => ((hS2 p hp).2.2.2 e).trans hT'⟩)
    (fun p' hp' => by
      obtain ⟨A, a1, a2, a3⟩ := hA (v (tau w p')) T hT (hS2 p' hp').2.2.2
      exact ⟨A, a1, fun s ζ hs h => (hR _ _).2 (a2 s ζ hs ((hR _ _).1 h)),
        fun p hp h => a3 p (hS' hp).2.1 (hS' hp).1 ((hR _ _).1 h)⟩)
    (by
      rw [Finset.card_image_of_injective _ hw] at hcard
      rwa [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc])
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp',
    disc_of_germ w hw hc _ _ p (hS' hp).1 ?_⟩
  simpa only [hE, hR] using hG

theorem count_cover {α : Type} [Fintype α] (β : Type) (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) (ε : ℝ)
    {n : ℕ} (𝔊 : Fin n → Set (Matrix (Fin g) (Fin g) ℂ)) (h : ∀ i, CountOn β θ ε (𝔊 i))
    (𝔊' : Set (Matrix (Fin g) (Fin g) ℂ)) (hc : ∀ p ∈ 𝔊', ∃ i, p ∈ 𝔊 i) : CountOn β θ ε 𝔊' := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun a T S v hT hS hcard => ?_⟩
  have h1 : S.card ≤ ∑ i, (S.filter fun p => p ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc p (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have h2 : ∑ i, C i * T ^ ε < ∑ i, ((S.filter fun p => p ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast h1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt h2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i a T _ v hT (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩

theorem count_mat (h0 : ChartCountUniform) (hch : RankOneConesCoverForms) {α : Type} [Fintype α] (β : Type) [Fintype β]
    (θ : α → Matrix (Fin g) (Fin g) ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (hN : 0 < N) {c c' : ℝ} (C : ℝ)
    (hc : 0 < c) (hc' : 0 < c')
    (hθ : ∀ (K : ℕ) (w : Fin K → Fin g → ℤ), (∀ j a, (N : ℤ) ∣ w j a) → ∀ i, ∃ F : (Fin K → ℂ) → ℂ,
      (∀ ζ, F (qe ζ) = θ i (tau w ζ)) ∧
        ∀ q ∈ closure (qe '' {ζ | Low c' (tau w ζ)}), AnalyticAt ℂ F q) :
    CountOn β θ ε {τ | Good c C c' τ} := by
  obtain ⟨n, K, w, B, h1, h2, h3⟩ := hch g N c C hN hc
  refine count_cover β θ ε _ (fun i => count_chart h0 β θ hε (w i) (h2 i) hc' B (hθ _ _ (h1 i))) _ ?_
  rintro τ ⟨a1, a2, a3, y, a4, a5, a6⟩
  obtain ⟨i, ζ, rfl, hζ⟩ := h3 τ y a1 a4 a5 a2 a6
  exact ⟨i, ζ, ⟨a3, a2, hζ⟩, rfl⟩

theorem exists_finite_same_zeroLocus {κ : Type} [Finite κ] (s : Set (MvPolynomial κ ℂ)) :
    ∃ (n : ℕ) (P : Fin n → MvPolynomial κ ℂ), ∀ x : κ → ℂ,
      (∀ i, MvPolynomial.eval x (P i) = 0) ↔ ∀ Q ∈ s, MvPolynomial.eval x Q = 0 := by
  obtain ⟨n, P, hP⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (Ideal.span s))
  refine ⟨n, P, fun x => ?_⟩
  have h1 : (∀ Q ∈ s, MvPolynomial.eval x Q = 0) ↔
      Ideal.span s ≤ RingHom.ker (MvPolynomial.eval x) := by
    rw [Ideal.span_le]
    rfl
  rw [h1, ← hP, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem analyticAt_eval {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : κ → E → ℂ) (q : E)
    (h : ∀ i, AnalyticAt ℂ (F i) q) (P : MvPolynomial κ ℂ) :
    AnalyticAt ℂ (fun x => MvPolynomial.eval (fun i => F i x) P) q := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p p' h1 h2 => simpa using h1.fun_add h2
  | mul_X p i h1 => simpa using h1.fun_mul (h i)

end SiegelZilberPink.Count
