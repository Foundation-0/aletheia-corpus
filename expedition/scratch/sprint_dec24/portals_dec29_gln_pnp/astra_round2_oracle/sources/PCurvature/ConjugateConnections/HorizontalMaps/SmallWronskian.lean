import PCurvature.ConjugateConnections.HorizontalMaps.SmallFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace PCurvatureTheory.Conjugate.Horizontal
open Filter Topology Real Metric Polynomial Set

theorem exists_large (g : ℝ[X]) {n : ℕ} (hg : g.natDegree ≤ n) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ t ∈ Icc (-1 : ℝ) 1, g.eval (cosh θ) ≤ exp (n * θ) * |g.eval t| := by
  obtain ⟨t, ht, h⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn (by simp) g.continuous.abs.continuousOn
  refine ⟨t, ht, (div_le_iff₀' (exp_pos _)).1 (le_of_forall_gt_imp_ge_of_dense fun M hM => ?_)⟩
  have h0 := (abs_nonneg _).trans_lt hM
  have := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) (P := C M⁻¹ * g) (one_le_cosh θ)
    (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hg)) fun x hx => by
      rw [eval_C_mul, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_one₀ h0]; exact le_trans (h hx) hM.le
  rw [Function.iterate_zero, id, id, Chebyshev.T_real_cosh, eval_C_mul, inv_mul_le_iff₀ h0, Int.cast_natCast] at this
  rw [div_le_iff₀ (exp_pos _), ← cosh_add_sinh]
  nlinarith [sinh_nonneg_iff.2 (by positivity : 0 ≤ n * θ)]

theorem coeff_prod_le (s : Multiset ℂ) {f : ℂ → ℝ} (hf : ∀ z, 1 + ‖z‖ ≤ f z) (k : ℕ) :
    ‖(s.map fun z => X - C z).prod.coeff k‖ ≤ (s.map f).prod := by
  induction s using Multiset.induction generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | cons z s ih =>
    have h0 := (norm_nonneg _).trans (ih 0)
    have : ‖(X * (s.map fun z => X - C z).prod).coeff k‖ ≤ (s.map f).prod := by cases k <;> simp [h0, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    exact (norm_sub_le_of_le this (norm_mul_le_of_le le_rfl (ih k))).trans (by nlinarith [hf z])

theorem exists_circle (a : ℂ) {r : ℝ} (hr : 0 < r) : ∃ θ : ℝ, ∀ (p : ℂ[X]) (n : ℕ), p.natDegree ≤ n →
    ∃ s ∈ Icc r (3 * r), ∀ x ∈ sphere a s, ∀ k, ‖p.coeff k‖ ≤ exp (n * θ) * ‖p.eval x‖ := by
  obtain ⟨θ, hθ, hc⟩ : ∃ θ, 0 ≤ θ ∧ (2 * r + 1 + ‖a‖) / r ≤ cosh θ :=
    ⟨_, by positivity, (self_le_sinh_iff.2 (by positivity)).trans (sinh_lt_cosh ((2 * r + 1 + ‖a‖) / r)).le⟩
  rw [div_le_iff₀ hr] at hc
  refine ⟨θ, fun p n hn => ?_⟩
  have hp := IsAlgClosed.splits p
  obtain ⟨t, ht, h⟩ := exists_large (p.roots.map fun z => C r * X + C (‖z - a‖ - 2 * r)).prod (n := n)
    ((natDegree_multiset_prod_le _).trans (by
      simp only [Multiset.map_map, Function.comp_def, natDegree_linear hr.ne']
      simpa using p.card_roots'.trans hn)) hθ
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_add, eval_mul, eval_C, eval_X] at h
  refine ⟨r * (2 - t), ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, fun x hx k => ?_⟩
  rw [hp.eval_eq_prod_roots]
  conv_lhs => rw [hp.eq_prod_roots]
  rw [coeff_C_mul, norm_mul, norm_mul, mul_left_comm]
  gcongr
  refine (coeff_prod_le _ (fun z => by linarith [norm_sub_norm_le z a]) k).trans (h.trans ?_)
  gcongr
  induction p.roots using Multiset.induction with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul, norm_mul]
    gcongr
    have := abs_norm_sub_norm_le (z - a) (x - a)
    rw [mem_sphere_iff_norm.1 hx, sub_sub_sub_cancel_right, norm_sub_rev z x] at this
    convert this using 2; ring

variable {ι V : Type*} {N : ι → ℕ} {L : ι → ℝ} [NormedAddCommGroup V] [NormedSpace ℂ V] {Δ : ι → ℂ[X]} {a : ℂ}

structure Thick (N : ι → ℕ) (Δ : ι → ℂ[X]) : Prop where
  deg : ∃ d, ∀ n, (Δ n).natDegree ≤ d * (N n + 1)
  large : ∃ K : ℝ, ∀ n, ∃ k, exp (-K * (N n + 1)) ≤ ‖(Δ n).coeff k‖

theorem Thick.circle (h : Thick N Δ) (a : ℂ) {r : ℝ} (hr : 0 < r) : ∃ s : ι → ℝ, (∀ n, s n ∈ Icc r (3 * r)) ∧
    (∀ n, ∀ x ∈ sphere a (s n), (Δ n).eval x ≠ 0) ∧ ∀ x : ι → ℂ, (∀ n, x n ∈ sphere a (s n)) → Small N 0 fun n => ((Δ n).eval (x n))⁻¹ := by
  obtain ⟨⟨d, hd⟩, K, hK⟩ := h
  obtain ⟨θ, hθ⟩ := exists_circle a hr
  choose s hs h using fun n => hθ _ _ (hd n)
  have key (n x) (hx : x ∈ sphere a (s n)) : (exp ((K + d * θ) * (N n + 1)))⁻¹ ≤ ‖(Δ n).eval x‖ := by
    obtain ⟨k, hk⟩ := hK n
    refine le_of_eq_of_le ?_ ((div_le_iff₀' (exp_pos _)).2 (hk.trans (h n x hx k)))
    rw [← exp_neg, ← exp_sub]; push_cast; ring_nf
  exact ⟨s, hs, fun n x hx => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (key n x hx)), fun x hx =>
    ⟨K + d * θ, fun n => by simpa using inv_le_of_inv_le₀ (exp_pos _) (key n _ (hx n))⟩⟩

theorem Thick.frequently (h : Thick N Δ) (a : ℂ) :
    ∃ᶠ x in around ι a, (∀ n, (Δ n).eval (x n) ≠ 0) ∧ Small N 0 fun n => ((Δ n).eval (x n))⁻¹ := fun H => by
  obtain ⟨r, hr, H⟩ := eventually_around.1 H
  obtain ⟨s, hs, h0, h⟩ := h.circle a (r := r / 4) (by positivity)
  have hx (n) := circleMap_mem_sphere a (R := s n) (by linarith [(hs n).1]) 0
  exact H _ (fun n => sphere_subset_ball (by linarith [(hs n).2]) (hx n)) ⟨fun n => h0 n _ (hx n), h _ hx⟩

variable [CompleteSpace V]

theorem exists_ratio {D : ℂ → ℂ} {Z : ℂ → V} {r s : ℝ} (hs : 0 < s) (hr : s < r) (hD : Differentiable ℂ D)
    (hZ : DifferentiableOn ℂ Z (ball a r)) (h0 : ∀ x ∈ sphere a s, D x ≠ 0) : ∃ c, ∃ y ∈ sphere a s, ∃ z ∈ sphere a s, ∀ x ∈ ball a s,
    ‖Z x - D x • c‖ ≤ ‖((2 * π * s : ℝ) : ℂ) • D y • (D z)⁻¹ • (D z)⁻¹ • (D z • deriv Z z - deriv D z • Z z)‖ := by
  have hsub : sphere a s ⊆ ball a r := sphere_subset_ball hr
  have hD₀ := hD.continuous.continuousOn (s := sphere a s)
  let F (z) := (D z)⁻¹ • (D z)⁻¹ • (D z • deriv Z z - deriv D z • Z z)
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere a s).exists_isMaxOn (f := fun z => ‖F z‖) (by simpa using hs.le)
    ((hD₀.inv₀ h0).smul ((hD₀.inv₀ h0).smul ((hD₀.smul ((hZ.deriv isOpen_ball).continuousOn.mono hsub)).sub
      (((hD.differentiableOn.deriv isOpen_ball).smul hZ).continuousOn.mono hsub)))).norm
  have hF (x) (hx : x ∈ sphere a s) : HasDerivAt (fun x => (D x)⁻¹ • Z x) (F x) x := by
    have := h0 x hx
    refine (((hD x).hasDerivAt.fun_inv this).fun_smul (hZ.hasDerivAt (isOpen_ball.mem_nhds (hsub hx)))).congr_deriv ?_
    simp only [F]; match_scalars <;> field_simp
  let c := (D (circleMap a s 0))⁻¹ • Z (circleMap a s 0)
  obtain ⟨y, hy, h⟩ := Complex.exists_mem_frontier_isMaxOn_norm (f := fun x => Z x - D x • c) isBounded_ball (nonempty_ball.2 hs)
    ((hZ.sub (hD.differentiableOn.smul_const c)).diffContOnCl_ball (closedBall_subset_ball hr))
  rw [frontier_ball a hs.ne'] at hy
  refine ⟨c, y, hy, z, hz, fun x hx => le_trans (h (subset_closure hx)) ?_⟩
  obtain ⟨t, ht, e⟩ : y ∈ circleMap a s '' Ioc 0 (2 * π) := by rwa [image_circleMap_Ioc, abs_of_pos hs]
  have hm := circleMap_mem_sphere a hs.le
  have : ‖(D y)⁻¹ • Z y - c‖ ≤ s * ‖F z‖ * ‖t - 0‖ := e ▸ convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => ((hF _ (hm t)).scomp t (hasDerivAt_circleMap a s t)).hasDerivWithinAt)
    (fun t _ => by simpa [norm_smul, abs_of_pos hs, hs] using hmax (hm t)) (mem_univ 0) (mem_univ t)
  rw [sub_zero, norm_of_nonneg ht.1.le] at this
  calc ‖Z y - D y • c‖ = ‖D y‖ * ‖(D y)⁻¹ • Z y - c‖ := by rw [← norm_smul, smul_sub, smul_inv_smul₀ (h0 y hy)]
    _ ≤ ‖D y‖ * (s * ‖F z‖ * (2 * π)) := by grw [this, ht.2]
    _ = ‖((2 * π * s : ℝ) : ℂ) • D y • F z‖ := by rw [norm_smul _ (D y • _), norm_smul (D y), Complex.norm_of_nonneg (by positivity)]; ring

theorem Thick.exists_ratio (hΔ : Thick N Δ) {Z : ι → ℂ → V} (hZ : ∀ᶠ z in 𝓝 a, ∀ n, DifferentiableAt ℂ (Z n) z)
    (hm : ∀ᶠ x in around ι a, Small N 0 fun n => (Δ n).eval (x n))
    (h : ∀ᶠ x in around ι a, Small N L fun n => (Δ n).eval (x n) • deriv (Z n) (x n) - (derivative (Δ n)).eval (x n) • Z n (x n)) :
    ∃ c : ι → V, ∀ᶠ x in around ι a, Small N L fun n => Z n (x n) - (Δ n).eval (x n) • c n := by
  obtain ⟨r₁, hr₁, h⟩ := eventually_around.1 (hm.and h)
  obtain ⟨r, hr, hZ⟩ := eventually_nhds_iff_ball.1 (hZ.and (ball_mem_nhds a hr₁))
  obtain ⟨s, hs, h0, hinv⟩ := hΔ.circle a (r := r / 4) (by positivity)
  have hlt (n) : s n < r := by linarith [(hs n).2]
  have hpos (n) : 0 < s n := by linarith [(hs n).1]
  choose c y hy z hz H using fun n =>
    Horizontal.exists_ratio (hpos n) (hlt n) (Δ n).differentiable (fun z hz => ((hZ z hz).1 n).differentiableWithinAt) (h0 n)
  have h (x : ι → ℂ) (hx : ∀ n, x n ∈ sphere a (s n)) := h x fun n => (hZ _ (sphere_subset_ball (hlt n) (hx n))).2
  have hπ : Small N 0 fun n => ((2 * π * s n : ℝ) : ℂ) := .of_bounded (2 * π * r) fun n => by
    have := hpos n
    grw [Complex.norm_of_nonneg (by positivity), hlt n]
  exact ⟨c, eventually_around.2 ⟨r / 4, by positivity, fun x hx =>
    (hπ.smul ((h y hy).1.smul ((hinv z hz).smul ((hinv z hz).smul (h z hz).2)))).mono fun n => by
      simpa only [Polynomial.deriv] using H n _ (ball_subset_ball (hs n).1 (hx n))⟩⟩

end PCurvatureTheory.Conjugate.Horizontal
