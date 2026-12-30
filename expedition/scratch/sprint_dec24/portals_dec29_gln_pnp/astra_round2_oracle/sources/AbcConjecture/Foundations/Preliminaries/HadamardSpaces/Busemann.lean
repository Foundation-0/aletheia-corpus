module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace AbcFoundations
namespace Hadamard
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def busemannQuotient (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem busemann_eq_of_tendsto {n : X} {b : ℝ} (h : Tendsto (busemannQuotient γ n) atTop (𝓝 b)) : auxiliaryFunction₃ γ n = b := h.limUnder_eq

theorem busemann_comp_isometry {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    auxiliaryFunction₃ (fun t => g (γ t)) (g n) = auxiliaryFunction₃ γ n := by
  simp only [auxiliaryFunction₃, hg.dist_eq]

theorem tendsto_const_div_two_mul (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem busemann_base (γ : ℝ≥0 → X) : auxiliaryFunction₃ γ (γ 0) = 0 :=
  busemann_eq_of_tendsto (tendsto_const_nhds.congr fun t => by rw [busemannQuotient, sub_self, zero_div])

theorem isRay_const (p : X) : IsRay (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem busemann_const (p n : X) : auxiliaryFunction₃ (fun _ => p) n = 0 :=
  busemann_eq_of_tendsto ((tendsto_const_div_two_mul (-dist n p ^ 2)).congr fun t => by simp [busemannQuotient])

theorem IsRay.dist_base (h : IsRay γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [Hadamard X]

theorem IsRay.eq_geo (h : IsRay γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = geo (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_geodesic_sq_le (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist_base, h.dist_base, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem IsRay.antitoneOn_busemannQuotient (h : IsRay γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_geodesic_sq_le (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.eq_geo hst ht, h.dist_base] at cn
  simp only [busemannQuotient, h.dist_base, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [Hadamard X] in
theorem IsRay.le_busemannQuotient (h : IsRay γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have tri := dist_triangle n (γ 0) (γ t)
  rw [h.dist_base] at tri
  have sq := pow_le_pow_left₀ dist_nonneg tri 2
  rw [busemannQuotient, h.dist_base, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem IsRay.tendsto_busemannQuotient_and_le (h : IsRay γ c) (n : X) : Tendsto (busemannQuotient γ n) atTop (𝓝 (auxiliaryFunction₃ γ n)) ∧
    ∀ t, 0 < t → auxiliaryFunction₃ γ n ≤ busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.antitoneOn_busemannQuotient n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.le_busemannQuotient n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (busemannQuotient γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_const_div_two_mul (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [busemann_eq_of_tendsto lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.antitoneOn_busemannQuotient n ht (ht.trans_le hs) hs

theorem IsRay.tendsto_busemannQuotient (h : IsRay γ c) (n : X) : Tendsto (busemannQuotient γ n) atTop (𝓝 (auxiliaryFunction₃ γ n)) :=
  (h.tendsto_busemannQuotient_and_le n).1

theorem IsRay.dist_one_sq_le (h : IsRay γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * auxiliaryFunction₃ γ n := by
  have := (h.tendsto_busemannQuotient_and_le n).2 1 one_pos
  rw [busemannQuotient, h.dist_base, NNReal.coe_one] at this
  linarith

theorem IsRay.busemann_sub_busemann_le₂ (h : IsRay γ c) (h' : IsRay γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (auxiliaryFunction₃ γ n - auxiliaryFunction₃ γ' n) - (auxiliaryFunction₃ γ n' - auxiliaryFunction₃ γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_busemannQuotient n).sub (h'.tendsto_busemannQuotient n)).sub
    ((h.tendsto_busemannQuotient n').sub (h'.tendsto_busemannQuotient n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := quad n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [busemannQuotient, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem IsRay.abs_busemann_sub_busemann_le (h : IsRay γ c) (h' : IsRay γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(auxiliaryFunction₃ γ n - auxiliaryFunction₃ γ' n) - (auxiliaryFunction₃ γ n' - auxiliaryFunction₃ γ' n')| ≤ D * dist n n' := by
  have h₁ := h.busemann_sub_busemann_le₂ h' hD n n'
  have h₂ := h.busemann_sub_busemann_le₂ h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem IsRay.abs_busemann_sub_le (h : IsRay γ c) (n n' : X) : |auxiliaryFunction₃ γ n - auxiliaryFunction₃ γ n'| ≤ c * dist n n' := by
  simpa only [busemann_const, sub_zero] using h.abs_busemann_sub_busemann_le (isRay_const (γ 0))
    (fun t => by rw [dist_comm, h.dist_base]) n n'

theorem IsRay.continuous_busemann₂ (h : IsRay γ c) : Continuous (auxiliaryFunction₃ γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.abs_busemann_sub_le n n').continuous

theorem IsRay.busemann_comp_mul (h : IsRay γ c) (ξ : ℝ≥0) (n : X) : auxiliaryFunction₃ (fun t => γ (t * ξ)) n = ξ * auxiliaryFunction₃ γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, busemann_const, NNReal.coe_zero, zero_mul]
  have hξ' : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hξ'
  refine busemann_eq_of_tendsto ((((h.tendsto_busemannQuotient n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [busemannQuotient, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end Hadamard
end AbcFoundations
