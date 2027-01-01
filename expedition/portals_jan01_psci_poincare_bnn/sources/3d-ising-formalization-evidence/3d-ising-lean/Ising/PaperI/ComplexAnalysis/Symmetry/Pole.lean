import Ising.PaperI.ComplexAnalysis.Symmetry.Compare

/-!
# Symmetry of the Green function: harmonic dependence on the pole (all statements proved)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2466-2467 (the
symmetry of the Green function; overview in `CombQSMain.lean`).

Let `G q = g_R(·, q)` be Green functions of `S_R` for all poles `q ∈ S_R`. This file proves that
`q ↦ G q a` is harmonic on `S_R \ {a}`, using only the two-circle lemma `combQS_two_circle`.
Notation: `φ = chartAt ℂ b₀`, `b` a point of the chart domain, `c = φ b`, `ρ₁ < ρ₂` good radii
for `g_b = G b` with factor `θ`, `D₁` the open coordinate disc `|z - c| < ρ₁`.

* `combQS_pole_close` (**Lipschitz dependence on the pole**): for a pole `q` with
  `|φ q - c| < ρ₁`, `|g_q - g_b| ≤ 2 (-log (1 - |φ q - c|/ρ₁)) / (1 - θ)` on `S_R \ D₁`.
  Route: `combQS_two_circle` for `F = ±(g_q - g_b)` and `H = ±(w_q - w_b)`, `w_q`, `w_b` the
  regular parts of `combQS_chart_regular` on the closed disc of radius `ρ₂`; on both circles
  `F ∘ φ⁻¹ - H = log |z - c| - log |z - φ q| = -log |1 - (φ q - c)/(z - c)|`, bounded by
  `combQS_plane_abs_log_one_sub`. (`q ∈ S_R` and `q, b ∈ φ⁻¹(D₁)`, so `F` is harmonic off
  `φ⁻¹(D₁)`.)
* `combQS_pole_mean` (**discrete mean value property in the pole**): for `0 < ρ < ρ₁`, `n ≥ 1`
  and the poles `q_k = φ⁻¹(c + ρ e^{2πik/n})`,
  `|(1/n) Σ_k G q_k - g_b| ≤ 2 (-log (1 - (ρ/ρ₁)ⁿ)) / (1 - θ)` on `S_R \ D₁`.
  Route: `combQS_two_circle` for `F = ±((1/n) Σ_k G q_k - g_b)`,
  `H = ±((1/n) Σ_k w_{q_k} - w_b)`; on the circles
  `F ∘ φ⁻¹ - H = -((1/n) Σ_k log |z - z_k| - log |z - c|)`, bounded by
  `combQS_plane_roots_mean_bound`. Finite sums of harmonic functions:
  `combQX_gf_mharmonicAt_finsum` or induction with `combRS_mharmonicAt_add`; limits of finite
  sums: `tendsto_finsetSum`.
* `combQS_pole_harmonic`: `q ↦ G q a` is harmonic at every `b ∈ S_R \ {a}`.
  Route: `φ = chartAt ℂ b`, `f z = G (φ⁻¹ z) a` on a disc `V = ball (φ b) η` with
  `φ⁻¹(V) ⊆ S_R \ {a}`. For `z ∈ V` and `b' = φ⁻¹ z` take good radii for `G b'` in the chart
  `φ` with `φ⁻¹(closedBall z ρ₂) ⊆ φ⁻¹(V)` (`combQS_cmp_goodRadii_exists`). Then
  `combQS_pole_close` (at `x = a`) gives the continuity of `f` at `z`; `combQS_pole_mean`
  (at `x = a`, `n → ∞`) and `combQS_plane_riemann` give
  `Real.circleAverage f z ρ = f z` for `0 < ρ < ρ₁`; conclude with
  `combQS_plane_harmonic_of_mean`. `combRS_MHarmonicAt (fun q ↦ G q a) b` unfolds to
  `HarmonicAt (f) (φ b)`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-- **Two logarithmic poles seen from outside.** For `|a - c| < ρ₁ ≤ |z - c|`,
`|log |z - c| - log |z - a|| ≤ -log (1 - |a - c|/ρ₁)`: the difference equals
`-log |1 - (a - c)/(z - c)|`. -/
theorem combQS_pole_log_sub_bound {z c a : ℂ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ha : ‖a - c‖ < ρ₁)
    (hz : ρ₁ ≤ ‖z - c‖) :
    |Real.log ‖z - c‖ - Real.log ‖z - a‖| ≤ -Real.log (1 - ‖a - c‖ / ρ₁) := by
  have hzc : z - c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  have hs : ‖a - c‖ / ρ₁ < 1 := (div_lt_one hρ₁).2 ha
  have hζ : ‖(a - c) / (z - c)‖ ≤ ‖a - c‖ / ρ₁ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hρ₁ hz
  have key := combQS_plane_abs_log_one_sub hζ hs
  have hfac : z - a = (z - c) * (1 - (a - c) / (z - c)) := by
    field_simp
    ring
  have h1 : 1 - (a - c) / (z - c) ≠ 0 := by
    intro h
    have h2 : (a - c) / (z - c) = 1 := by linear_combination -h
    rw [h2, norm_one] at hζ
    linarith
  rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hzc) (norm_ne_zero_iff.2 h1),
    show Real.log ‖z - c‖ - (Real.log ‖z - c‖ + Real.log ‖1 - (a - c) / (z - c)‖) =
      -Real.log ‖1 - (a - c) / (z - c)‖ by ring, abs_neg]
  exact key

/-- A finite sum of functions harmonic at a point of the plane is harmonic there. -/
theorem combQS_pole_harmonicAt_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {x : ℂ}
    (hf : ∀ i ∈ s, InnerProductSpace.HarmonicAt (f i) x) :
    InnerProductSpace.HarmonicAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z ↦ ?_)).1 h1
    simp [Finset.sum_insert ha]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- A finite sum of functions harmonic at a point of the surface is harmonic there. -/
theorem combQS_pole_mharmonicAt_sum {ι : Type} (s : Finset ι) {f : ι → S → ℝ} {x : S}
    (hf : ∀ i ∈ s, combRS_MHarmonicAt (f i) x) :
    combRS_MHarmonicAt (fun y ↦ ∑ i ∈ s, f i y) x :=
  combQS_pole_harmonicAt_sum s (f := fun i z ↦ f i ((chartAt ℂ x).symm z)) hf

/-- **Two-sided two-circle estimate.** Let `g` be a Green function of `S_R` with pole `b`,
`c = chartAt ℂ b₀ b`, `ρ₁ < ρ₂` good radii with factor `θ`. If `F` is harmonic on `S_R` outside
the open coordinate disc of radius `ρ₁`, tends to `0` at `∂S_R`, and `H` is harmonic near the
closed coordinate disc of radius `ρ₂` with `|F ∘ φ⁻¹ - H| ≤ δ` on the closed annulus
`ρ₁ ≤ |z - c| ≤ ρ₂`, then `|F| ≤ 2δ/(1 - θ)` on `S_R` outside the open disc
(`combQS_two_circle` for `F`, `H` and for `-F`, `-H`). -/
theorem combQS_pole_abs_le (hπ : combRS_CoverData π p) {R : ℝ} {b₀ b : S}
    (hb : b ∈ (chartAt ℂ b₀).source) {g : S → ℝ} (hg : combQX_IsGreenAt π R b g)
    {ρ₁ ρ₂ θ : ℝ} (hrad : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ b) g ρ₁ ρ₂ θ) {F : S → ℝ}
    (hF : ∀ x ∈ combRS_sublevel π R,
      x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ → combRS_MHarmonicAt F x)
    (hFb : ∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto F (𝓝[combRS_sublevel π R] x) (𝓝 0))
    {H : ℂ → ℝ} (hH : InnerProductSpace.HarmonicOnNhd H (closedBall (chartAt ℂ b₀ b) ρ₂))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ z : ℂ, ρ₁ ≤ ‖z - chartAt ℂ b₀ b‖ → ‖z - chartAt ℂ b₀ b‖ ≤ ρ₂ →
      |F ((chartAt ℂ b₀).symm z) - H z| ≤ δ) :
    ∀ x ∈ combRS_sublevel π R,
      x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ → |F x| ≤ 2 * δ / (1 - θ) := by
  have hρ₁₂ : ρ₁ < ρ₂ := hrad.2.1
  intro x hx hxn
  have hs1 : ∀ z ∈ sphere (chartAt ℂ b₀ b) ρ₁,
      |F ((chartAt ℂ b₀).symm z) - H z| ≤ δ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact hbd z hz.ge (hz.le.trans hρ₁₂.le)
  have hs2 : ∀ z ∈ sphere (chartAt ℂ b₀ b) ρ₂,
      |F ((chartAt ℂ b₀).symm z) - H z| ≤ δ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact hbd z (hρ₁₂.le.trans hz.ge) hz.le
  have h1 := combQS_two_circle hπ hb hg hrad hF hFb hH hδ
    (fun z hz ↦ by have := abs_le.1 (hs1 z hz); linarith)
    (fun z hz ↦ by have := abs_le.1 (hs2 z hz); linarith) x hx hxn
  have h2 := combQS_two_circle hπ hb hg hrad (F := fun y ↦ -F y) (H := fun z ↦ -H z)
    (fun y hy hyn ↦ (hF y hy hyn).neg) (fun y hy ↦ by simpa using (hFb y hy).neg)
    hH.neg hδ
    (fun z hz ↦ by have := abs_le.1 (hs1 z hz); linarith)
    (fun z hz ↦ by have := abs_le.1 (hs2 z hz); linarith) x hx hxn
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Lipschitz dependence of the Green function on its pole.** Let `g_b`, `g_q` be Green
functions of `S_R` with poles `b`, `q` in the domain of the chart at `b₀`, and `ρ₁ < ρ₂` good
radii for `g_b` with factor `θ`. If `|φ q - φ b| < ρ₁`, then on `S_R` outside the open
coordinate disc of radius `ρ₁` about `b`,
`|g_q - g_b| ≤ 2 (-log (1 - |φ q - φ b|/ρ₁)) / (1 - θ)`. -/
theorem combQS_pole_close (hπ : combRS_CoverData π p) {R : ℝ} {b₀ b : S}
    (hb : b ∈ (chartAt ℂ b₀).source) {gb : S → ℝ} (hgb : combQX_IsGreenAt π R b gb)
    {ρ₁ ρ₂ θ : ℝ} (hrad : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ b) gb ρ₁ ρ₂ θ) {q : S}
    (hq : q ∈ (chartAt ℂ b₀).source) (hqρ : ‖chartAt ℂ b₀ q - chartAt ℂ b₀ b‖ < ρ₁)
    {gq : S → ℝ} (hgq : combQX_IsGreenAt π R q gq) :
    ∀ x ∈ combRS_sublevel π R, x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ →
      |gq x - gb x| ≤
        2 * (-Real.log (1 - ‖chartAt ℂ b₀ q - chartAt ℂ b₀ b‖ / ρ₁)) / (1 - θ) := by
  obtain ⟨hρ₁, -, -, -, hD, -⟩ := id hrad
  obtain ⟨wb, hwb, hwb2⟩ := combQS_chart_regular hD hb hgb
  obtain ⟨wq, hwq, hwq2⟩ := combQS_chart_regular hD hq hgq
  have hs : ‖chartAt ℂ b₀ q - chartAt ℂ b₀ b‖ / ρ₁ < 1 := (div_lt_one hρ₁).2 hqρ
  have hs0 : 0 ≤ ‖chartAt ℂ b₀ q - chartAt ℂ b₀ b‖ / ρ₁ :=
    div_nonneg (norm_nonneg _) hρ₁.le
  have hδ : 0 ≤ -Real.log (1 - ‖chartAt ℂ b₀ q - chartAt ℂ b₀ b‖ / ρ₁) := by
    have := Real.log_nonpos (x := 1 - ‖chartAt ℂ b₀ q - chartAt ℂ b₀ b‖ / ρ₁)
      (by linarith) (by linarith)
    linarith
  have hbmem : b ∈ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ :=
    ⟨chartAt ℂ b₀ b, mem_ball_self hρ₁, (chartAt ℂ b₀).left_inv hb⟩
  have hqmem : q ∈ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ :=
    ⟨chartAt ℂ b₀ q, mem_ball_iff_norm.2 hqρ, (chartAt ℂ b₀).left_inv hq⟩
  refine combQS_pole_abs_le hπ hb hgb hrad (F := fun x ↦ gq x - gb x)
    (H := fun z ↦ wq z - wb z) ?_ ?_ (hwq.sub hwb) hδ ?_
  · intro x hx hxn
    exact combRS_mharmonicAt_sub (hgq.1 x hx fun h ↦ hxn (h ▸ hqmem))
      (hgb.1 x hx fun h ↦ hxn (h ▸ hbmem))
  · intro x hx
    simpa using (hgq.2.2.1 x hx).sub (hgb.2.2.1 x hx)
  · intro z hz1 hz2
    have hzc : z ≠ chartAt ℂ b₀ b := by
      intro h
      rw [h, sub_self, norm_zero] at hz1
      linarith
    have hzq : z ≠ chartAt ℂ b₀ q := by
      intro h
      rw [h] at hz1
      linarith
    have hzm : z ∈ closedBall (chartAt ℂ b₀ b) ρ₂ := mem_closedBall_iff_norm.2 hz2
    have e1 := hwb2 z hzm hzc
    have e2 := hwq2 z hzm hzq
    have key := combQS_pole_log_sub_bound hρ₁ hqρ hz1
    have e3 : gq ((chartAt ℂ b₀).symm z) - gb ((chartAt ℂ b₀).symm z) - (wq z - wb z) =
        Real.log ‖z - chartAt ℂ b₀ b‖ - Real.log ‖z - chartAt ℂ b₀ q‖ := by
      rw [e1, e2]
      ring
    show |gq ((chartAt ℂ b₀).symm z) - gb ((chartAt ℂ b₀).symm z) - (wq z - wb z)| ≤ _
    rw [e3]
    exact key

/-- **Mean of Green functions over finitely many poles in the disc.** Let `G q` be Green
functions of `S_R` for all poles `q ∈ S_R`, `g_b` a Green function with pole `b` in the chart
at `b₀`, `c = φ b`, `ρ₁ < ρ₂` good radii for `g_b` with factor `θ`, and `Z k` points of the
open disc `|z - c| < ρ₁`. If `|(1/n) Σ_k log |z - Z k| - log |z - c|| ≤ δ` for `|z - c| ≥ ρ₁`,
then `|(1/n) Σ_k G (φ⁻¹ (Z k)) - g_b| ≤ 2δ/(1 - θ)` on `S_R` outside the open coordinate
disc of radius `ρ₁`. -/
theorem combQS_pole_mean_points (hπ : combRS_CoverData π p) {R : ℝ} {b₀ b : S}
    (hb : b ∈ (chartAt ℂ b₀).source) {gb : S → ℝ} (hgb : combQX_IsGreenAt π R b gb)
    {ρ₁ ρ₂ θ : ℝ} (hrad : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ b) gb ρ₁ ρ₂ θ)
    {G : S → S → ℝ} (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q))
    {Z : ℕ → ℂ} (hZ : ∀ k, ‖Z k - chartAt ℂ b₀ b‖ < ρ₁) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ z : ℂ, ρ₁ ≤ ‖z - chartAt ℂ b₀ b‖ →
      |(∑ k ∈ Finset.range n, Real.log ‖z - Z k‖) / (n : ℝ) -
        Real.log ‖z - chartAt ℂ b₀ b‖| ≤ δ) :
    ∀ x ∈ combRS_sublevel π R, x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ →
      |(∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k)) x) / (n : ℝ) - gb x| ≤
        2 * δ / (1 - θ) := by
  obtain ⟨hρ₁, hρ₁₂, -, -, hD, -⟩ := id hrad
  have hZb : ∀ k, Z k ∈ closedBall (chartAt ℂ b₀ b) ρ₂ := fun k ↦
    mem_closedBall_iff_norm.2 ((hZ k).le.trans hρ₁₂.le)
  have hZt : ∀ k, Z k ∈ (chartAt ℂ b₀).target := fun k ↦ hD.1 (hZb k)
  have hqs : ∀ k, (chartAt ℂ b₀).symm (Z k) ∈ (chartAt ℂ b₀).source := fun k ↦
    (chartAt ℂ b₀).map_target (hZt k)
  have hqU : ∀ k, (chartAt ℂ b₀).symm (Z k) ∈ combRS_sublevel π R := fun k ↦
    hD.2 ⟨Z k, hZb k, rfl⟩
  have hqm : ∀ k, (chartAt ℂ b₀).symm (Z k) ∈
      (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ := fun k ↦
    ⟨Z k, mem_ball_iff_norm.2 (hZ k), rfl⟩
  have hbmem : b ∈ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ :=
    ⟨chartAt ℂ b₀ b, mem_ball_self hρ₁, (chartAt ℂ b₀).left_inv hb⟩
  obtain ⟨wb, hwb, hwb2⟩ := combQS_chart_regular hD hb hgb
  have hw : ∀ k : ℕ, ∃ w : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd w (closedBall (chartAt ℂ b₀ b) ρ₂) ∧
      ∀ z ∈ closedBall (chartAt ℂ b₀ b) ρ₂, z ≠ Z k →
        w z = G ((chartAt ℂ b₀).symm (Z k)) ((chartAt ℂ b₀).symm z) +
          Real.log ‖z - Z k‖ := by
    intro k
    obtain ⟨w, hw1, hw2⟩ := combQS_chart_regular hD (hqs k) (hG _ (hqU k))
    rw [(chartAt ℂ b₀).right_inv (hZt k)] at hw2
    exact ⟨w, hw1, hw2⟩
  choose w hw1 hw2 using hw
  refine combQS_pole_abs_le hπ hb hgb hrad
    (F := fun y ↦ (∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k)) y) / (n : ℝ) - gb y)
    (H := fun z ↦ (∑ k ∈ Finset.range n, w k z) / (n : ℝ) - wb z) ?_ ?_ ?_ hδ ?_
  · intro x hx hxn
    have h1 : combRS_MHarmonicAt
        (fun y ↦ ∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k)) y) x :=
      combQS_pole_mharmonicAt_sum _ fun k _ ↦
        (hG _ (hqU k)).1 x hx fun h ↦ hxn (h ▸ hqm k)
    have h2 := combRS_mharmonicAt_sub (combRS_mharmonicAt_const_mul (n : ℝ)⁻¹ h1)
      (hgb.1 x hx fun h ↦ hxn (h ▸ hbmem))
    refine (combRS_mharmonicAt_congr (Eventually.of_forall fun y ↦ ?_)).1 h2
    simp [div_eq_inv_mul]
  · intro x hx
    have h1 : Tendsto (fun y ↦ ∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k)) y)
        (𝓝[combRS_sublevel π R] x) (𝓝 (∑ _k ∈ Finset.range n, (0 : ℝ))) :=
      tendsto_finsetSum _ fun k _ ↦ (hG _ (hqU k)).2.2.1 x hx
    simpa using (h1.div_const (n : ℝ)).sub (hgb.2.2.1 x hx)
  · intro z hz
    have h1 : InnerProductSpace.HarmonicAt (fun y ↦ ∑ k ∈ Finset.range n, w k y) z :=
      combQS_pole_harmonicAt_sum _ fun k _ ↦ hw1 k z hz
    have h2 := (h1.const_smul (c := (n : ℝ)⁻¹)).sub (hwb z hz)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y ↦ ?_)).1 h2
    simp [div_eq_inv_mul]
  · intro z hz1 hz2
    have hzm : z ∈ closedBall (chartAt ℂ b₀ b) ρ₂ := mem_closedBall_iff_norm.2 hz2
    have hzc : z ≠ chartAt ℂ b₀ b := by
      intro h
      rw [h, sub_self, norm_zero] at hz1
      linarith
    have hzk : ∀ k, z ≠ Z k := by
      intro k h
      have := hZ k
      rw [← h] at this
      linarith
    have e1 := hwb2 z hzm hzc
    have e2 : ∑ k ∈ Finset.range n, w k z =
        ∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k)) ((chartAt ℂ b₀).symm z) +
          ∑ k ∈ Finset.range n, Real.log ‖z - Z k‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hw2 k z hzm (hzk k)
    have key := hbd z hz1
    have e3 : (∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k))
          ((chartAt ℂ b₀).symm z)) / (n : ℝ) - gb ((chartAt ℂ b₀).symm z) -
          ((∑ k ∈ Finset.range n, w k z) / (n : ℝ) - wb z) =
        -((∑ k ∈ Finset.range n, Real.log ‖z - Z k‖) / (n : ℝ) -
          Real.log ‖z - chartAt ℂ b₀ b‖) := by
      rw [e1, e2]
      ring
    show |(∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm (Z k))
      ((chartAt ℂ b₀).symm z)) / (n : ℝ) - gb ((chartAt ℂ b₀).symm z) -
      ((∑ k ∈ Finset.range n, w k z) / (n : ℝ) - wb z)| ≤ δ
    rw [e3, abs_neg]
    exact key

/-- **Discrete mean value property in the pole.** Let `G q` be Green functions of `S_R` for
all poles `q ∈ S_R`, `g_b` a Green function with pole `b` in the domain of the chart at `b₀`,
`ρ₁ < ρ₂` good radii for `g_b` with factor `θ`, `0 < ρ < ρ₁` and `n ≥ 1`. For the `n` poles
`q_k = φ⁻¹(φ b + ρ e^{2πik/n})`, on `S_R` outside the open coordinate disc of radius `ρ₁`,
`|(1/n) Σ_k G q_k - g_b| ≤ 2 (-log (1 - (ρ/ρ₁)ⁿ)) / (1 - θ)`. -/
theorem combQS_pole_mean (hπ : combRS_CoverData π p) {R : ℝ} {b₀ b : S}
    (hb : b ∈ (chartAt ℂ b₀).source) {gb : S → ℝ} (hgb : combQX_IsGreenAt π R b gb)
    {ρ₁ ρ₂ θ : ℝ} (hrad : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ b) gb ρ₁ ρ₂ θ)
    {G : S → S → ℝ} (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ combRS_sublevel π R, x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ →
      |(∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm
          (circleMap (chartAt ℂ b₀ b) ρ (2 * Real.pi * (k : ℝ) / (n : ℝ)))) x) / (n : ℝ) -
        gb x| ≤ 2 * (-Real.log (1 - (ρ / ρ₁) ^ n)) / (1 - θ) := by
  have hρ₁pos : 0 < ρ₁ := hrad.1
  have hδ : 0 ≤ -Real.log (1 - (ρ / ρ₁) ^ n) := by
    have ht0 : 0 ≤ (ρ / ρ₁) ^ n := by positivity
    have ht1 : (ρ / ρ₁) ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hρ₁pos).2 hρ₁.le)
    have := Real.log_nonpos (x := 1 - (ρ / ρ₁) ^ n) (by linarith) (by linarith)
    linarith
  exact combQS_pole_mean_points hπ hb hgb hrad hG
    (Z := fun k ↦ circleMap (chartAt ℂ b₀ b) ρ (2 * Real.pi * (k : ℝ) / (n : ℝ)))
    (fun k ↦ by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ]
      exact hρ₁) hδ
    (fun z hz ↦ combQS_plane_roots_mean_bound hn hρ hρ₁ hz)

/-- **Moving the pole inside a chart: closeness.** Let `G q` be Green functions of `S_R` for
all poles `q ∈ S_R`, `a ∈ S_R`, `φ = chartAt ℂ b₀`, and `ρ₁ < ρ₂` good radii about `z` for the
Green function with pole `φ⁻¹ z`, such that `a` is not in the image of the open disc
`|y - z| < ρ₁`. Then `|G (φ⁻¹ y) a - G (φ⁻¹ z) a| ≤ 2 (-log (1 - |y - z|/ρ₁)) / (1 - θ)` for
`|y - z| < ρ₁`. -/
theorem combQS_pole_chart_close (hπ : combRS_CoverData π p) {R : ℝ} {G : S → S → ℝ}
    (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q)) {a : S}
    (ha : a ∈ combRS_sublevel π R) {b₀ : S} {z : ℂ} {ρ₁ ρ₂ θ : ℝ}
    (hrad : combQS_GoodRadii π R b₀ z (G ((chartAt ℂ b₀).symm z)) ρ₁ ρ₂ θ)
    (hne : ∀ y ∈ ball z ρ₁, (chartAt ℂ b₀).symm y ≠ a) :
    ∀ y ∈ ball z ρ₁, |G ((chartAt ℂ b₀).symm y) a - G ((chartAt ℂ b₀).symm z) a| ≤
      2 * (-Real.log (1 - ‖y - z‖ / ρ₁)) / (1 - θ) := by
  obtain ⟨hρ₁, hρ₁₂, -, -, hD, -⟩ := id hrad
  have hzb : z ∈ closedBall z ρ₂ := mem_closedBall_self (hρ₁.le.trans hρ₁₂.le)
  have hzt : z ∈ (chartAt ℂ b₀).target := hD.1 hzb
  have hφz : chartAt ℂ b₀ ((chartAt ℂ b₀).symm z) = z := (chartAt ℂ b₀).right_inv hzt
  have hbs : (chartAt ℂ b₀).symm z ∈ (chartAt ℂ b₀).source :=
    (chartAt ℂ b₀).map_target hzt
  have hbU : (chartAt ℂ b₀).symm z ∈ combRS_sublevel π R := hD.2 ⟨z, hzb, rfl⟩
  have hrad2 : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ ((chartAt ℂ b₀).symm z))
      (G ((chartAt ℂ b₀).symm z)) ρ₁ ρ₂ θ := by
    rw [hφz]
    exact hrad
  intro y hy
  have hyb : y ∈ closedBall z ρ₂ := ball_subset_closedBall (ball_subset_ball hρ₁₂.le hy)
  have hyt : y ∈ (chartAt ℂ b₀).target := hD.1 hyb
  have hφy : chartAt ℂ b₀ ((chartAt ℂ b₀).symm y) = y := (chartAt ℂ b₀).right_inv hyt
  have hqU : (chartAt ℂ b₀).symm y ∈ combRS_sublevel π R := hD.2 ⟨y, hyb, rfl⟩
  have key := combQS_pole_close hπ hbs (hG _ hbU) hrad2 ((chartAt ℂ b₀).map_target hyt)
    (by rw [hφy, hφz]; exact mem_ball_iff_norm.1 hy) (hG _ hqU) a ha
    (by
      rintro ⟨v, hv, hva⟩
      rw [hφz] at hv
      exact hne v hv hva)
  rw [hφy, hφz] at key
  exact key

/-- **Moving the pole inside a chart: discrete mean value property.** In the situation of
`combQS_pole_chart_close`, for `0 < ρ < ρ₁` and `n ≥ 1` the mean of `G (φ⁻¹ y) a` over the
`n` points `y = z + ρ e^{2πik/n}` differs from `G (φ⁻¹ z) a` by at most
`2 (-log (1 - (ρ/ρ₁)ⁿ)) / (1 - θ)`. -/
theorem combQS_pole_chart_mean (hπ : combRS_CoverData π p) {R : ℝ} {G : S → S → ℝ}
    (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q)) {a : S}
    (ha : a ∈ combRS_sublevel π R) {b₀ : S} {z : ℂ} {ρ₁ ρ₂ θ : ℝ}
    (hrad : combQS_GoodRadii π R b₀ z (G ((chartAt ℂ b₀).symm z)) ρ₁ ρ₂ θ)
    (hne : ∀ y ∈ ball z ρ₁, (chartAt ℂ b₀).symm y ≠ a) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁)
    {n : ℕ} (hn : 0 < n) :
    |(∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm
        (circleMap z ρ (2 * Real.pi * (k : ℝ) / (n : ℝ)))) a) / (n : ℝ) -
      G ((chartAt ℂ b₀).symm z) a| ≤ 2 * (-Real.log (1 - (ρ / ρ₁) ^ n)) / (1 - θ) := by
  obtain ⟨hρ₁pos, hρ₁₂, -, -, hD, -⟩ := id hrad
  have hzb : z ∈ closedBall z ρ₂ := mem_closedBall_self (hρ₁pos.le.trans hρ₁₂.le)
  have hzt : z ∈ (chartAt ℂ b₀).target := hD.1 hzb
  have hφz : chartAt ℂ b₀ ((chartAt ℂ b₀).symm z) = z := (chartAt ℂ b₀).right_inv hzt
  have hbs : (chartAt ℂ b₀).symm z ∈ (chartAt ℂ b₀).source :=
    (chartAt ℂ b₀).map_target hzt
  have hbU : (chartAt ℂ b₀).symm z ∈ combRS_sublevel π R := hD.2 ⟨z, hzb, rfl⟩
  have hrad2 : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ ((chartAt ℂ b₀).symm z))
      (G ((chartAt ℂ b₀).symm z)) ρ₁ ρ₂ θ := by
    rw [hφz]
    exact hrad
  have key := combQS_pole_mean hπ hbs (hG _ hbU) hrad2 hG hρ hρ₁ hn a ha
    (by
      rintro ⟨v, hv, hva⟩
      rw [hφz] at hv
      exact hne v hv hva)
  rw [hφz] at key
  exact key

/-- **Moving the pole inside a chart: continuity.** In the situation of
`combQS_pole_chart_close`, `y ↦ G (φ⁻¹ y) a` is continuous at `z`. -/
theorem combQS_pole_chart_continuousAt (hπ : combRS_CoverData π p) {R : ℝ} {G : S → S → ℝ}
    (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q)) {a : S}
    (ha : a ∈ combRS_sublevel π R) {b₀ : S} {z : ℂ} {ρ₁ ρ₂ θ : ℝ}
    (hrad : combQS_GoodRadii π R b₀ z (G ((chartAt ℂ b₀).symm z)) ρ₁ ρ₂ θ)
    (hne : ∀ y ∈ ball z ρ₁, (chartAt ℂ b₀).symm y ≠ a) :
    ContinuousAt (fun y ↦ G ((chartAt ℂ b₀).symm y) a) z := by
  have hρ₁ : 0 < ρ₁ := hrad.1
  have hlim : Tendsto (fun y : ℂ ↦ 2 * (-Real.log (1 - ‖y - z‖ / ρ₁)) / (1 - θ)) (𝓝 z)
      (𝓝 0) := by
    have h1 : ContinuousAt (fun y : ℂ ↦ 1 - ‖y - z‖ / ρ₁) z := by fun_prop
    have h2 : ContinuousAt (fun y : ℂ ↦ Real.log (1 - ‖y - z‖ / ρ₁)) z :=
      h1.log (by simp)
    have h3 : ContinuousAt (fun y : ℂ ↦ 2 * (-Real.log (1 - ‖y - z‖ / ρ₁)) / (1 - θ)) z :=
      ((continuousAt_const.mul h2.neg).div_const _)
    simpa using h3.tendsto
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun y ↦ dist_nonneg) ?_ hlim
  filter_upwards [ball_mem_nhds z hρ₁] with y hy
  rw [Real.dist_eq]
  exact combQS_pole_chart_close hπ hG ha hrad hne y hy

/-- **Moving the pole inside a chart: mean value property.** In the situation of
`combQS_pole_chart_close`, if `f y = G (φ⁻¹ y) a` is continuous on the circle `|y - z| = ρ`,
`0 < ρ < ρ₁`, then its average over this circle is `f z` (limit `n → ∞` of
`combQS_pole_chart_mean` against the Riemann sums of `combQS_plane_riemann`). -/
theorem combQS_pole_chart_circleAverage (hπ : combRS_CoverData π p) {R : ℝ} {G : S → S → ℝ}
    (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q)) {a : S}
    (ha : a ∈ combRS_sublevel π R) {b₀ : S} {z : ℂ} {ρ₁ ρ₂ θ : ℝ}
    (hrad : combQS_GoodRadii π R b₀ z (G ((chartAt ℂ b₀).symm z)) ρ₁ ρ₂ θ)
    (hne : ∀ y ∈ ball z ρ₁, (chartAt ℂ b₀).symm y ≠ a) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁)
    (hf : ContinuousOn (fun y ↦ G ((chartAt ℂ b₀).symm y) a) (sphere z ρ)) :
    Real.circleAverage (fun y ↦ G ((chartAt ℂ b₀).symm y) a) z ρ =
      G ((chartAt ℂ b₀).symm z) a := by
  have hρ₁pos : 0 < ρ₁ := hrad.1
  have hR := combQS_plane_riemann hρ hf
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (-Real.log (1 - (ρ / ρ₁) ^ n)) / (1 - θ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (ρ / ρ₁) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hρ₁pos).2 hρ₁)
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 - (ρ / ρ₁) ^ n)) atTop
        (𝓝 (Real.log (1 - 0))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.sub h1)
    have h3 := ((h2.neg.const_mul 2).div_const (1 - θ))
    simpa using h3
  have hS : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, G ((chartAt ℂ b₀).symm
      (circleMap z ρ (2 * Real.pi * (k : ℝ) / (n : ℝ)))) a) / (n : ℝ)) atTop
      (𝓝 (G ((chartAt ℂ b₀).symm z) a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ dist_nonneg) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.dist_eq]
    exact combQS_pole_chart_mean hπ hG ha hrad hne hρ hρ₁ hn
  exact tendsto_nhds_unique hR hS

/-- **The Green function is harmonic in its pole.** If `G q` is a Green function of `S_R` with
pole `q` for every `q ∈ S_R` and `a ∈ S_R`, then `q ↦ G q a` (the value at `a` of the Green
function with pole `q`) is harmonic at every point `b ≠ a` of `S_R`. -/
theorem combQS_pole_harmonic (hπ : combRS_CoverData π p) {R : ℝ} {G : S → S → ℝ}
    (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q)) {a : S}
    (ha : a ∈ combRS_sublevel π R) :
    ∀ b ∈ combRS_sublevel π R, b ≠ a → combRS_MHarmonicAt (fun q ↦ G q a) b := by
  intro b hb hba
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  have hbt : chartAt ℂ b b ∈ (chartAt ℂ b).target := mem_chart_target ℂ b
  have hbb : (chartAt ℂ b).symm (chartAt ℂ b b) = b :=
    (chartAt ℂ b).left_inv (mem_chart_source ℂ b)
  have hc : ContinuousAt (chartAt ℂ b).symm (chartAt ℂ b b) :=
    (chartAt ℂ b).continuousAt_symm hbt
  have hnh : ∀ᶠ z in 𝓝 (chartAt ℂ b b), z ∈ (chartAt ℂ b).target ∧
      (chartAt ℂ b).symm z ∈ combRS_sublevel π R ∧ (chartAt ℂ b).symm z ≠ a := by
    have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ b b), (chartAt ℂ b).symm z ∈ combRS_sublevel π R :=
      hc.eventually_mem (hSo.mem_nhds (by rw [hbb]; exact hb))
    have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ b b), (chartAt ℂ b).symm z ≠ a :=
      hc.eventually_ne (by rw [hbb]; exact hba)
    filter_upwards [(chartAt ℂ b).open_target.mem_nhds hbt, h1, h2] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  obtain ⟨η, hη, hV⟩ := Metric.eventually_nhds_iff_ball.1 hnh
  have hNo : IsOpen ((chartAt ℂ b).symm '' ball (chartAt ℂ b b) η) :=
    (chartAt ℂ b).isOpen_image_symm_of_subset_target isOpen_ball fun y hy ↦ (hV y hy).1
  have hA : ∀ z ∈ ball (chartAt ℂ b b) η, ∃ ρ₁ ρ₂ θ : ℝ,
      combQS_GoodRadii π R b z (G ((chartAt ℂ b).symm z)) ρ₁ ρ₂ θ ∧
      closedBall z ρ₂ ⊆ ball (chartAt ℂ b b) η := by
    intro z hz
    obtain ⟨hzt, hzU, -⟩ := hV z hz
    have hφz : chartAt ℂ b ((chartAt ℂ b).symm z) = z := (chartAt ℂ b).right_inv hzt
    obtain ⟨ρ₁, ρ₂, θ, hrad, hsub⟩ := combQS_cmp_goodRadii_exists hπ
      ((chartAt ℂ b).map_target hzt) hzU (hG _ hzU) (hNo.mem_nhds ⟨z, hz, rfl⟩)
    rw [hφz] at hrad hsub
    refine ⟨ρ₁, ρ₂, θ, hrad, fun y hy ↦ ?_⟩
    obtain ⟨v, hv, hvy⟩ := hsub ⟨y, hy, rfl⟩
    have hyt : y ∈ (chartAt ℂ b).target := hrad.2.2.2.2.1.1 hy
    have hvy2 : v = y := (chartAt ℂ b).symm.injOn (hV v hv).1 hyt hvy
    rw [← hvy2]
    exact hv
  have hcont : ∀ z ∈ ball (chartAt ℂ b b) η,
      ContinuousAt (fun y ↦ G ((chartAt ℂ b).symm y) a) z := by
    intro z hz
    obtain ⟨ρ₁, ρ₂, θ, hrad, hsub⟩ := hA z hz
    exact combQS_pole_chart_continuousAt hπ hG ha hrad fun y hy ↦
      (hV y (hsub (ball_subset_closedBall (ball_subset_ball hrad.2.1.le hy)))).2.2
  have hH : InnerProductSpace.HarmonicOnNhd (fun y ↦ G ((chartAt ℂ b).symm y) a)
      (ball (chartAt ℂ b b) η) := by
    refine combQS_plane_harmonic_of_mean isOpen_ball
      (fun z hz ↦ (hcont z hz).continuousWithinAt) fun z hz ↦ ?_
    obtain ⟨ρ₁, ρ₂, θ, hrad, hsub⟩ := hA z hz
    refine ⟨ρ₁, hrad.1, fun r hr hrρ ↦ ?_⟩
    refine combQS_pole_chart_circleAverage hπ hG ha hrad (fun y hy ↦
      (hV y (hsub (ball_subset_closedBall (ball_subset_ball hrad.2.1.le hy)))).2.2)
      hr hrρ fun y hy ↦ ?_
    have hyb : y ∈ closedBall z ρ₂ :=
      closedBall_subset_closedBall (hrρ.le.trans hrad.2.1.le) (sphere_subset_closedBall hy)
    exact (hcont y (hsub hyb)).continuousWithinAt
  exact hH _ (mem_ball_self hη)

end

end Ising3D
