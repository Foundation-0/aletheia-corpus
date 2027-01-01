import Ising.Shared.Foundations.Prelude

/-!
# Proposition 9.3, Stage J (part 1): plane complex analysis helpers

General facts used by the plane form of Lemma 9.2 (`ArtAlgSchwarz.lean`):

* `artAlgJ_norm_multiset_prod_le`: a product of factors of norm at most `M` has norm at most
  `M ^ card`.
* `artAlgJ_removable`, `artAlgJ_removable_order`: a function differentiable and bounded on a
  punctured neighbourhood of `u` agrees there with a function analytic at `u`; hence it is
  meromorphic at `u` with nonnegative order.
* `artAlgJ_order_ge`: the bound `‖f z‖ ≤ B ‖z‖^τ` on a punctured neighbourhood of `0` gives
  order at least `τ` at `0`.
* `artAlgJ_extend`: the analytic extension of a bounded function across the centre of a disc.
* `artAlgJ_jensen_mono`: Jensen's formula at two radii `ε ≤ R` for a function with
  nonnegative divisor: `avg_ε log ‖f‖ + ord₀ f · log (R/ε) ≤ avg_R log ‖f‖`.
* `artAlgJ_jensen_lower`: Jensen's formula for `f = z^τ g` analytic on a closed disc:
  `τ log r + log ‖g(0)‖ ≤ avg_r log ‖f‖`.
* `artAlgJ_circleAverage_log_nonpos`, `artAlgJ_sum_log_le`: averages and sums of `log ‖·‖`
  for functions of norm at most `1`.
-/

noncomputable section

open Filter Topology Metric

namespace Ising3D

/-- A product over a multiset of factors of norm at most `M ≥ 0` has norm at most
`M ^ card`. -/
theorem artAlgJ_norm_multiset_prod_le (s : Multiset ℂ) (h : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y ∈ s, ‖h y‖ ≤ M) : ‖(s.map h).prod‖ ≤ M ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _) hM

/-- **Removable singularities.** A function that is differentiable and bounded on a punctured
neighbourhood of `u` agrees on a punctured neighbourhood of `u` with a function analytic at
`u`. -/
theorem artAlgJ_removable {f : ℂ → ℂ} {u : ℂ} {B : ℝ}
    (hd : ∀ᶠ z in 𝓝[≠] u, DifferentiableAt ℂ f z) (hb : ∀ᶠ z in 𝓝[≠] u, ‖f z‖ ≤ B) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g u ∧ f =ᶠ[𝓝[≠] u] g := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hd.and hb))
  have hs : ball u r ∈ 𝓝 u := ball_mem_nhds u hr
  have hdiff : DifferentiableOn ℂ f (ball u r \ {u}) := fun z hz ↦
    (hP hz.1 hz.2).1.differentiableWithinAt
  have hbdd : BddAbove (norm ∘ f '' (ball u r \ {u})) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hP hz.1 hz.2).2
  refine ⟨Function.update f u (limUnder (𝓝[≠] u) f),
    (Complex.differentiableOn_update_limUnder_of_bddAbove hs hdiff hbdd).analyticAt hs, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.update_of_ne hz]

/-- A function that is differentiable and bounded on a punctured neighbourhood of `u` is
meromorphic at `u` with nonnegative order. -/
theorem artAlgJ_removable_order {f : ℂ → ℂ} {u : ℂ} {B : ℝ}
    (hd : ∀ᶠ z in 𝓝[≠] u, DifferentiableAt ℂ f z) (hb : ∀ᶠ z in 𝓝[≠] u, ‖f z‖ ≤ B) :
    MeromorphicAt f u ∧ 0 ≤ meromorphicOrderAt f u := by
  obtain ⟨g, hg, hfg⟩ := artAlgJ_removable hd hb
  have hf : MeromorphicAt f u := hg.meromorphicAt.congr hfg.symm
  exact ⟨hf, hf.meromorphicOrderAt_nonneg_iff.2 ⟨g, hg, hfg⟩⟩

/-- **Order from growth.** If `f` is differentiable on a punctured neighbourhood of `0` and
`‖f z‖ ≤ B ‖z‖^τ` there, then `f` is meromorphic at `0` with order at least `τ`. -/
theorem artAlgJ_order_ge {f : ℂ → ℂ} {τ : ℕ} {B : ℝ}
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z)
    (hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ B * ‖z‖ ^ τ) :
    MeromorphicAt f 0 ∧ (τ : WithTop ℤ) ≤ meromorphicOrderAt f 0 := by
  set k : ℂ → ℂ := fun z ↦ f z / z ^ τ with hk
  have hkd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ k z := by
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hz0
    exact hz.div (differentiableAt_id.pow τ) (pow_ne_zero τ hz0)
  have hkb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖k z‖ ≤ B := by
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hz0
    have hpos : 0 < ‖z‖ ^ τ := pow_pos (norm_pos_iff.2 hz0) τ
    rw [hk, norm_div, norm_pow, div_le_iff₀ hpos]
    exact hz
  obtain ⟨hkm, hko⟩ := artAlgJ_removable_order hkd hkb
  have hfk : f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ (z - 0) ^ τ * k z := by
    filter_upwards [self_mem_nhdsWithin] with z hz0
    rw [sub_zero, hk, mul_div_cancel₀ _ (pow_ne_zero τ hz0)]
  have hpm : MeromorphicAt (fun z : ℂ ↦ (z - 0) ^ τ) 0 := by fun_prop
  have hm : MeromorphicAt f 0 := (hpm.fun_mul hkm).congr hfk.symm
  refine ⟨hm, ?_⟩
  rw [meromorphicOrderAt_congr hfk, fun_meromorphicOrderAt_mul hpm hkm,
    fun_meromorphicOrderAt_pow_id_sub_const]
  exact le_add_of_nonneg_right hko

/-- At a point where `f` is continuous, a bound on a punctured neighbourhood also holds at the
point. -/
theorem artAlgJ_norm_le_of_nhdsNE {f : ℂ → ℂ} {c : ℂ} {B : ℝ} (hf : ContinuousAt f c)
    (hb : ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ B) : ‖f c‖ ≤ B :=
  le_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds).norm hb

/-- **Analytic extension across the centre.** If `f` is analytic and bounded by `B` at the points
of `ball c ρ` other than `c`, then changing the value at `c` gives a function analytic on
`ball c ρ` and bounded by `B` there. -/
theorem artAlgJ_extend {f : ℂ → ℂ} {c : ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (hf : ∀ z ∈ ball c ρ, z ≠ c → AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball c ρ, z ≠ c → ‖f z‖ ≤ B) :
    ∃ f' : ℂ → ℂ, AnalyticOnNhd ℂ f' (ball c ρ) ∧ (∀ z, z ≠ c → f' z = f z) ∧
      ∀ z ∈ ball c ρ, ‖f' z‖ ≤ B := by
  have hev : ∀ᶠ z in 𝓝[≠] c, z ∈ ball c ρ := nhdsWithin_le_nhds (ball_mem_nhds c hρ)
  have hbB : ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ B := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzc
    exact hb z hz hzc
  obtain ⟨g, hg, hfg⟩ := artAlgJ_removable (B := B)
    (by
      filter_upwards [hev, self_mem_nhdsWithin] with z hz hzc
      exact (hf z hz hzc).differentiableAt) hbB
  set f' := Function.update f c (g c) with hf'
  have hf'g : f' =ᶠ[𝓝 c] g := by
    filter_upwards [eventually_nhdsWithin_iff.1 hfg] with z hz
    by_cases hzc : z = c
    · subst hzc
      simp [hf']
    · rw [hf', Function.update_of_ne hzc]
      exact hz hzc
  have hgB : ‖g c‖ ≤ B := by
    refine artAlgJ_norm_le_of_nhdsNE hg.continuousAt ?_
    filter_upwards [hfg, hbB] with z h₁ h₂
    rwa [← h₁]
  refine ⟨f', fun z hz ↦ ?_, fun z hzc ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hzc : z = c
    · subst hzc
      exact hg.congr hf'g.symm
    · have : f =ᶠ[𝓝 z] f' := by
        filter_upwards [eventually_ne_nhds hzc] with w hw
        rw [hf', Function.update_of_ne hw]
      exact (hf z hz hzc).congr this
  · rw [hf', Function.update_of_ne hzc]
  · by_cases hzc : z = c
    · subst hzc
      simpa [hf'] using hgB
    · rw [hf', Function.update_of_ne hzc]
      exact hb z hz hzc

/-- A divisor of a function with nonnegative order at every point of `U` is nonnegative. -/
theorem artAlgJ_divisor_nonneg {f : ℂ → ℂ} {U : Set ℂ}
    (hord : ∀ u ∈ U, 0 ≤ meromorphicOrderAt f u) (u : ℂ) :
    0 ≤ MeromorphicOn.divisor f U u := by
  rw [MeromorphicOn.divisor_def]
  split_ifs with h
  · exact WithTop.untop₀_nonneg.2 (hord u h.2)
  · exact le_rfl

/-- **Jensen's formula at two radii.** If `f` is meromorphic on `closedBall 0 R` with
nonnegative order at every point and `0 < ε ≤ R`, then
`avg_ε log ‖f‖ + d₀ log (R/ε) ≤ avg_R log ‖f‖`, where `d₀` is the divisor of `f` at `0`. -/
theorem artAlgJ_jensen_mono {f : ℂ → ℂ} {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hf : MeromorphicOn f (closedBall 0 R))
    (hord : ∀ u ∈ closedBall (0 : ℂ) R, 0 ≤ meromorphicOrderAt f u) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 ε +
        (MeromorphicOn.divisor f (closedBall 0 R) 0 : ℝ) * Real.log (R / ε) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
  have hR : 0 < R := hε.trans_le hεR
  have hsub : closedBall (0 : ℂ) ε ⊆ closedBall 0 R := closedBall_subset_closedBall hεR
  have hfε : MeromorphicOn f (closedBall 0 ε) := hf.mono_set hsub
  have JR := MeromorphicOn.circleAverage_log_norm hR.ne' (by rwa [abs_of_pos hR])
  have Jε := MeromorphicOn.circleAverage_log_norm hε.ne' (by rwa [abs_of_pos hε])
  rw [abs_of_pos hR] at JR
  rw [abs_of_pos hε] at Jε
  rw [JR, Jε]
  set DR := MeromorphicOn.divisor f (closedBall 0 R) with hDR
  set Dε := MeromorphicOn.divisor f (closedBall 0 ε) with hDε
  have h0 : Dε 0 = DR 0 := by
    rw [hDε, hDR, MeromorphicOn.divisor_apply hfε (mem_closedBall_self hε.le),
      MeromorphicOn.divisor_apply hf (mem_closedBall_self hR.le)]
  have hDRnn : ∀ u, 0 ≤ DR u := artAlgJ_divisor_nonneg hord
  have hle : ∑ᶠ u, (Dε u : ℝ) * Real.log (ε * ‖(0 : ℂ) - u‖⁻¹) ≤
      ∑ᶠ u, (DR u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_le_finsum ((Dε.finiteSupport (isCompact_closedBall 0 ε)).subset ?_)
      ((DR.finiteSupport (isCompact_closedBall 0 R)).subset ?_) fun u ↦ ?_
    · intro u hu
      by_contra h
      simp [Function.notMem_support.1 h] at hu
    · intro u hu
      by_contra h
      simp [Function.notMem_support.1 h] at hu
    · by_cases hu0 : u = 0
      · simp [hu0]
      have hu : 0 < ‖u‖ := norm_pos_iff.2 hu0
      rw [zero_sub, norm_neg]
      by_cases huε : u ∈ closedBall (0 : ℂ) ε
      · have hD : Dε u = DR u := by
          rw [hDε, hDR, MeromorphicOn.divisor_apply hfε huε,
            MeromorphicOn.divisor_apply hf (hsub huε)]
        rw [hD]
        refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hDRnn u)
        exact Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_right hεR (inv_nonneg.2 hu.le))
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huε]
        simp only [Int.cast_zero, zero_mul]
        by_cases huR : u ∈ closedBall (0 : ℂ) R
        · refine mul_nonneg (by exact_mod_cast hDRnn u) (Real.log_nonneg ?_)
          rw [mem_closedBall, dist_zero_right] at huR
          rw [← div_eq_mul_inv, one_le_div hu]
          exact huR
        · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huR]
          simp
  rw [h0, Real.log_div hR.ne' hε.ne', mul_sub]
  linarith

/-- **Jensen's lower bound.** If `f` is analytic on `closedBall 0 r` and `f z = z^τ g(z)` near
`0` with `g` analytic at `0` and `g(0) ≠ 0`, then `τ log r + log ‖g(0)‖ ≤ avg_r log ‖f‖`. -/
theorem artAlgJ_jensen_lower {f g : ℂ → ℂ} {r : ℝ} {τ : ℕ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0)
    (hfg : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ τ * g z) :
    (τ : ℝ) * Real.log r + Real.log ‖g 0‖ ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r := by
  have hfm : MeromorphicOn f (closedBall 0 |r|) := by
    rw [abs_of_pos hr]
    exact hf.meromorphicOn
  rw [MeromorphicOn.circleAverage_log_norm hr.ne' hfm, abs_of_pos hr]
  have hfg' : f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ (z - 0) ^ (τ : ℤ) • g z := by
    filter_upwards [nhdsWithin_le_nhds hfg] with z hz
    rw [hz, sub_zero, zpow_natCast, smul_eq_mul]
  have htc : meromorphicTrailingCoeffAt f 0 = g 0 :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0 hfg'
  have hord : meromorphicOrderAt f 0 = ((τ : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff (hf 0 (mem_closedBall_self hr.le)).meromorphicAt).2
      ⟨g, hg, hg0, hfg'⟩
  have hD0 : MeromorphicOn.divisor f (closedBall 0 r) 0 = τ := by
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn (mem_closedBall_self hr.le), hord]
    rfl
  have hDnn : ∀ u, 0 ≤ MeromorphicOn.divisor f (closedBall 0 r) u :=
    artAlgJ_divisor_nonneg fun u hu ↦ (hf u hu).meromorphicOrderAt_nonneg
  have hS : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    have hu : 0 < ‖u‖ := norm_pos_iff.2 hu0
    rw [zero_sub, norm_neg]
    by_cases hur : u ∈ closedBall (0 : ℂ) r
    · refine mul_nonneg (by exact_mod_cast hDnn u) (Real.log_nonneg ?_)
      rw [mem_closedBall, dist_zero_right] at hur
      rw [← div_eq_mul_inv, one_le_div hu]
      exact hur
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur]
      simp
  rw [htc, hD0]
  push_cast
  linarith

/-- The circle average of a function that is nonpositive on the circle is nonpositive. -/
theorem artAlgJ_circleAverage_nonpos {f : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (h : ∀ x ∈ sphere c |R|, f x ≤ 0) : Real.circleAverage f c R ≤ 0 := by
  have := Real.circleAverage_nonneg_of_nonneg (f := (-1 : ℝ) • f) (c := c) (R := R)
    (fun x hx ↦ by simpa using h x hx)
  rw [Real.circleAverage_smul] at this
  simpa using this

/-- If `‖f‖ ≤ 1` on the circle outside a discrete set, the circle average of `log ‖f‖` is
nonpositive. -/
theorem artAlgJ_circleAverage_log_nonpos {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : R ≠ 0)
    (h : ∀ᶠ z in codiscreteWithin (sphere c |R|), ‖f z‖ ≤ 1) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R ≤ 0 := by
  rw [Real.circleAverage_congr_codiscreteWithin (f₂ := fun z ↦ min (Real.log ‖f z‖) 0) ?_ hR]
  · exact artAlgJ_circleAverage_nonpos fun x _ ↦ min_le_right _ _
  · filter_upwards [h] with z hz
    exact (min_eq_left (Real.log_nonpos (norm_nonneg _) hz)).symm

/-- The complement of a set without accumulation points is codiscrete within every set. -/
theorem artAlgJ_compl_mem_codiscreteWithin {S U : Set ℂ}
    (hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S) : Sᶜ ∈ codiscreteWithin U := by
  rw [mem_codiscreteWithin]
  intro x _
  rw [disjoint_principal_right]
  filter_upwards [hS x] with w hw
  exact fun h ↦ h.2 hw

/-- For factors of norm at most `1`, the sum of the `log ‖xᵢ‖` is at most `log ‖Π xᵢ‖` (with
`log 0 = 0`, a vanishing factor makes the right side `0`). -/
theorem artAlgJ_sum_log_le {ι : Type*} (s : Finset ι) (x : ι → ℂ)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    ∑ i ∈ s, Real.log ‖x i‖ ≤ Real.log ‖∏ i ∈ s, x i‖ := by
  by_cases h : ∀ i ∈ s, x i ≠ 0
  · rw [norm_prod, Real.log_prod fun i hi ↦ norm_ne_zero_iff.2 (h i hi)]
  · push Not at h
    obtain ⟨j, hj, hj0⟩ := h
    rw [Finset.prod_eq_zero hj hj0, norm_zero, Real.log_zero]
    exact Finset.sum_nonpos fun i hi ↦ Real.log_nonpos (norm_nonneg _) (hx i hi)

/-- `log ‖w / M‖ = log (‖w‖ / M)` for real `M > 0`. -/
theorem artAlgJ_log_norm_div {M : ℝ} (hM : 0 < M) (w : ℂ) :
    Real.log ‖w / (M : ℂ)‖ = Real.log (‖w‖ / M) := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le]

end Ising3D
