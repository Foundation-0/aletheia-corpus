import AbelianVarieties.ThetaFunctions.ThetaSeries.Defs
import AbelianVarieties.ThetaFunctions.ThetaSeries.OsgoodLemma
import AbelianVarieties.ThetaFunctions.ThetaSeries.GaussianMajorant

namespace AnalyticThetaSeries.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem analyticOnNhd_theta_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hΩ : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, InSiegelHalfSpace₂ (Ω u)) : AnalyticOnNhd ℂ (fun u => theta (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold theta
  refine analytic_tsum hU (fun l => ?_) fun u hu => ?_
  · refine differentiable_ex.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (hΩ i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := exists_mul_sq_sum_abs_le_of_posDef₂ (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((hΩ i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_exp_neg_sum_abs₂.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact norm_theta_term_le_gaussian (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analyticOnNhd_hvec {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hΩ : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, InSiegelHalfSpace₂ (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => hvec m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => per (Ω u) (pt b) i) U := by
    intro i
    simp only [per, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (hΩ i j).mul_const _).add_const _
  unfold hvec
  refine AnalyticOnNhd.mul (analytic_of_differentiableOn hU ?_) (analyticOnNhd_theta_family hU hΩ ?_ h)
  · refine differentiable_ex.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem InSiegelHalfSpace₂.exists_equiv (h : InSiegelHalfSpace₂ Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = per Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := per Ω
      map_add' := per_add₂
      map_smul' := fun c a => by
        rw [per_smul₂]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : per Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← im_mulVec_cx]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [per, cx] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [per, h2, cx, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem tr_tr (k : ℝ) (a b : V n) (F : V n → ℂ) :
    tr k a (tr k b F) = ex (k * sym b a) • tr k (a + b) F := by
  funext x
  simp only [tr, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← ex_add₂, ← ex_add₂, sym_add_left₂,
    sym_add_right₂, add_assoc x]
  congr 2
  push_cast; ring

theorem Hol.tr (h : InSiegelHalfSpace₂ Ω) (hF : Hol Ω k F) (b : V n) : Hol Ω k (tr k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (cx b.1 ⬝ᵥ z) + cx b.1 ⬝ᵥ per Ω b)) * f (z + per Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiable_ex.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.tr]
    rw [e, per_add₂, ← mul_assoc, ← mul_assoc, ← ex_add₂, ← ex_add₂]
    congr 2
    rw [Prod.fst_add, cx_add_vec, add_dotProduct, dotProduct_add, dotProduct_add,
      cx_dotProduct_per h.1 a b, sym_swap₂ a b]
    push_cast; ring

theorem Hol.continuous (hF : Hol Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (per Ω) := by
    refine continuous_pi fun i => ?_
    simp only [per, cx, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiable_ex.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, cx]; fun_prop

theorem Hol.add {G : V n → ℂ} (hF : Hol Ω k F) (hG : Hol Ω k G) : Hol Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem Hol.smul (hF : Hol Ω k F) (c : ℂ) : Hol Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem Hol.mul_ne_zero (h : InSiegelHalfSpace₂ Ω) {k' : ℝ} {G : V n → ℂ} (hF : Hol Ω k F) (hG : Hol Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.exists_equiv
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have hfa : f (per Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [ex_ne_zero₂, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_of_differentiableOn isOpen_univ hg.differentiableOn
  have hev : g =ᶠ[nhds (per Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hfa] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hev
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem Hol.prod (h : InSiegelHalfSpace₂ Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, InSiegelHalfSpace₂ (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, Hol (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, per (W i) (T i a) = M i *ᵥ per Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    Hol Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.exists_equiv
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (cx (T i a).1 ᵥ* M i) - (k : ℂ) • cx a.1
  have hv : ∀ a b, v a ⬝ᵥ per Ω b =
      ∑ i, (l i : ℂ) * (cx (T i a).1 ⬝ᵥ per (W i) (T i b)) - k * (cx a.1 ⬝ᵥ per Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ per Ω b = v b ⬝ᵥ per Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [hv, hv, cx_dotProduct_per h.1 a b]
    simp only [fun i => cx_dotProduct_per (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (per Ω a) = v a ⬝ᵥ per Ω a := by
    intro a
    change _ = ∑ j, v a j * per Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiable_ex.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← ex_sum₂, ← mul_assoc, ← ex_add₂, hq, hv]
    simp only [hM]
    congr 2
    ring

theorem InSiegelHalfSpace₂.hol (h : InSiegelHalfSpace₂ Ω) : Hol Ω 1 (ThetaSeriesValue Ω) := by
  refine ⟨theta Ω, ?_, fun a => by simp [ThetaSeriesValue]⟩
  have := analyticOnNhd_theta_family (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem InSiegelHalfSpace₂.tr_lat (h : InSiegelHalfSpace₂ Ω) (l : (n → ℤ) × (n → ℤ)) :
    tr 1 (lat l) (ThetaSeriesValue Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • ThetaSeriesValue Ω := by
  funext a
  simp only [tr, ThetaSeriesValue, Pi.smul_apply, smul_eq_mul]
  rw [per_add₂, theta_add_per_lat h.1, ← ex_intCast₂, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ex_add₂, ← ex_add₂, ← ex_add₂]
  congr 2
  have e : cx (lat l).1 ⬝ᵥ per Ω (lat l) =
      cx (lat l).1 ⬝ᵥ Ω *ᵥ cx (lat l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [per, dotProduct_add]; simp [cx, lat, dotProduct]
  rw [Prod.fst_add, cx_add_vec, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    cx_dotProduct_per h.1 a (lat l), sym_swap₂ a (lat l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem Th_neg (a : V n) : ThetaSeriesValue Ω (-a) = ThetaSeriesValue Ω a := by
  simp only [ThetaSeriesValue, KTh1_per_neg, theta_neg₂, Prod.fst_neg, cx_neg₂, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem InSiegelHalfSpace₂.vec_eq (h : InSiegelHalfSpace₂ Ω) (m : ℕ) (a : V n) :
    vec m Ω a = ex (m ^ 2 * (cx a.1 ⬝ᵥ per Ω a)) • hvec m Ω (per Ω a) := by
  funext b
  simp only [vec, hvec, tr, ThetaSeriesValue, Pi.smul_apply, smul_eq_mul]
  have e := cx_dotProduct_per h.1 ((m : ℝ) • a) (pt b)
  rw [per_add₂, ← mul_assoc, ← mul_assoc, ← ex_add₂, ← ex_add₂, Prod.fst_add,
    cx_add_vec, add_dotProduct, dotProduct_add, dotProduct_add, e,
    sym_swap₂ ((m : ℝ) • a) (pt b), per_smul₂, Prod.smul_fst, cx_smul₂]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem InSiegelHalfSpace₂.vec_lat (h : InSiegelHalfSpace₂ Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    vec m Ω (a + lat l) = ex (m ^ 2 * sym a (lat l)) • vec m Ω a := by
  funext b
  have e1 : (m : ℝ) • lat l = lat ((m : ℤ) • l) := by
    ext i <;> simp [lat]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have e3 := congrFun (h.tr_lat ((m : ℤ) • l)) ((m : ℝ) • a + pt b)
  rw [e2, one_smul, ← e1] at e3
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (pt b) (lat l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • pt b = lat (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [lat, pt] <;> field_simp
      exact ⟨_, by rw [← sym_smul_left₂, this, sym_lat_lat]⟩
  simp only [vec, tr, Pi.smul_apply, smul_eq_mul] at e3 ⊢
  rw [← e3, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← ex_add₂,
    ← ex_add₂]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← ex_two_mul_intCast N, ← ex_add₂]
  congr 1
  simp only [sym_add_right₂, sym_smul_left₂, sym_smul_right₂,
    sym_swap₂ a (lat l), sym_swap₂ (pt b) (lat l)]
  have : (N : ℂ) = (m : ℂ) * (sym (pt b) (lat l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_isRat : Dense {a : V n | IsRat a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [lat] <;> field_simp

end AnalyticThetaSeries.K
