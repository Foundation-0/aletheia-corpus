import ZilberPink.Siegel.HeightBound.PunctureStatements

set_option autoImplicit false

open Complex Filter Topology Metric Function Function.Periodic Matrix
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym HS UpperHalfPlaneSet₃)

namespace SiegelZilberPink.SiegelHeightBound

local notation "I∞" => comap Complex.im atTop

theorem per_scalar (h : ℝ) (hh : 0 < h) (w : ℂ → ℂ) (hw_per : Periodic w h)
    (hw_diff : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ w u) (hw_im : ∀ u : ℂ, 0 < u.im → 0 < (w u).im)
    (hw_off : ∀ u : ℂ, u.im ≤ 0 → w u = 0) : ∃ L : ℂ, 0 < L.im ∧ Tendsto w I∞ (𝓝 L) := by
  have hne : ∀ u : ℂ, w u + I ≠ 0 := fun u => by
    by_cases hu : 0 < u.im
    · intro h0
      have := hw_im u hu
      have h1 : (w u + I).im = 0 := by rw [h0]; simp
      simp at h1; linarith
    · rw [hw_off u (not_lt.1 hu)]; simp
  set c : ℂ → ℂ := fun u => (w u - I) / (w u + I) with hc
  have hc_per : Periodic c h := fun u => by simp only [hc, hw_per u]
  have hc_norm : ∀ u : ℂ, 0 < u.im → ‖c u‖ < 1 := fun u hu => by
    have him := hw_im u hu
    rw [hc, norm_div, div_lt_one (norm_pos_iff.2 (hne u))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  have hc_le : ∀ u : ℂ, ‖c u‖ ≤ 1 := fun u => by
    by_cases hu : 0 < u.im
    · exact (hc_norm u hu).le
    · simp [hc, hw_off u (not_lt.1 hu)]
  have hc_diff : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ c u := fun u hu =>
    ((hw_diff u hu).sub_const I).div ((hw_diff u hu).add_const I) (hne u)
  have h_hol : ∀ᶠ z in I∞, DifferentiableAt ℂ c z := by
    have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
    exact this.mono fun z hz => hc_diff z hz
  have h_bd : BoundedAtFilter I∞ c := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    simpa using hc_le u
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  set G := cuspFunction h c with hG
  have hG0 : DifferentiableAt ℂ G 0 := differentiableAt_cuspFunction_zero hh hc_per h_hol h_bd
  have hlim : Tendsto c I∞ (𝓝 (G 0)) := tendsto_at_I_inf hh hc_per h_hol h_bd
  have hGq : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam h q).im ∧ G q = c (invQParam h q) := by
    intro q hq hq0
    have hq1 : ‖q‖ < 1 := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [im_invQParam]
      have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq0) hq1
      have h2 : 0 < 2 * Real.pi := by positivity
      have : -h / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
      nlinarith
    · rw [hG, cuspFunction_eq_of_nonzero _ _ hq0]
  have hGdiff : DifferentiableOn ℂ G (ball 0 1) := fun q hq => by
    by_cases hq0 : q = 0
    · subst hq0; exact hG0.differentiableWithinAt
    · obtain ⟨him, -⟩ := hGq q hq hq0
      have := differentiableAt_cuspFunction hh.ne' hc_per (hc_diff _ him)
      rw [qParam_right_inv hh.ne' hq0] at this
      exact this.differentiableWithinAt
  have hG0lt : ‖G 0‖ < 1 := by
    have hle : ‖G 0‖ ≤ 1 := by
      have := hlim.norm
      exact le_of_tendsto this (Eventually.of_forall fun u => hc_le u)
    by_contra hnot
    have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.1 hnot)
    have hmax : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun q hq => by
      show ‖G q‖ ≤ ‖G 0‖
      rw [h1]
      by_cases hq0 : q = 0
      · rw [hq0, h1]
      · obtain ⟨him, he⟩ := hGq q hq hq0; rw [he]; exact (hc_norm _ him).le
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hGdiff (mem_ball_self one_pos) hmax
    have hq : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp [mem_ball]; norm_num
    obtain ⟨him, he⟩ := hGq _ hq (by norm_num)
    have := heq hq
    simp only [Function.const_apply] at this
    have h2 := hc_norm _ him
    rw [← he, this, h1] at h2
    exact lt_irrefl _ h2
  have h1G : (1 : ℂ) - G 0 ≠ 0 := fun h0 => by
    have : G 0 = 1 := by linear_combination -h0
    rw [this, norm_one] at hG0lt; exact lt_irrefl _ hG0lt
  refine ⟨I * ((1 + G 0) / (1 - G 0)), ?_, ?_⟩
  ·
    have hns : 0 < Complex.normSq (1 - G 0) := Complex.normSq_pos.2 h1G
    have hsq : Complex.normSq (G 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (G 0)]
    have key : (I * ((1 + G 0) / (1 - G 0))).im = (1 - Complex.normSq (G 0)) / Complex.normSq (1 - G 0) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
      congr 1
      simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.normSq_apply]
      ring
    rw [key]
    exact div_pos (sub_pos.2 hsq) hns
  · have hev : ∀ᶠ u in I∞, w u = I * ((1 + c u) / (1 - c u)) := by
      have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
      refine this.mono fun u hu => ?_
      have h2 : (1 : ℂ) - c u ≠ 0 := fun h0 => by
        have : c u = 1 := by linear_combination -h0
        have := hc_norm u hu; rw [‹c u = 1›, norm_one] at this; exact lt_irrefl _ this
      rw [← mul_div_assoc, eq_div_iff h2, hc]
      field_simp [hne u]
      ring
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hlim).div (tendsto_const_nhds.sub hlim) h1G)


def perIdx {g : ℕ} (k l : Fin g) : UpperTriangleIndex g :=
  if h : k ≤ l then ⟨(k, l), h⟩ else ⟨(l, k), le_of_not_ge h⟩

theorem per_sym_apply {g : ℕ} (x : SymmetricCoordinateSpace g) (k l : Fin g) : sym x k l = x (perIdx k l) := by
  unfold sym perIdx; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem per_sym_symm {g : ℕ} (x : SymmetricCoordinateSpace g) (k l : Fin g) : sym x k l = sym x l k := by
  rw [per_sym_apply, per_sym_apply]
  unfold perIdx
  by_cases h1 : k ≤ l <;> by_cases h2 : l ≤ k
  · have : k = l := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

def periodBilinearForm {g : ℕ} (a b : Fin g → ℝ) (x : SymmetricCoordinateSpace g) : ℂ := ∑ k, ∑ l, ((a k * b l : ℝ) : ℂ) * sym x k l

theorem per_B_add {g : ℕ} (a b : Fin g → ℝ) (x : SymmetricCoordinateSpace g) :
    periodBilinearForm (a + b) (a + b) x = periodBilinearForm a a x + periodBilinearForm b b x + 2 * periodBilinearForm a b x := by
  have hs : periodBilinearForm b a x = periodBilinearForm a b x := by
    unfold periodBilinearForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [per_sym_symm x l k]; push_cast; ring
  have e : periodBilinearForm (a + b) (a + b) x = periodBilinearForm a a x + periodBilinearForm a b x + periodBilinearForm b a x + periodBilinearForm b b x := by
    unfold periodBilinearForm
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e, hs]; ring

theorem per_B_single {g : ℕ} (x : SymmetricCoordinateSpace g) (i j : Fin g) :
    periodBilinearForm (Pi.single i 1) (Pi.single j 1) x = sym x i j := by
  unfold periodBilinearForm
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem per_polar {g : ℕ} (x : SymmetricCoordinateSpace g) (p : UpperTriangleIndex g) :
    x p = (periodBilinearForm (Pi.single p.1.1 1 + Pi.single p.1.2 1) (Pi.single p.1.1 1 + Pi.single p.1.2 1) x -
      periodBilinearForm (Pi.single p.1.1 1) (Pi.single p.1.1 1) x - periodBilinearForm (Pi.single p.1.2 1) (Pi.single p.1.2 1) x) / 2 := by
  rw [per_B_add, per_B_single x p.1.1 p.1.2]
  have : x p = sym x p.1.1 p.1.2 := by
    rw [per_sym_apply]; unfold perIdx; rw [dif_pos p.2]
  rw [this]; ring

theorem per_im_eq {g : ℕ} (x : SymmetricCoordinateSpace g) (v : Fin g → ℝ) :
    (periodBilinearForm v v x).im = star v ⬝ᵥ ((sym x).map im *ᵥ v) := by
  unfold periodBilinearForm
  simp only [Complex.im_sum, star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.im_ofReal_mul]; ring

theorem per_im_pos {g : ℕ} (x : SymmetricCoordinateSpace g) (hx : x ∈ HS g) (v : Fin g → ℝ) (hv : v ≠ 0) : 0 < (periodBilinearForm v v x).im := by
  rw [per_im_eq]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hx.2).2 hv

theorem per_cont {g : ℕ} (v : Fin g → ℝ) : Continuous (fun x : SymmetricCoordinateSpace g => periodBilinearForm v v x) := by
  simp only [periodBilinearForm, per_sym_apply]
  fun_prop

theorem per_single_ne {g : ℕ} (i j : Fin g) : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin g → ℝ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  by_cases hij : j = i
  · subst hij; norm_num at h1
  · norm_num [Pi.single_apply, hij, Ne.symm hij] at h1

theorem per_K {m : ℕ} (hm : 0 < m) (e : ℝ) (he : e = Real.exp (-2 * Real.pi * 1 / m)) :
    0 < 1 - e ∧ 1 ≤ (1 + e) / (1 - e) ∧ (1 + e) / (1 - e) ≤ 4 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a : ℝ := 2 * Real.pi / m with ha
  have ha0 : 0 < a := by positivity
  have hea : e = Real.exp (-a) := by rw [he, ha]; congr 1; ring
  have he0 : 0 < e := by rw [hea]; exact Real.exp_pos _
  have he1 : e < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    rw [hea]; exact h
  have hea2 : e * (1 + a) ≤ 1 := by
    have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    rw [hea]; nlinarith [Real.exp_pos (-a)]
  have hma : a * m = 2 * Real.pi := by rw [ha]; field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    by_cases hsmall : e ≤ 1 / 2
    · nlinarith
    · have h3 : e * m + 2 * Real.pi * e ≤ m := by nlinarith [hea2, hma, hm0]
      push_neg at hsmall
      nlinarith


theorem per : PeriodicCuspGrowthOfParts := by
  intro hHA2 hEQ1 g m β hβ hmaps hm hper
  have hh : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let β' : ℂ → SymmetricCoordinateSpace g := fun u => if 0 < u.im then β u else 0
  have hβ'on : ∀ u : ℂ, 0 < u.im → β' u = β u := fun u hu => if_pos hu
  have hβ'off : ∀ u : ℂ, u.im ≤ 0 → β' u = 0 := fun u hu => if_neg (not_lt.2 hu)
  have hper' : Periodic β' (m : ℝ) := fun u => by
    have e : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
    by_cases hu : 0 < u.im
    · have hu' : 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      rw [hβ'on _ hu', hβ'on _ hu, e]; exact hper u hu
    · have hu' : ¬ 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      simp only [β', if_neg hu, if_neg hu']
  have hβd : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ β' u := fun u hu => by
    have hev : β' =ᶠ[𝓝 u] β := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hu] with z hz
      exact hβ'on z hz
    exact ((hβ u hu).differentiableAt).congr_of_eventuallyEq hev
  have hw : ∀ v : Fin g → ℝ, v ≠ 0 → ∃ L : ℂ, 0 < L.im ∧ Tendsto (fun u => periodBilinearForm v v (β' u)) I∞ (𝓝 L) :=
    fun v hv => per_scalar (m : ℝ) hh _ (fun u => by simp only [hper' u])
      (fun u hu => by
        have hd := hβd u hu
        have e : (fun u => periodBilinearForm v v (β' u)) =
            fun u => ∑ k : Fin g, ∑ l : Fin g, ((v k * v l : ℝ) : ℂ) * β' u (perIdx k l) := by
          funext u; simp only [periodBilinearForm, per_sym_apply]
        rw [e]
        first
        | (apply DifferentiableAt.sum; intro k _; apply DifferentiableAt.sum; intro l _
           exact (differentiableAt_pi.1 hd _).const_mul _)
        | fun_prop)
      (fun u hu => by rw [hβ'on u hu]; exact per_im_pos _ (hmaps hu) v hv)
      (fun u hu => by rw [hβ'off u hu]; simp [periodBilinearForm, per_sym_apply])
  have hcoord : ∀ p : UpperTriangleIndex g, ∃ ℓ : ℂ, Tendsto (fun u => β' u p) I∞ (𝓝 ℓ) := fun p => by
    obtain ⟨L1, -, h1⟩ := hw _ (per_single_ne p.1.1 p.1.2)
    obtain ⟨L2, -, h2⟩ := hw (Pi.single p.1.1 1) (by simp)
    obtain ⟨L3, -, h3⟩ := hw (Pi.single p.1.2 1) (by simp)
    refine ⟨(L1 - L2 - L3) / 2, ?_⟩
    have e : (fun u => β' u p) = fun u => (periodBilinearForm (Pi.single p.1.1 1 + Pi.single p.1.2 1)
        (Pi.single p.1.1 1 + Pi.single p.1.2 1) (β' u) - periodBilinearForm (Pi.single p.1.1 1) (Pi.single p.1.1 1) (β' u) -
        periodBilinearForm (Pi.single p.1.2 1) (Pi.single p.1.2 1) (β' u)) / 2 := funext fun u => per_polar (β' u) p
    rw [e]; exact ((h1.sub h2).sub h3).div_const 2
  choose ℓ hℓ using hcoord
  have hbT : Tendsto β' I∞ (𝓝 ℓ) := tendsto_pi_nhds.2 hℓ
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  have hbHS : ℓ ∈ HS g := by
    refine ⟨Matrix.IsSymm.ext fun i j => per_sym_symm ℓ j i, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ⦃x⦄ hx => ?_⟩⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [per_sym_symm ℓ i j]
    · obtain ⟨L, hL, hT⟩ := hw x hx
      have hT' : Tendsto (fun u => periodBilinearForm x x (β' u)) I∞ (𝓝 (periodBilinearForm x x ℓ)) :=
        ((per_cont x).tendsto ℓ).comp hbT
      have := tendsto_nhds_unique hT' hT
      rw [← per_im_eq, this]; exact hL
  have hLim : Lim β ℓ := by
    refine ⟨hbHS, ?_⟩
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop I∞ := by
      rw [tendsto_comap_iff]
      have : (Complex.im ∘ fun y : ℝ => (y : ℂ) * I) = id := funext fun y => by simp
      rw [this]; exact tendsto_id
    refine (hbT.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply]
    rw [hβ'on _ (by simpa using hy)]
  have hperp : ∀ p : UpperTriangleIndex g, Periodic (fun u => β' u p) (m : ℝ) := fun p u => congrFun (hper' u) p
  have hev : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  have hhol : ∀ p : UpperTriangleIndex g, ∀ᶠ z in I∞, DifferentiableAt ℂ (fun u => β' u p) z := fun p =>
    hev.mono fun z hz => differentiableAt_pi.1 (hβd z hz) p
  have hbd : ∀ p : UpperTriangleIndex g, BoundedAtFilter I∞ (fun u => β' u p) := fun p => (hℓ p).isBigO_one ℝ
  set F : ℂ → SymmetricCoordinateSpace g := fun q p => cuspFunction (m : ℝ) (fun u => β' u p) q with hFdef
  have hF0 : F 0 = ℓ := funext fun p =>
    tendsto_nhds_unique (tendsto_at_I_inf hh (hperp p) (hhol p) (hbd p)) (hℓ p)
  have hinv : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam (m : ℝ) q).im := fun q hq hq0 => by
    have hq1 : ‖q‖ < 1 := by simpa using hq
    rw [im_invQParam]
    have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq0) hq1
    have h2 : 0 < 2 * Real.pi := by positivity
    have : -(m : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    nlinarith
  have hFdiff : DifferentiableOn ℂ F (ball 0 1) := by
    refine differentiableOn_pi.2 fun p q hq => ?_
    by_cases hq0 : q = 0
    · subst hq0
      exact (differentiableAt_cuspFunction_zero hh (hperp p) (hhol p) (hbd p)).differentiableWithinAt
    · have := differentiableAt_cuspFunction hh.ne' (hperp p) (differentiableAt_pi.1 (hβd _ (hinv q hq hq0)) p)
      rw [qParam_right_inv hh.ne' hq0] at this
      exact this.differentiableWithinAt
  have hFmaps : Set.MapsTo F (ball 0 1) (HS g) := fun q hq => by
    by_cases hq0 : q = 0
    · rw [hq0, hF0]; exact hbHS
    · have e : F q = β (invQParam (m : ℝ) q) := by
        funext p
        show cuspFunction (m : ℝ) (fun u => β' u p) q = _
        rw [cuspFunction_eq_of_nonzero _ _ hq0, hβ'on _ (hinv q hq hq0)]
      rw [e]; exact hmaps (hinv q hq hq0)
  set t : ℂ := qParam (m : ℝ) I with ht
  have htn : ‖t‖ = Real.exp (-2 * Real.pi * 1 / m) := by rw [ht, norm_qParam]; simp
  have htb : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact norm_qParam_lt_one hh (by simp)
  have hFt : F t = β I := by
    funext p
    show cuspFunction (m : ℝ) (fun u => β' u p) (qParam (m : ℝ) I) = _
    rw [eq_cuspFunction hh.ne' (hperp p) I, hβ'on I (by simp)]
  have hok : (⟨0, 1, F⟩ : El g).ok := ⟨one_pos, hFdiff.analyticOnNhd isOpen_ball, hFmaps⟩
  have hE := hHA2 g ⟨0, 1, F⟩ hok t htb
  dsimp only at hE
  simp only [sub_zero] at hE
  rw [hF0, hFt, htn] at hE
  obtain ⟨hK0, hK1, hK4⟩ := per_K hm _ rfl
  obtain ⟨C, -, hEq⟩ := hEQ1 g
  have hsb : sym ℓ ∈ siegel g := hbHS
  have hsI : sym (β I) ∈ siegel g := hmaps (show (0 : ℝ) < I.im by simp)
  obtain ⟨-, -, -, h4⟩ := hEq (sym ℓ) hsb
  obtain ⟨-, h5⟩ := h4 (sym (β I)) hsI
  have hsymm := (h5 _ hK1 hE).1
  obtain ⟨-, -, -, h4'⟩ := hEq (sym (β I)) hsI
  obtain ⟨-, h5'⟩ := h4' (sym ℓ) hsb
  have hfin := (h5' _ hK1 hsymm).2.1 _ hK4
  refine ⟨ℓ, hLim, ?_⟩
  first | exact hfin | (convert hfin using 1; push_cast; ring)

end SiegelZilberPink.SiegelHeightBound
