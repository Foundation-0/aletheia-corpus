/- Reading edition
Studies quadratic forms built from symmetric coordinate vectors, recovering coordinates by
polarization, proving positive imaginary parts on Siegel space, and bounding a periodic
map and exponential ratios.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements

set_option autoImplicit false

open Complex Filter Topology Metric Function Function.Periodic Matrix
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym heightSubmodule upperHalf)

namespace Siegel2.uniformHeightOrSubspace

local notation "I∞" => comap Complex.im atTop

theorem periodic_tendsto_imPos_limit (h : ℝ) (hh : 0 < h) (w : ℂ → ℂ) (hPeriodic5 : Periodic w h)
    (hDiff8 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ w u) (hImPos2 : ∀ u : ℂ, 0 < u.im → 0 < (w u).im)
    (hZero9 : ∀ u : ℂ, u.im ≤ 0 → w u = 0) : ∃ L : ℂ, 0 < L.im ∧ Tendsto w I∞ (𝓝 L) := by
  have hAddINeZero : ∀ u : ℂ, w u + I ≠ 0 := fun u => by
    by_cases hu : 0 < u.im
    · intro h0
      have := hImPos2 u hu
      have h1 : (w u + I).im = 0 := by rw [h0]; simp
      simp at h1; linarith
    · rw [hZero9 u (not_lt.1 hu)]; simp
  set c : ℂ → ℂ := fun u => (w u - I) / (w u + I) with hc
  have hPeriodicC : Periodic c h := fun u => by simp only [hc, hPeriodic5 u]
  have hNormLtOne : ∀ u : ℂ, 0 < u.im → ‖c u‖ < 1 := fun u hu => by
    have hImPos10 := hImPos2 u hu
    rw [hc, norm_div, div_lt_one (norm_pos_iff.2 (hAddINeZero u))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  have hc_le : ∀ u : ℂ, ‖c u‖ ≤ 1 := fun u => by
    by_cases hu : 0 < u.im
    · exact (hNormLtOne u hu).le
    · simp [hc, hZero9 u (not_lt.1 hu)]
  have hDiffC : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ c u := fun u hu =>
    ((hDiff8 u hu).sub_const I).div ((hDiff8 u hu).add_const I) (hAddINeZero u)
  have h_hol : ∀ᶠ z in I∞, DifferentiableAt ℂ c z := by
    have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
    exact this.mono fun z hz => hDiffC z hz
  have h_bd : BoundedAtFilter I∞ c := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    simpa using hc_le u
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  set G := cuspFunction h c with hG
  have hDiffAtZero : DifferentiableAt ℂ G 0 := differentiableAt_cuspFunction_zero hh hPeriodicC h_hol h_bd
  have hlim : Tendsto c I∞ (𝓝 (G 0)) := tendsto_at_I_inf hh hPeriodicC h_hol h_bd
  have hInvQParam : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam h q).im ∧ G q = c (invQParam h q) := by
    intro q hq hqNe9
    have hNormLt6 : ‖q‖ < 1 := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [im_invQParam]
      have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hqNe9) hNormLt6
      have h2 : 0 < 2 * Real.pi := by positivity
      have : -h / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
      nlinarith
    · rw [hG, cuspFunction_eq_of_nonzero _ _ hqNe9]
  have hDiffOnBall : DifferentiableOn ℂ G (ball 0 1) := fun q hq => by
    by_cases hqNe9 : q = 0
    · subst hqNe9; exact hDiffAtZero.differentiableWithinAt
    · obtain ⟨hImPos10, -⟩ := hInvQParam q hq hqNe9
      have := differentiableAt_cuspFunction hh.ne' hPeriodicC (hDiffC _ hImPos10)
      rw [qParam_right_inv hh.ne' hqNe9] at this
      exact this.differentiableWithinAt
  have hG0Lt : ‖G 0‖ < 1 := by
    have hle : ‖G 0‖ ≤ 1 := by
      have := hlim.norm
      exact le_of_tendsto this (Eventually.of_forall fun u => hc_le u)
    by_contra hnot
    have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.1 hnot)
    have hmax : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun q hq => by
      show ‖G q‖ ≤ ‖G 0‖
      rw [h1]
      by_cases hqNe9 : q = 0
      · rw [hqNe9, h1]
      · obtain ⟨hImPos10, he⟩ := hInvQParam q hq hqNe9; rw [he]; exact (hNormLtOne _ hImPos10).le
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hDiffOnBall (mem_ball_self one_pos) hmax
    have hq : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp [mem_ball]; norm_num
    obtain ⟨hImPos10, he⟩ := hInvQParam _ hq (by norm_num)
    have := heq hq
    simp only [Function.const_apply] at this
    have h2 := hNormLtOne _ hImPos10
    rw [← he, this, h1] at h2
    exact lt_irrefl _ h2
  have hOneSubNeZero : (1 : ℂ) - G 0 ≠ 0 := fun h0 => by
    have : G 0 = 1 := by linear_combination -h0
    rw [this, norm_one] at hG0Lt; exact lt_irrefl _ hG0Lt
  refine ⟨I * ((1 + G 0) / (1 - G 0)), ?_, ?_⟩
  ·
    have hns : 0 < Complex.normSq (1 - G 0) := Complex.normSq_pos.2 hOneSubNeZero
    have hsq : Complex.normSq (G 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (G 0)]
    have key : (I * ((1 + G 0) / (1 - G 0))).im = (1 - Complex.normSq (G 0)) / Complex.normSq (1 - G 0) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
      congr 1
      simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.normSq_apply]
      ring
    rw [key]
    exact div_pos (sub_pos.2 hsq) hns
  · have hEventuallyEq11 : ∀ᶠ u in I∞, w u = I * ((1 + c u) / (1 - c u)) := by
      have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
      refine this.mono fun u hu => ?_
      have h2 : (1 : ℂ) - c u ≠ 0 := fun h0 => by
        have : c u = 1 := by linear_combination -h0
        have := hNormLtOne u hu; rw [‹c u = 1›, norm_one] at this; exact lt_irrefl _ this
      rw [← mul_div_assoc, eq_div_iff h2, hc]
      field_simp [hAddINeZero u]
      ring
    refine Tendsto.congr' (EventuallyEq.symm hEventuallyEq11) ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hlim).div (tendsto_const_nhds.sub hlim) hOneSubNeZero)


def orderedPair {g : ℕ} (k l : Fin g) : archimedeanSum g :=
  if h : k ≤ l then ⟨(k, l), h⟩ else ⟨(l, k), le_of_not_ge h⟩

theorem sym_apply_eq_orderedPair {g : ℕ} (x : Point3 g) (k l : Fin g) : sym x k l = x (orderedPair k l) := by
  unfold sym orderedPair; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem sym_apply_comm3 {g : ℕ} (x : Point3 g) (k l : Fin g) : sym x k l = sym x l k := by
  rw [sym_apply_eq_orderedPair, sym_apply_eq_orderedPair]
  unfold orderedPair
  by_cases h1 : k ≤ l <;> by_cases h2 : l ≤ k
  · have : k = l := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

def quadForm3 {g : ℕ} (a b : Fin g → ℝ) (x : Point3 g) : ℂ := ∑ k, ∑ l, ((a k * b l : ℝ) : ℂ) * sym x k l

theorem quadForm_add_add {g : ℕ} (a b : Fin g → ℝ) (x : Point3 g) :
    quadForm3 (a + b) (a + b) x = quadForm3 a a x + quadForm3 b b x + 2 * quadForm3 a b x := by
  have hs : quadForm3 b a x = quadForm3 a b x := by
    unfold quadForm3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [sym_apply_comm3 x l k]; push_cast; ring
  have e : quadForm3 (a + b) (a + b) x = quadForm3 a a x + quadForm3 a b x + quadForm3 b a x + quadForm3 b b x := by
    unfold quadForm3
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e, hs]; ring

theorem quadForm_single_single {g : ℕ} (x : Point3 g) (i j : Fin g) :
    quadForm3 (Pi.single i 1) (Pi.single j 1) x = sym x i j := by
  unfold quadForm3
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem coord_eq_polarization {g : ℕ} (x : Point3 g) (p : archimedeanSum g) :
    x p = (quadForm3 (Pi.single p.1.1 1 + Pi.single p.1.2 1) (Pi.single p.1.1 1 + Pi.single p.1.2 1) x -
      quadForm3 (Pi.single p.1.1 1) (Pi.single p.1.1 1) x - quadForm3 (Pi.single p.1.2 1) (Pi.single p.1.2 1) x) / 2 := by
  rw [quadForm_add_add, quadForm_single_single x p.1.1 p.1.2]
  have : x p = sym x p.1.1 p.1.2 := by
    rw [sym_apply_eq_orderedPair]; unfold orderedPair; rw [dif_pos p.2]
  rw [this]; ring

theorem quadForm_im_eq {g : ℕ} (x : Point3 g) (v : Fin g → ℝ) :
    (quadForm3 v v x).im = star v ⬝ᵥ ((sym x).map im *ᵥ v) := by
  unfold quadForm3
  simp only [Complex.im_sum, star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.im_ofReal_mul]; ring

theorem quadForm_im_pos {g : ℕ} (x : Point3 g) (hx : x ∈ heightSubmodule g) (v : Fin g → ℝ) (hWitness : v ≠ 0) : 0 < (quadForm3 v v x).im := by
  rw [quadForm_im_eq]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hx.2).2 hWitness

theorem continuous_quadForm {g : ℕ} (v : Fin g → ℝ) : Continuous (fun x : Point3 g => quadForm3 v v x) := by
  simp only [quadForm3, sym_apply_eq_orderedPair]
  fun_prop

theorem single_add_single_ne_zero {g : ℕ} (i j : Fin g) : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin g → ℝ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  by_cases hij : j = i
  · subst hij; norm_num at h1
  · norm_num [Pi.single_apply, hij, Ne.symm hij] at h1

theorem exp_ratio_bounds {m : ℕ} (hm : 0 < m) (e : ℝ) (he : e = Real.exp (-2 * Real.pi * 1 / m)) :
    0 < 1 - e ∧ 1 ≤ (1 + e) / (1 - e) ∧ (1 + e) / (1 - e) ≤ 4 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a : ℝ := 2 * Real.pi / m with ha
  have ha0 : 0 < a := by positivity
  have hEEq : e = Real.exp (-a) := by rw [he, ha]; congr 1; ring
  have he0 : 0 < e := by rw [hEEq]; exact Real.exp_pos _
  have he1 : e < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    rw [hEEq]; exact h
  have hEMulLe : e * (1 + a) ≤ 1 := by
    have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    rw [hEEq]; nlinarith [Real.exp_pos (-a)]
  have hAMulM : a * m = 2 * Real.pi := by rw [ha]; field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    by_cases hHalf5 : e ≤ 1 / 2
    · nlinarith
    · have h3 : e * m + 2 * Real.pi * e ≤ m := by nlinarith [hEMulLe, hAMulM, hm0]
      push_neg at hHalf5
      nlinarith


theorem remaining_condition : CuspLimitReduction := by
  intro estimate_on_disc exists_expansion_bound g m β hβ hmaps hm hper
  have hh : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let β' : ℂ → Point3 g := fun u => if 0 < u.im then β u else 0
  have hEq12 : ∀ u : ℂ, 0 < u.im → β' u = β u := fun u hu => if_pos hu
  have hBetaZeroOfImNonpos : ∀ u : ℂ, u.im ≤ 0 → β' u = 0 := fun u hu => if_neg (not_lt.2 hu)
  have hPeriodic : Periodic β' (m : ℝ) := fun u => by
    have e : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
    by_cases hu : 0 < u.im
    · have hu' : 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      rw [hEq12 _ hu', hEq12 _ hu, e]; exact hper u hu
    · have hu' : ¬ 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      simp only [β', if_neg hu, if_neg hu']
  have hDiffAt : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ β' u := fun u hu => by
    have hEventuallyEq11 : β' =ᶠ[𝓝 u] β := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hu] with z hz
      exact hEq12 z hz
    exact ((hβ u hu).differentiableAt).congr_of_eventuallyEq hEventuallyEq11
  have hw : ∀ v : Fin g → ℝ, v ≠ 0 → ∃ L : ℂ, 0 < L.im ∧ Tendsto (fun u => quadForm3 v v (β' u)) I∞ (𝓝 L) :=
    fun v hWitness => periodic_tendsto_imPos_limit (m : ℝ) hh _ (fun u => by simp only [hPeriodic u])
      (fun u hu => by
        have hd := hDiffAt u hu
        have e : (fun u => quadForm3 v v (β' u)) =
            fun u => ∑ k : Fin g, ∑ l : Fin g, ((v k * v l : ℝ) : ℂ) * β' u (orderedPair k l) := by
          funext u; simp only [quadForm3, sym_apply_eq_orderedPair]
        rw [e]
        first
        | (apply DifferentiableAt.sum; intro k _; apply DifferentiableAt.sum; intro l _
           exact (differentiableAt_pi.1 hd _).const_mul _)
        | fun_prop)
      (fun u hu => by rw [hEq12 u hu]; exact quadForm_im_pos _ (hmaps hu) v hWitness)
      (fun u hu => by rw [hBetaZeroOfImNonpos u hu]; simp [quadForm3, sym_apply_eq_orderedPair])
  have hLimitExists : ∀ p : archimedeanSum g, ∃ ℓ : ℂ, Tendsto (fun u => β' u p) I∞ (𝓝 ℓ) := fun p => by
    obtain ⟨L1, -, h1⟩ := hw _ (single_add_single_ne_zero p.1.1 p.1.2)
    obtain ⟨L2, -, h2⟩ := hw (Pi.single p.1.1 1) (by simp)
    obtain ⟨hSingleFirst, -, h3⟩ := hw (Pi.single p.1.2 1) (by simp)
    refine ⟨(L1 - L2 - hSingleFirst) / 2, ?_⟩
    have e : (fun u => β' u p) = fun u => (quadForm3 (Pi.single p.1.1 1 + Pi.single p.1.2 1)
        (Pi.single p.1.1 1 + Pi.single p.1.2 1) (β' u) - quadForm3 (Pi.single p.1.1 1) (Pi.single p.1.1 1) (β' u) -
        quadForm3 (Pi.single p.1.2 1) (Pi.single p.1.2 1) (β' u)) / 2 := funext fun u => coord_eq_polarization (β' u) p
    rw [e]; exact ((h1.sub h2).sub h3).div_const 2
  choose ℓ hℓ using hLimitExists
  have hTendsto : Tendsto β' I∞ (𝓝 ℓ) := tendsto_pi_nhds.2 hℓ
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  have hEllMem3 : ℓ ∈ heightSubmodule g := by
    refine ⟨Matrix.IsSymm.ext fun i j => sym_apply_comm3 ℓ j i, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ⦃x⦄ hx => ?_⟩⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [sym_apply_comm3 ℓ i j]
    · obtain ⟨L, hL, hT⟩ := hw x hx
      have hT' : Tendsto (fun u => quadForm3 x x (β' u)) I∞ (𝓝 (quadForm3 x x ℓ)) :=
        ((continuous_quadForm x).tendsto ℓ).comp hTendsto
      have := tendsto_nhds_unique hT' hT
      rw [← quadForm_im_eq, this]; exact hL
  have hEllMem : HasTaggedMatrixLimit β ℓ := by
    refine ⟨hEllMem3, ?_⟩
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop I∞ := by
      rw [tendsto_comap_iff]
      have : (Complex.im ∘ fun y : ℝ => (y : ℂ) * I) = id := funext fun y => by simp
      rw [this]; exact tendsto_id
    refine (hTendsto.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply]
    rw [hEq12 _ (by simpa using hy)]
  have hPeriodicComp : ∀ p : archimedeanSum g, Periodic (fun u => β' u p) (m : ℝ) := fun p u => congrFun (hPeriodic u) p
  have hEventuallyEq11 : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  have hEventuallyDiff : ∀ p : archimedeanSum g, ∀ᶠ z in I∞, DifferentiableAt ℂ (fun u => β' u p) z := fun p =>
    hEventuallyEq11.mono fun z hz => differentiableAt_pi.1 (hDiffAt z hz) p
  have hBounded : ∀ p : archimedeanSum g, BoundedAtFilter I∞ (fun u => β' u p) := fun p => (hℓ p).isBigO_one ℝ
  set F : ℂ → Point3 g := fun q p => cuspFunction (m : ℝ) (fun u => β' u p) q with hFDef
  have hF0 : F 0 = ℓ := funext fun p =>
    tendsto_nhds_unique (tendsto_at_I_inf hh (hPeriodicComp p) (hEventuallyDiff p) (hBounded p)) (hℓ p)
  have hinv : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam (m : ℝ) q).im := fun q hq hqNe9 => by
    have hNormLt6 : ‖q‖ < 1 := by simpa using hq
    rw [im_invQParam]
    have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hqNe9) hNormLt6
    have h2 : 0 < 2 * Real.pi := by positivity
    have : -(m : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    nlinarith
  have hDiffOnF : DifferentiableOn ℂ F (ball 0 1) := by
    refine differentiableOn_pi.2 fun p q hq => ?_
    by_cases hqNe9 : q = 0
    · subst hqNe9
      exact (differentiableAt_cuspFunction_zero hh (hPeriodicComp p) (hEventuallyDiff p) (hBounded p)).differentiableWithinAt
    · have := differentiableAt_cuspFunction hh.ne' (hPeriodicComp p) (differentiableAt_pi.1 (hDiffAt _ (hinv q hq hqNe9)) p)
      rw [qParam_right_inv hh.ne' hqNe9] at this
      exact this.differentiableWithinAt
  have hMapsTo5 : Set.MapsTo F (ball 0 1) (heightSubmodule g) := fun q hq => by
    by_cases hqNe9 : q = 0
    · rw [hqNe9, hF0]; exact hEllMem3
    · have e : F q = β (invQParam (m : ℝ) q) := by
        funext p
        show cuspFunction (m : ℝ) (fun u => β' u p) q = _
        rw [cuspFunction_eq_of_nonzero _ _ hqNe9, hEq12 _ (hinv q hq hqNe9)]
      rw [e]; exact hmaps (hinv q hq hqNe9)
  set t : ℂ := qParam (m : ℝ) I with ht
  have hNormT : ‖t‖ = Real.exp (-2 * Real.pi * 1 / m) := by rw [ht, norm_qParam]; simp
  have hTMem : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact norm_qParam_lt_one hh (by simp)
  have hFtEq : F t = β I := by
    funext p
    show cuspFunction (m : ℝ) (fun u => β' u p) (qParam (m : ℝ) I) = _
    rw [eq_cuspFunction hh.ne' (hPeriodicComp p) I, hEq12 I (by simp)]
  have hAnalytic : (⟨0, 1, F⟩ : SubmoduleReindexing g).IsAnalyticDisc := ⟨one_pos, hDiffOnF.analyticOnNhd isOpen_ball, hMapsTo5⟩
  have hE := estimate_on_disc g ⟨0, 1, F⟩ hAnalytic t hTMem
  dsimp only at hE
  simp only [sub_zero] at hE
  rw [hF0, hFtEq, hNormT] at hE
  obtain ⟨hK0, hK1, hKThird⟩ := exp_ratio_bounds hm _ rfl
  obtain ⟨C, -, hCSpec⟩ := exists_expansion_bound g
  have hSymEllMem : sym ℓ ∈ siegelProof g := hEllMem3
  have hSymBetaMem : sym (β I) ∈ siegelProof g := hmaps (show (0 : ℝ) < I.im by simp)
  obtain ⟨-, -, -, h4⟩ := hCSpec (sym ℓ) hSymEllMem
  obtain ⟨-, h5⟩ := h4 (sym (β I)) hSymBetaMem
  have hsymm := (h5 _ hK1 hE).1
  obtain ⟨-, -, -, hBetaProp⟩ := hCSpec (sym (β I)) hSymBetaMem
  obtain ⟨-, hEllProp⟩ := hBetaProp (sym ℓ) hSymEllMem
  have hfin := (hEllProp _ hK1 hsymm).2.1 _ hKThird
  refine ⟨ℓ, hEllMem, ?_⟩
  first | exact hfin | (convert hfin using 1; push_cast; ring)

end Siegel2.uniformHeightOrSubspace
