import ExactKreiss.Base
import ExactKreiss.Circle
import ExactKreiss.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Section 4: Critical Points, Two-Function Occupied-Arc Variation Bound, and 3-Coloring

Proves:
1. `occupied_arc_variation_bound_two`: for any `C¹` `2π`-periodic function `u` with
   `|u θ| ≤ r0 θ` and `|u' θ| ≤ r1 θ`, dividing `[0, 2π)` into `Q` equal half-open arcs of
   length `L = 2π / Q` gives
   `∫_0^{2π} |u'| ≤ ∑_{q ∈ Occ} (L * r1Arc q + 2 * r0Arc q)`.
2. `sum_rArc_le_three_times`: 3-class coloring of occupied arcs separating chosen maximizers by
   at least `L ≥ s`.
3. `critical_points_occ_le`: when `Annihilated A m`, `u_α` is either constant or has at most
   `4 m` occupied arcs.
-/

noncomputable section

namespace ExactKreiss

open Real Complex Polynomial Finset MeasureTheory intervalIntegral
open scoped Classical

section VariationCore

/-- If `u'` is continuous on `[a, b]` and never vanishes on `(a, b)`, then
`∫ x in a..b, |u' x| = |u b - u a|`. -/
theorem integral_abs_eq_abs_sub_of_ne_zero {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hcont : ContinuousOn u' (Set.Icc a b))
    (hne : ∀ x ∈ Set.Ioo a b, u' x ≠ 0) :
    ∫ x in a..b, |u' x| = |u b - u a| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · set m := (a + b) / 2
    have hm : m ∈ Set.Ioo a b := by dsimp [m]; constructor <;> linarith
    have hm_ne : u' m ≠ 0 := hne m hm
    have hftc : ∫ x in a..b, u' x = u b - u a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        rw [Set.uIcc_of_le hab] at hx
        exact hderiv x hx
      · exact hcont.intervalIntegrable_of_Icc hab
    rcases lt_or_gt_of_ne hm_ne with hneg | hpos
    · have hIoo_neg : ∀ x ∈ Set.Ioo a b, u' x < 0 := by
        intro x hx
        by_contra hge
        push Not at hge
        have hx_pos : 0 < u' x := lt_of_le_of_ne hge (hne x hx).symm
        rcases le_total x m with hxm | hmx
        · have hsub : Set.Icc x m ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1.le hm.2.le
          have h0mem : (0 : ℝ) ∈ Set.Icc (u' m) (u' x) := ⟨hneg.le, hx_pos.le⟩
          obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hxm (hcont.mono hsub) h0mem
          exact hne c ⟨lt_of_lt_of_le hx.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hm.2⟩ hc0
        · have hsub : Set.Icc m x ⊆ Set.Icc a b := Set.Icc_subset_Icc hm.1.le hx.2.le
          have h0mem : (0 : ℝ) ∈ Set.Icc (u' m) (u' x) := ⟨hneg.le, hx_pos.le⟩
          obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hmx (hcont.mono hsub) h0mem
          exact hne c ⟨lt_of_lt_of_le hm.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hx.2⟩ hc0
      have hIcc_nonpos : ∀ x ∈ Set.Icc a b, u' x ≤ 0 := by
        intro x hx
        have hcl : x ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hlt.ne]; exact hx
        have hcont_ioo : ContinuousWithinAt u' (Set.Ioo a b) x :=
          (hcont x hx).mono Set.Ioo_subset_Icc_self
        have hmem_cl : u' x ∈ closure (Set.Iic (0 : ℝ)) :=
          hcont_ioo.mem_closure hcl (fun y hy => (hIoo_neg y hy).le)
        rwa [isClosed_Iic.closure_eq] at hmem_cl
      have heq : ∫ x in a..b, |u' x| = -(∫ x in a..b, u' x) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hab] at hx
        exact abs_of_nonpos (hIcc_nonpos x hx)
      have hsub_nonpos : u b - u a ≤ 0 := by
        have hneg_nn : 0 ≤ ∫ x in a..b, -u' x :=
          intervalIntegral.integral_nonneg hab (fun x hx => neg_nonneg.mpr (hIcc_nonpos x hx))
        rw [intervalIntegral.integral_neg, hftc] at hneg_nn
        linarith
      rw [heq, hftc, abs_of_nonpos hsub_nonpos]
    · have hIoo_pos : ∀ x ∈ Set.Ioo a b, 0 < u' x := by
        intro x hx
        by_contra hle
        push Not at hle
        have hx_neg : u' x < 0 := lt_of_le_of_ne hle (hne x hx)
        rcases le_total x m with hxm | hmx
        · have hsub : Set.Icc x m ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1.le hm.2.le
          have h0mem : (0 : ℝ) ∈ Set.Icc (u' x) (u' m) := ⟨hx_neg.le, hpos.le⟩
          obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hxm (hcont.mono hsub) h0mem
          exact hne c ⟨lt_of_lt_of_le hx.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hm.2⟩ hc0
        · have hsub : Set.Icc m x ⊆ Set.Icc a b := Set.Icc_subset_Icc hm.1.le hx.2.le
          have h0mem : (0 : ℝ) ∈ Set.Icc (u' x) (u' m) := ⟨hx_neg.le, hpos.le⟩
          obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hmx (hcont.mono hsub) h0mem
          exact hne c ⟨lt_of_lt_of_le hm.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hx.2⟩ hc0
      have hIcc_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ u' x := by
        intro x hx
        have hcl : x ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hlt.ne]; exact hx
        have hcont_ioo : ContinuousWithinAt u' (Set.Ioo a b) x :=
          (hcont x hx).mono Set.Ioo_subset_Icc_self
        have hmem_cl : u' x ∈ closure (Set.Ici (0 : ℝ)) :=
          hcont_ioo.mem_closure hcl (fun y hy => (hIoo_pos y hy).le)
        rwa [isClosed_Ici.closure_eq] at hmem_cl
      have heq : ∫ x in a..b, |u' x| = ∫ x in a..b, u' x :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx
          exact abs_of_nonneg (hIcc_nonneg x hx)
      have hsub_nonneg : 0 ≤ u b - u a := by
        rw [← hftc]
        exact intervalIntegral.integral_nonneg hab hIcc_nonneg
      rw [heq, hftc, abs_of_nonneg hsub_nonneg]

/-- Generalized two-function occupied-arc variation bound (Section 4, equation (10)):
for any `C¹` `2π`-periodic `u` with `|u θ| ≤ r0 θ` and `|u' θ| ≤ r1 θ` where `r0, r1` are
continuous nonnegative functions, dividing `[0, 2π)` into `Q` equal half-open arcs of length
`L = 2π / Q` gives
`∫_0^{2π} |u'| ≤ ∑_{q ∈ Occ} (L * r1Arc q + 2 * r0Arc q)`. -/
theorem occupied_arc_variation_bound_two {u u' r0 r1 : ℝ → ℝ} {Q : ℕ}
    (hQ : 1 ≤ Q)
    (hderiv : ∀ θ, HasDerivAt u (u' θ) θ)
    (hcont_u' : Continuous u')
    (hper_u : Function.Periodic u (2 * π))
    (hper_u' : Function.Periodic u' (2 * π))
    (hcont_r0 : Continuous r0) (hr0_nn : ∀ θ, 0 ≤ r0 θ)
    (hcont_r1 : Continuous r1) (hr1_nn : ∀ θ, 0 ≤ r1 θ)
    (hu_le : ∀ θ, |u θ| ≤ r0 θ)
    (hu'_le : ∀ θ, |u' θ| ≤ r1 θ) :
    let L := 2 * π / (Q : ℝ)
    let Z : Fin Q → Set ℝ := fun q =>
      {θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u' θ = 0}
    let Occ : Finset (Fin Q) := Finset.univ.filter (fun q => (Z q).Nonempty)
    let r0Arc : Fin Q → ℝ := fun q =>
      sSup (r0 '' Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L))
    let r1Arc : Fin Q → ℝ := fun q =>
      sSup (r1 '' Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L))
    ∫ θ in (0 : ℝ)..2 * π, |u' θ| ≤ ∑ q ∈ Occ, (L * r1Arc q + 2 * r0Arc q) := by
  classical
  intro L Z Occ r0Arc r1Arc
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL_pos : 0 < L := div_pos (mul_pos two_pos pi_pos) hQ_pos
  have hQL : (Q : ℝ) * L = 2 * π := mul_div_cancel₀ (2 * π) hQ_pos.ne'
  have hr0_le : ∀ (q : Fin Q) (θ : ℝ),
      θ ∈ Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) → r0 θ ≤ r0Arc q :=
    fun q θ hθ => le_csSup ((isCompact_Icc.image hcont_r0).bddAbove) ⟨θ, hθ, rfl⟩
  have hr1_le : ∀ (q : Fin Q) (θ : ℝ),
      θ ∈ Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) → r1 θ ≤ r1Arc q :=
    fun q θ hθ => le_csSup ((isCompact_Icc.image hcont_r1).bddAbove) ⟨θ, hθ, rfl⟩
  have hr1Arc_nn : ∀ q : Fin Q, 0 ≤ r1Arc q := fun q =>
    (hr1_nn ((q.val : ℝ) * L)).trans
      (hr1_le q ((q.val : ℝ) * L) ⟨le_rfl, by linarith⟩)
  have harc_mem : ∀ θ : ℝ, 0 ≤ θ → θ < 2 * π →
      ∃ q : Fin Q, θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) := by
    intro θ hθ0 hθ2
    have hdiv_nn : 0 ≤ θ / L := div_nonneg hθ0 hL_pos.le
    have hdiv_lt : θ / L < (Q : ℝ) := by rw [div_lt_iff₀ hL_pos, hQL]; exact hθ2
    refine ⟨⟨Nat.floor (θ / L), (Nat.floor_lt hdiv_nn).mpr hdiv_lt⟩,
      (le_div_iff₀ hL_pos).mp (Nat.floor_le hdiv_nn),
      (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (θ / L))⟩
  have hOcc_ne : Occ.Nonempty := by
    have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
    have h02 : u 0 = u (2 * π) := by simpa using (hper_u 0).symm
    obtain ⟨c, hc_oo, hc0⟩ := exists_hasDerivAt_eq_zero (by positivity : (0 : ℝ) < 2 * π)
      hcont_u.continuousOn h02 (fun x _ => hderiv x)
    obtain ⟨q, hq⟩ := harc_mem c hc_oo.1.le hc_oo.2
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨c, hq, hc0⟩⟩⟩
  set J := Occ.card
  have hJ_pos : 0 < J := Finset.card_pos.mpr hOcc_ne
  let e : Fin J ≃o Occ := Occ.orderIsoOfFin rfl
  let q : Fin J → Fin Q := fun i => (e i).val
  have hq_strict : StrictMono q := fun i j hij => e.strictMono hij
  have hq_mem : ∀ i : Fin J, q i ∈ Occ := fun i => (e i).property
  have hZ_ne : ∀ i : Fin J, (Z (q i)).Nonempty := fun i => (Finset.mem_filter.mp (hq_mem i)).2
  have hZ_bddAbove : ∀ i : Fin J, BddAbove (Z (q i)) :=
    fun i => ⟨((q i).val + 1 : ℝ) * L, fun _ hθ => hθ.1.2.le⟩
  have hZ_bddBelow : ∀ i : Fin J, BddBelow (Z (q i)) :=
    fun i => ⟨((q i).val : ℝ) * L, fun _ hθ => hθ.1.1⟩
  let lo : Fin J → ℝ := fun i => sInf (Z (q i))
  let hi : Fin J → ℝ := fun i => sSup (Z (q i))
  have hlo_ge : ∀ i : Fin J, ((q i).val : ℝ) * L ≤ lo i :=
    fun i => le_csInf (hZ_ne i) (fun _ hθ => hθ.1.1)
  have hhi_le : ∀ i : Fin J, hi i ≤ (((q i).val : ℝ) + 1) * L :=
    fun i => csSup_le (hZ_ne i) (fun _ hθ => hθ.1.2.le)
  have hlo_le_hi : ∀ i : Fin J, lo i ≤ hi i := fun i => by
    obtain ⟨θ, hθ⟩ := hZ_ne i
    exact (csInf_le (hZ_bddBelow i) hθ).trans (le_csSup (hZ_bddAbove i) hθ)
  have hlo_mem_Icc : ∀ i : Fin J,
      lo i ∈ Set.Icc (((q i).val : ℝ) * L) ((((q i).val : ℝ) + 1) * L) :=
    fun i => ⟨hlo_ge i, (hlo_le_hi i).trans (hhi_le i)⟩
  have hhi_mem_Icc : ∀ i : Fin J,
      hi i ∈ Set.Icc (((q i).val : ℝ) * L) ((((q i).val : ℝ) + 1) * L) :=
    fun i => ⟨(hlo_ge i).trans (hlo_le_hi i), hhi_le i⟩
  let nextIdx : Fin J → Fin J := fun i =>
    if h : i.val + 1 < J then ⟨i.val + 1, h⟩ else ⟨0, hJ_pos⟩
  let nextLo : Fin J → ℝ := fun i =>
    if h : i.val + 1 < J then lo ⟨i.val + 1, h⟩ else lo ⟨0, hJ_pos⟩ + 2 * π
  have hhi_le_nextLo : ∀ i : Fin J, hi i ≤ nextLo i := by
    intro i
    dsimp [nextLo]
    split_ifs with h
    · have hlt : (q i).val < (q ⟨i.val + 1, h⟩).val :=
        hq_strict (show i < ⟨i.val + 1, h⟩ by simp [Fin.lt_def])
      have hle_r : ((q i).val : ℝ) + 1 ≤ ((q ⟨i.val + 1, h⟩).val : ℝ) := by exact_mod_cast hlt
      exact (hhi_le i).trans ((mul_le_mul_of_nonneg_right hle_r hL_pos.le).trans (hlo_ge _))
    · have hle_Q : ((q i).val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast (q i).isLt
      have h1 : hi i ≤ 2 * π :=
        (hhi_le i).trans ((mul_le_mul_of_nonneg_right hle_Q hL_pos.le).trans_eq hQL)
      have hlo0_nn : 0 ≤ lo ⟨0, hJ_pos⟩ :=
        le_trans (mul_nonneg (Nat.cast_nonneg _) hL_pos.le) (hlo_ge ⟨0, hJ_pos⟩)
      linarith
  have hgap_ne : ∀ (i : Fin J) (θ : ℝ), θ ∈ Set.Ioo (hi i) (nextLo i) → u' θ ≠ 0 := by
    intro i θ hθ hzero
    have hloc : ∀ ψ : ℝ, 0 ≤ ψ → ψ < 2 * π → u' ψ = 0 →
        ∃ j : Fin J, lo j ≤ ψ ∧ ψ ≤ hi j := by
      intro ψ hψ0 hψ2 hψz
      obtain ⟨qψ, hqψ⟩ := harc_mem ψ hψ0 hψ2
      have hqψ_occ : qψ ∈ Occ := Finset.mem_filter.mpr ⟨Finset.mem_univ qψ, ⟨ψ, hqψ, hψz⟩⟩
      let j : Fin J := e.symm ⟨qψ, hqψ_occ⟩
      have hqj : q j = qψ := by simp [q, j]
      have hmemZ : ψ ∈ Z (q j) := by rw [hqj]; exact ⟨hqψ, hψz⟩
      exact ⟨j, csInf_le (hZ_bddBelow j) hmemZ, le_csSup (hZ_bddAbove j) hmemZ⟩
    have hhi_nn : 0 ≤ hi i :=
      (mul_nonneg (Nat.cast_nonneg _) hL_pos.le).trans ((hlo_ge i).trans (hlo_le_hi i))
    dsimp [nextLo] at hθ
    split_ifs at hθ with h
    · have hθ_lt : θ < 2 * π := by
        have hle_Q : ((q ⟨i.val + 1, h⟩).val : ℝ) + 1 ≤ (Q : ℝ) := by
          exact_mod_cast (q ⟨i.val + 1, h⟩).isLt
        have h1 : lo ⟨i.val + 1, h⟩ ≤ 2 * π :=
          ((hlo_le_hi _).trans (hhi_le _)).trans ((mul_le_mul_of_nonneg_right hle_Q hL_pos.le).trans_eq hQL)
        linarith [hθ.2]
      obtain ⟨j, hj_lo, hj_hi⟩ := hloc θ (hhi_nn.trans hθ.1.le) hθ_lt hzero
      by_cases hji : j.val ≤ i.val
      · have hhi_le_i : hi j ≤ hi i := by
          rcases lt_or_eq_of_le hji with hlt | heq
          · have hqlt : (q j).val + 1 ≤ (q i).val := hq_strict (show j < i from hlt)
            have hqlt_r : ((q j).val : ℝ) + 1 ≤ ((q i).val : ℝ) := by exact_mod_cast hqlt
            exact (hhi_le j).trans ((mul_le_mul_of_nonneg_right hqlt_r hL_pos.le).trans
              ((hlo_ge i).trans (hlo_le_hi i)))
          · have : j = i := Fin.ext heq; rw [this]
        linarith [hθ.1]
      · have hge : i.val + 1 ≤ j.val := by omega
        have hlo_ge_next : lo ⟨i.val + 1, h⟩ ≤ lo j := by
          rcases lt_or_eq_of_le hge with hlt | heq
          · have hqlt : (q ⟨i.val + 1, h⟩).val + 1 ≤ (q j).val :=
              hq_strict (show (⟨i.val + 1, h⟩ : Fin J) < j from hlt)
            have hqlt_r : ((q ⟨i.val + 1, h⟩).val : ℝ) + 1 ≤ ((q j).val : ℝ) := by
              exact_mod_cast hqlt
            exact ((hlo_le_hi _).trans (hhi_le _)).trans
              ((mul_le_mul_of_nonneg_right hqlt_r hL_pos.le).trans (hlo_ge j))
          · have : (⟨i.val + 1, h⟩ : Fin J) = j := Fin.ext heq; rw [this]
        linarith [hθ.2]
    · have hi_last : ∀ j : Fin J, j.val ≤ i.val := fun j => by omega
      rcases lt_trichotomy θ (2 * π) with hlt | heq | hgt
      · obtain ⟨j, _, hj_hi⟩ := hloc θ (hhi_nn.trans hθ.1.le) hlt hzero
        have hhi_le_i : hi j ≤ hi i := by
          rcases lt_or_eq_of_le (hi_last j) with hjl | hje
          · have hqlt : (q j).val + 1 ≤ (q i).val := hq_strict (show j < i from hjl)
            have hqlt_r : ((q j).val : ℝ) + 1 ≤ ((q i).val : ℝ) := by exact_mod_cast hqlt
            exact (hhi_le j).trans ((mul_le_mul_of_nonneg_right hqlt_r hL_pos.le).trans
              ((hlo_ge i).trans (hlo_le_hi i)))
          · have : j = i := Fin.ext hje; rw [this]
        linarith [hθ.1]
      · have h0z : u' 0 = 0 := by
          have := hper_u' 0; rw [zero_add, ← heq] at this; linarith
        obtain ⟨j, hj_lo, _⟩ := hloc 0 le_rfl (mul_pos two_pos pi_pos) h0z
        have hlo0_le : lo ⟨0, hJ_pos⟩ ≤ lo j := by
          by_cases hj0 : j.val = 0
          · have : (⟨0, hJ_pos⟩ : Fin J) = j := Fin.ext hj0.symm; rw [this]
          · have hqlt : (q ⟨0, hJ_pos⟩).val + 1 ≤ (q j).val :=
              hq_strict (show (⟨0, hJ_pos⟩ : Fin J) < j by simp [Fin.lt_def]; omega)
            have hqlt_r : ((q ⟨0, hJ_pos⟩).val : ℝ) + 1 ≤ ((q j).val : ℝ) := by exact_mod_cast hqlt
            exact ((hlo_le_hi _).trans (hhi_le _)).trans
              ((mul_le_mul_of_nonneg_right hqlt_r hL_pos.le).trans (hlo_ge j))
        linarith [hθ.2]
      · set θ' := θ - 2 * π
        have hθ'0 : 0 ≤ θ' := by linarith
        have hlo0_le_2pi : lo ⟨0, hJ_pos⟩ ≤ 2 * π := by
          have hle_Q : ((q ⟨0, hJ_pos⟩).val : ℝ) + 1 ≤ (Q : ℝ) := by
            exact_mod_cast (q ⟨0, hJ_pos⟩).isLt
          exact ((hlo_le_hi _).trans (hhi_le _)).trans
            ((mul_le_mul_of_nonneg_right hle_Q hL_pos.le).trans_eq hQL)
        have hθ'_lt : θ' < 2 * π := by linarith [hθ.2]
        have hθ'_z : u' θ' = 0 := by
          have := hper_u' θ'
          rw [show θ' + 2 * π = θ by dsimp [θ']; ring] at this
          linarith
        obtain ⟨j, hj_lo, _⟩ := hloc θ' hθ'0 hθ'_lt hθ'_z
        have hlo0_le : lo ⟨0, hJ_pos⟩ ≤ lo j := by
          by_cases hj0 : j.val = 0
          · have : (⟨0, hJ_pos⟩ : Fin J) = j := Fin.ext hj0.symm; rw [this]
          · have hqlt : (q ⟨0, hJ_pos⟩).val + 1 ≤ (q j).val :=
              hq_strict (show (⟨0, hJ_pos⟩ : Fin J) < j by simp [Fin.lt_def]; omega)
            have hqlt_r : ((q ⟨0, hJ_pos⟩).val : ℝ) + 1 ≤ ((q j).val : ℝ) := by exact_mod_cast hqlt
            exact ((hlo_le_hi _).trans (hhi_le _)).trans
              ((mul_le_mul_of_nonneg_right hqlt_r hL_pos.le).trans (hlo_ge j))
        linarith [hθ.2]
  have hint_abs : ∀ a b : ℝ, IntervalIntegrable (fun θ => |u' θ|) volume a b :=
    fun a b => hcont_u'.abs.intervalIntegrable a b
  have hpiece1 : ∀ i : Fin J, ∫ θ in (lo i)..(hi i), |u' θ| ≤ L * r1Arc (q i) := by
    intro i
    have hbound : ∀ θ ∈ Set.Icc (lo i) (hi i), |u' θ| ≤ r1Arc (q i) := fun θ hθ =>
      (hu'_le θ).trans (hr1_le (q i) θ ⟨(hlo_ge i).trans hθ.1, hθ.2.trans (hhi_le i)⟩)
    have hle := intervalIntegral.integral_mono_on (hlo_le_hi i) (hint_abs _ _)
      intervalIntegrable_const hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : hi i - lo i ≤ L := by linarith [hlo_ge i, hhi_le i]
    exact hle.trans (mul_le_mul_of_nonneg_right hlen (hr1Arc_nn (q i)))
  have hpiece2 : ∀ i : Fin J,
      ∫ θ in (hi i)..(nextLo i), |u' θ| ≤ r0Arc (q i) + r0Arc (q (nextIdx i)) := by
    intro i
    rw [integral_abs_eq_abs_sub_of_ne_zero (hhi_le_nextLo i) (fun x _ => hderiv x)
      hcont_u'.continuousOn (hgap_ne i)]
    have hhi_u : |u (hi i)| ≤ r0Arc (q i) :=
      (hu_le (hi i)).trans (hr0_le (q i) (hi i) (hhi_mem_Icc i))
    have hnext_u : |u (nextLo i)| ≤ r0Arc (q (nextIdx i)) := by
      dsimp [nextLo, nextIdx]
      split_ifs with h
      · exact (hu_le _).trans (hr0_le _ _ (hlo_mem_Icc _))
      · rw [hper_u]
        exact (hu_le _).trans (hr0_le _ _ (hlo_mem_Icc _))
    exact (abs_sub (u (nextLo i)) (u (hi i))).trans (by linarith)
  have hper_abs : Function.Periodic (fun θ => |u' θ|) (2 * π) := fun θ => by simp [hper_u' θ]
  have hshift : ∫ θ in (0 : ℝ)..2 * π, |u' θ| =
      ∫ θ in (lo ⟨0, hJ_pos⟩)..(lo ⟨0, hJ_pos⟩ + 2 * π), |u' θ| := by
    have := hper_abs.intervalIntegral_add_eq (lo ⟨0, hJ_pos⟩) 0
    simpa [zero_add] using this.symm
  let endPt : ℕ → ℝ := fun k =>
    if h : k < J then lo ⟨k, h⟩ else lo ⟨0, hJ_pos⟩ + 2 * π
  let piece : ℕ → ℝ := fun i =>
    if h : i < J then
      (∫ θ in (lo ⟨i, h⟩)..(hi ⟨i, h⟩), |u' θ|) +
      (∫ θ in (hi ⟨i, h⟩)..(nextLo ⟨i, h⟩), |u' θ|)
    else 0
  have htelesc : ∀ k : ℕ, k ≤ J →
      ∑ i ∈ Finset.range k, piece i = ∫ θ in (lo ⟨0, hJ_pos⟩)..(endPt k), |u' θ| := by
    intro k
    induction k with
    | zero => intro _; simp [endPt, hJ_pos]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have hk_lt : k < J := by omega
      have hpiece_k : piece k =
          (∫ θ in (lo ⟨k, hk_lt⟩)..(hi ⟨k, hk_lt⟩), |u' θ|) +
          (∫ θ in (hi ⟨k, hk_lt⟩)..(nextLo ⟨k, hk_lt⟩), |u' θ|) := dite_eq_left hk_lt
      have hendk : endPt k = lo ⟨k, hk_lt⟩ := dite_eq_left hk_lt
      have hnextk : nextLo ⟨k, hk_lt⟩ = endPt (k + 1) := rfl
      rw [hpiece_k, hendk, hnextk, ← add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hint_abs _ _) (hint_abs _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint_abs _ _) (hint_abs _ _)]
  have hfull_eq : ∫ θ in (0 : ℝ)..2 * π, |u' θ| =
      ∑ i : Fin J,
        ((∫ θ in (lo i)..(hi i), |u' θ|) + (∫ θ in (hi i)..(nextLo i), |u' θ|)) := by
    have ht := htelesc J le_rfl
    have hendJ : endPt J = lo ⟨0, hJ_pos⟩ + 2 * π := dite_eq_right (lt_irrefl J)
    rw [hendJ] at ht
    rw [hshift, ← ht, ← Fin.sum_univ_eq_sum_range piece]
    refine Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt
  have hnext_bij : Function.Bijective nextIdx := by
    refine (Fintype.bijective_iff_injective_and_card nextIdx).mpr ⟨?_, rfl⟩
    intro i j hij
    dsimp [nextIdx] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
    · have := congrArg Fin.val hij; dsimp at this; omega
    · have := congrArg Fin.val hij; dsimp at this; omega
    · exact Fin.ext (by omega)
  have hsum_next : ∑ i : Fin J, r0Arc (q (nextIdx i)) = ∑ i : Fin J, r0Arc (q i) :=
    Fintype.sum_bijective nextIdx hnext_bij _ _ (fun _ => rfl)
  calc
    ∫ θ in (0 : ℝ)..2 * π, |u' θ|
        = ∑ i : Fin J,
            ((∫ θ in (lo i)..(hi i), |u' θ|) + (∫ θ in (hi i)..(nextLo i), |u' θ|)) := hfull_eq
    _ ≤ ∑ i : Fin J, (L * r1Arc (q i) + (r0Arc (q i) + r0Arc (q (nextIdx i)))) :=
          Finset.sum_le_sum fun i _ => add_le_add (hpiece1 i) (hpiece2 i)
    _ = ∑ i : Fin J, L * r1Arc (q i) + ∑ i : Fin J, r0Arc (q i) +
          ∑ i : Fin J, r0Arc (q (nextIdx i)) := by
          simp only [Finset.sum_add_distrib, add_assoc]
    _ = ∑ i : Fin J, (L * r1Arc (q i) + 2 * r0Arc (q i)) := by
          rw [hsum_next, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ q' ∈ Occ, (L * r1Arc q' + 2 * r0Arc q') := by
          rw [← Finset.sum_coe_sort Occ (fun q' => L * r1Arc q' + 2 * r0Arc q')]
          exact Fintype.sum_equiv e.toEquiv (fun i => L * r1Arc (q i) + 2 * r0Arc (q i))
            (fun q' => L * r1Arc q'.val + 2 * r0Arc q'.val) (fun _ => rfl)

/-- Three-class coloring of occupied arcs: if `rArc q` is attained on `[q L, (q+1) L]` with
`L = 2π / Q ≥ s` (`Q ≥ 6`), and every `s`-separated set of size `≤ J` has sum of `r` at most `M`,
then `∑ q ∈ Occ, rArc q ≤ 3 * M`. -/
theorem sum_rArc_le_three_times {r : ℝ → ℝ} {s M : ℝ} {Q J : ℕ}
    (hQ : 6 ≤ Q) (hs : 0 < s) (hL_ge : s ≤ 2 * π / (Q : ℝ)) (_hM_nn : 0 ≤ M)
    (hcont_r : Continuous r)
    (hr_per : Function.Periodic r (2 * π))
    (hsep_bound : ∀ E : Finset Real.Angle, IsSeparated s E → E.card ≤ J →
      ∑ θ ∈ E, r θ.toReal ≤ M)
    {Occ : Finset (Fin Q)} (hOcc_card : Occ.card ≤ J) :
    let L := 2 * π / (Q : ℝ)
    let rArc : Fin Q → ℝ := fun q =>
      sSup (r '' Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L))
    ∑ q ∈ Occ, rArc q ≤ 3 * M := by
  classical
  intro L rArc
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hL_pos : 0 < L := div_pos (mul_pos two_pos pi_pos) hQ_pos
  have hQL : (Q : ℝ) * L = 2 * π := mul_div_cancel₀ (2 * π) hQ_pos.ne'
  have hex_max : ∀ q : Fin Q, ∃ θ ∈ Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L),
      r θ = rArc q := by
    intro q
    have hne : (Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L)).Nonempty :=
      ⟨(q.val : ℝ) * L, le_rfl, by linarith⟩
    obtain ⟨θ, hθ_mem, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_r.continuousOn
    refine ⟨θ, hθ_mem, le_antisymm ?_ ?_⟩
    · exact le_csSup (isCompact_Icc.image hcont_r).bddAbove ⟨θ, hθ_mem, rfl⟩
    · exact csSup_le (hne.image r) (by rintro _ ⟨x, hx, rfl⟩; exact hθ_max hx)
  choose θMax hθMax_mem hθMax_eq using hex_max
  have hr_toReal : ∀ θ : ℝ, r (θ : Real.Angle).toReal = r θ := by
    intro θ
    have hdiff : (((θ : Real.Angle).toReal - θ : ℝ) : Real.Angle) = 0 := by
      simp [Real.Angle.coe_sub, Real.Angle.coe_toReal]
    obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hdiff
    have heq : (θ : Real.Angle).toReal = θ + k • (2 * π) := by
      rw [zsmul_eq_mul] at hk ⊢; linarith
    rw [heq]
    exact hr_per.zsmul k θ
  have hclass_bound : ∀ S : Finset (Fin Q), S ⊆ Occ →
      (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁.val < q₂.val → q₁.val + 2 ≤ q₂.val ∧ q₂.val + 2 ≤ q₁.val + Q) →
      ∑ q ∈ S, rArc q ≤ M := by
    intro S hS_sub hS_gap
    have hdist_ge : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
        s ≤ angDist (θMax q₁ : Real.Angle) (θMax q₂ : Real.Angle) := by
      intro q₁ hq₁ q₂ hq₂ hne
      have hordered : ∀ a ∈ S, ∀ b ∈ S, a.val < b.val →
          L ≤ angDist (θMax a : Real.Angle) (θMax b : Real.Angle) := by
        intro a ha b hb hab
        obtain ⟨hgap1, hgap2⟩ := hS_gap a ha b hb hab
        have ha_mem := hθMax_mem a
        have hb_mem := hθMax_mem b
        have hgap1_r : ((a.val : ℝ) + 2) ≤ (b.val : ℝ) := by exact_mod_cast hgap1
        have hgap2_r : ((b.val : ℝ) + 2) ≤ (a.val : ℝ) + (Q : ℝ) := by exact_mod_cast hgap2
        have hdiff_lo : L ≤ θMax b - θMax a := by nlinarith [ha_mem.2, hb_mem.1]
        have hdiff_hi : θMax b - θMax a ≤ 2 * π - L := by nlinarith [ha_mem.1, hb_mem.2, hQL]
        by_cases hle : θMax b - θMax a ≤ π
        · have habs : |θMax b - θMax a| ≤ π := by rw [abs_of_nonneg (by linarith)]; exact hle
          rw [angDist_symm, angDist_coe_eq_abs_of_le_pi habs, abs_of_nonneg (by linarith)]
          exact hdiff_lo
        · push Not at hle
          have hcoe : (θMax a : Real.Angle) = ((θMax a + 2 * π : ℝ) : Real.Angle) := by
            rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
          have hdiff2_pos : 0 < (θMax a + 2 * π) - θMax b := by linarith
          have hdiff2_le : (θMax a + 2 * π) - θMax b ≤ π := by linarith
          have habs2 : |(θMax a + 2 * π) - θMax b| ≤ π := by
            rw [abs_of_pos hdiff2_pos]; exact hdiff2_le
          rw [hcoe, angDist_coe_eq_abs_of_le_pi habs2, abs_of_pos hdiff2_pos]
          linarith
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hL_ge.trans (hordered q₁ hq₁ q₂ hq₂ hlt)
      · rw [angDist_symm]
        exact hL_ge.trans (hordered q₂ hq₂ q₁ hq₁ hgt)
    let f : Fin Q → Real.Angle := fun q => (θMax q : Real.Angle)
    have hinj : Set.InjOn f S := by
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      have h1 := hdist_ge q₁ hq₁ q₂ hq₂ hne
      dsimp [f] at heq
      rw [heq, angDist_self] at h1
      linarith
    let E : Finset Real.Angle := S.image f
    have hE_sep : IsSeparated s E := by
      intro θ₁ hθ₁ θ₂ hθ₂ hne
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hθ₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hθ₂
      exact hdist_ge q₁ hq₁ q₂ hq₂ (fun h => hne (by rw [h]))
    have hE_card : E.card ≤ J :=
      (Finset.card_image_le).trans ((Finset.card_le_card hS_sub).trans hOcc_card)
    have hsum_eq : ∑ q ∈ S, rArc q = ∑ θ ∈ E, r θ.toReal := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hθMax_eq q]
      exact (hr_toReal (θMax q)).symm
    rw [hsum_eq]
    exact hsep_bound E hE_sep hE_card
  let C₀ := Occ.filter (fun q : Fin Q => q.val % 2 = 0 ∧ q.val + 1 < Q)
  let C₁ := Occ.filter (fun q : Fin Q => q.val % 2 = 1 ∧ q.val + 1 < Q)
  let C₂ := Occ.filter (fun q : Fin Q => q.val + 1 = Q)
  have hpart : ∑ q ∈ Occ, rArc q =
      (∑ q ∈ C₀, rArc q) + (∑ q ∈ C₁, rArc q) + (∑ q ∈ C₂, rArc q) := by
    have hd01 : Disjoint C₀ C₁ := by
      rw [Finset.disjoint_left]; intro q h0 h1
      have := (Finset.mem_filter.mp h0).2.1
      have := (Finset.mem_filter.mp h1).2.1
      omega
    have hd02 : Disjoint C₀ C₂ := by
      rw [Finset.disjoint_left]; intro q h0 h2
      have := (Finset.mem_filter.mp h0).2.2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hd12 : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : C₀ ∪ C₁ ∪ C₂ = Occ := by
      ext q
      simp only [Finset.mem_union, C₀, C₁, C₂, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlast : q.val + 1 = Q
        · exact Or.inr ⟨h, hlast⟩
        · have hlt : q.val + 1 < Q := by have := q.isLt; omega
          by_cases hev : q.val % 2 = 0
          · exact Or.inl (Or.inl ⟨h, hev, hlt⟩)
          · exact Or.inl (Or.inr ⟨h, by omega, hlt⟩)
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.sum_union hd01]
  have h0 : ∑ q ∈ C₀, rArc q ≤ M := by
    refine hclass_bound C₀ (Finset.filter_subset _ _) ?_
    intro q₁ h1 q₂ h2 hlt
    have ⟨h1e, h1l⟩ := (Finset.mem_filter.mp h1).2
    have ⟨h2e, h2l⟩ := (Finset.mem_filter.mp h2).2
    omega
  have h1 : ∑ q ∈ C₁, rArc q ≤ M := by
    refine hclass_bound C₁ (Finset.filter_subset _ _) ?_
    intro q₁ h1 q₂ h2 hlt
    have ⟨h1o, h1l⟩ := (Finset.mem_filter.mp h1).2
    have ⟨h2o, h2l⟩ := (Finset.mem_filter.mp h2).2
    omega
  have h2 : ∑ q ∈ C₂, rArc q ≤ M := by
    refine hclass_bound C₂ (Finset.filter_subset _ _) ?_
    intro q₁ h1 q₂ h2 hlt
    have h1l := (Finset.mem_filter.mp h1).2
    have h2l := (Finset.mem_filter.mp h2).2
    omega
  linarith

end VariationCore

section RationalCriticalPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem scalar_resolvent_rational {A : E →L[ℂ] E} {p : ℂ[X]} (heval : aeval A p = 0)
    (x : E) (y : StrongDual ℂ E) :
    ∃ P : ℂ[X], P.natDegree ≤ p.natDegree - 1 ∧
      ∀ z ∈ resolventSet ℂ A, p.eval z * y (resolvent A z x) = P.eval z := by
  set d := p.natDegree
  have hpow_diff : ∀ (k : ℕ) (z : ℂ),
      algebraMap ℂ (E →L[ℂ] E) (z ^ k) - A ^ k =
        (algebraMap ℂ (E →L[ℂ] E) z - A) *
          ∑ j ∈ Finset.range k, z ^ j • A ^ (k - 1 - j) := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hsub : ∀ j ∈ Finset.range k, z ^ j • A ^ (k - j) =
          (z ^ j • A ^ (k - 1 - j)) * A := by
        intro j hj
        have hj' : j < k := Finset.mem_range.mp hj
        rw [smul_mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega]
      have hsum_eq : ∑ j ∈ Finset.range k, z ^ j • A ^ (k - j) =
          (∑ j ∈ Finset.range k, z ^ j • A ^ (k - 1 - j)) * A := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hsub
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      rw [hsum_eq, ← mul_assoc, ← ih]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
        mul_smul_comm, mul_one, smul_smul, ← pow_succ', ← pow_succ]
      abel
  let B_op : ℕ → (E →L[ℂ] E) := fun j =>
    ∑ k ∈ (Finset.range (d + 1)).filter (fun k => j < k), p.coeff k • A ^ (k - 1 - j)
  let P : ℂ[X] := ∑ j ∈ Finset.range d, C (y (B_op j x)) * X ^ j
  refine ⟨P, ?_, ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    dsimp only [Function.comp_apply]
    have hj' : j < d := Finset.mem_range.mp hj
    have h1 : (C (y (B_op j x)) * X ^ j).natDegree ≤ (X ^ j : ℂ[X]).natDegree :=
      natDegree_C_mul_le _ _
    have h2 : (X ^ j : ℂ[X]).natDegree ≤ j := by simp
    omega
  · intro z hz
    have hkey : algebraMap ℂ (E →L[ℂ] E) (p.eval z) =
        (algebraMap ℂ (E →L[ℂ] E) z - A) * ∑ j ∈ Finset.range d, z ^ j • B_op j := by
      have h1 : algebraMap ℂ (E →L[ℂ] E) (p.eval z) =
          algebraMap ℂ (E →L[ℂ] E) (p.eval z) - aeval A p := by rw [heval, sub_zero]
      rw [h1, eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_self d),
        aeval_eq_sum_range' (n := d + 1) (Nat.lt_succ_self d),
        map_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (d + 1),
          algebraMap ℂ (E →L[ℂ] E) (p.coeff k * z ^ k) - p.coeff k • A ^ k =
            (algebraMap ℂ (E →L[ℂ] E) z - A) *
              ∑ j ∈ Finset.range k, (p.coeff k * z ^ j) • A ^ (k - 1 - j) := by
        intro k _
        rw [map_mul, Algebra.algebraMap_eq_smul_one (r := p.coeff k), smul_mul_assoc, one_mul,
          ← smul_sub, hpow_diff k z, ← mul_smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hswap : ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range k,
          (p.coeff k * z ^ j) • A ^ (k - 1 - j) =
          ∑ j ∈ Finset.range d, z ^ j • B_op j := by
        have hlhs : ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range k,
            (p.coeff k * z ^ j) • A ^ (k - 1 - j) =
            ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range d,
              if j < k then (p.coeff k * z ^ j) • A ^ (k - 1 - j) else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [B_op]
        rw [Finset.smul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, mul_comm]
      exact hswap
    have hmul := congrArg (fun T => resolvent A z * T) hkey
    have hinv_cancel : resolvent A z * (algebraMap ℂ (E →L[ℂ] E) z - A) = 1 :=
      Ring.inverse_mul_cancel _ hz
    rw [← mul_assoc, hinv_cancel, one_mul,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at hmul
    let L_ev : (E →L[ℂ] E) →L[ℂ] ℂ := y.comp (ContinuousLinearMap.apply ℂ E x)
    have happ := congrArg L_ev hmul
    rw [map_smul, map_sum, smul_eq_mul] at happ
    simp only [L_ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      map_smul, smul_eq_mul] at happ
    rw [happ]
    change _ = evalRingHom z P
    simp only [P, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Polynomial reciprocal conjugate `F^*(X) = ∑_{k=0}^M conj(F.coeff k) X^{M - k}`. -/
def polyConjRev (M : ℕ) (F : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (M + 1), C (starRingEnd ℂ (F.coeff k)) * X ^ (M - k)

theorem polyConjRev_natDegree_le (M : ℕ) (F : ℂ[X]) :
    (polyConjRev M F).natDegree ≤ M := by
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le M, fun k hk => ?_⟩
  dsimp only [Function.comp_apply]
  have h1 : (C (starRingEnd ℂ (F.coeff k)) * X ^ (M - k)).natDegree ≤ (X ^ (M - k) : ℂ[X]).natDegree :=
    natDegree_C_mul_le _ _
  have h2 : (X ^ (M - k) : ℂ[X]).natDegree ≤ M - k := by simp
  omega

theorem polyConjRev_eval_circle {M : ℕ} {F : ℂ[X]} (hdeg : F.natDegree ≤ M)
    {ω : ℂ} (hω : ‖ω‖ = 1) :
    (polyConjRev M F).eval ω = ω ^ M * starRingEnd ℂ (F.eval ω) := by
  have hω_ne : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; norm_num at hω
  have hconj_ω : starRingEnd ℂ ω = ω⁻¹ := by
    have hmul : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  rw [eval_eq_sum_range' (n := M + 1) (Nat.lt_succ_of_le hdeg), map_sum, Finset.mul_sum]
  change evalRingHom ω (polyConjRev M F) = _
  simp only [polyConjRev, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hconj_ω, inv_pow, ← mul_assoc, mul_comm (ω ^ M), mul_assoc,
    ← pow_sub_mul_pow ω hk', mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hω_ne), mul_one]

/-- When `Annihilated A m` (`1 ≤ m`) and `FiniteK A`, for any `α : ℝ` the projected scalar
resolvent `u_α(θ) = Re(e^{-i α} f(θ))` either has `u_α' ≡ 0`, or at most `4 m` occupied arcs. -/
theorem critical_points_occ_le {A : E →L[ℂ] E} {m Q : ℕ}
    (hfin : FiniteK A) (hann : Annihilated A m) (hm : 1 ≤ m) (hQ : 1 ≤ Q)
    {s : ℝ} (hs : 0 < s) (x : E) (y : StrongDual ℂ E) (α : ℝ) :
    let u' : ℝ → ℝ := fun θ =>
      (Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv A s x y θ).re
    let L := 2 * π / (Q : ℝ)
    let Z : Fin Q → Set ℝ := fun q =>
      {θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u' θ = 0}
    let Occ : Finset (Fin Q) := Finset.univ.filter (fun q => (Z q).Nonempty)
    (∀ θ, u' θ = 0) ∨ Occ.card ≤ 4 * m := by
  classical
  intro u' L Z Occ
  obtain ⟨p, hp0, hp_deg, hp_aeval, hp_no_root⟩ := hann.minimal
  set d := p.natDegree
  have hd_le_m : d ≤ m := hp_deg
  by_cases hd0 : d = 0
  · left
    intro θ
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hc0 : p.coeff 0 ≠ 0 := by intro h; rw [hpC, h, map_zero] at hp0; exact hp0 rfl
    rw [hpC] at hp_aeval
    have hsmul0 : (p.coeff 0) • (1 : E →L[ℂ] E) = 0 := by
      have h1 : algebraMap ℂ (E →L[ℂ] E) (p.coeff 0) = (p.coeff 0) • (1 : E →L[ℂ] E) :=
        Algebra.algebraMap_eq_smul_one (p.coeff 0)
      rw [← h1, ← Polynomial.aeval_C A (p.coeff 0)]
      exact hp_aeval
    have h1 : (1 : E →L[ℂ] E) = 0 := by
      have := congrArg (fun T => (p.coeff 0)⁻¹ • T) hsmul0
      simpa [smul_smul, inv_mul_cancel₀ hc0] using this
    have hres0 : ∀ z : ℂ, resolvent A z = 0 := fun z => by
      rw [← mul_one (resolvent A z), h1, mul_zero]
    simp [u', scalarResDeriv, hres0]
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  obtain ⟨P0, hP0_deg, hP0_eq⟩ := scalar_resolvent_rational hp_aeval x y
  set R : ℝ := 1 + s
  have hR_gt : 1 < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  let S_poly : ℂ[X] := C (R : ℂ) * X
  let P : ℂ[X] := P0.comp S_poly
  let Qp : ℂ[X] := p.comp S_poly
  have hS_deg : S_poly.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X.le
  have hP_deg : P.natDegree ≤ d - 1 := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ hS_deg |>.trans_eq (mul_one _)).trans hP0_deg
  have hQp_deg : Qp.natDegree ≤ d := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ hS_deg |>.trans_eq (mul_one _)).trans le_rfl
  have hQp_ne : ∀ ω : ℂ, ‖ω‖ = 1 → Qp.eval ω ≠ 0 := by
    intro ω hω
    rw [eval_comp]
    have hnorm : 1 < ‖S_poly.eval ω‖ := by
      simp only [S_poly, eval_mul, eval_C, eval_X, norm_mul, Complex.norm_of_nonneg hR_pos.le,
        hω, mul_one]
      exact hR_gt
    exact hp_no_root _ (hfin.regular ⟨_, hnorm⟩)
  let N : ℂ[X] := X * (derivative P * Qp - P * derivative Qp)
  let D : ℂ[X] := Qp ^ 2
  have hD_deg : D.natDegree ≤ 2 * d := by refine (natDegree_pow_le).trans ?_; omega
  have hN_deg : N.natDegree ≤ 2 * d - 1 := by
    have h1 : (derivative P * Qp).natDegree ≤ 2 * d - 2 := by
      by_cases hP' : derivative P = 0
      · simp [hP']
      · have hP_pos : 1 ≤ P.natDegree := by
          by_contra h0
          have hP0 : P.natDegree = 0 := by omega
          exact hP' (by rw [eq_C_of_natDegree_eq_zero hP0, derivative_C])
        have hdP := natDegree_derivative_le P
        exact natDegree_mul_le.trans (by omega)
    have h2 : (P * derivative Qp).natDegree ≤ 2 * d - 2 := by
      by_cases hQ' : derivative Qp = 0
      · simp [hQ']
      · have hdQ := natDegree_derivative_le Qp
        exact natDegree_mul_le.trans (by omega)
    have hsub : (derivative P * Qp - P * derivative Qp).natDegree ≤ 2 * d - 2 :=
      (natDegree_sub_le _ _).trans (max_le h1 h2)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]; omega
  have hf_eq : ∀ θ : ℝ, scalarRes A s x y θ =
      P.eval (Complex.exp ((θ : ℂ) * Complex.I)) /
        Qp.eval (Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    set ω := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hQne : Qp.eval ω ≠ 0 := hQp_ne ω hω_norm
    rw [eq_div_iff hQne, mul_comm]
    have hS : S_poly.eval ω = ((1 + s : ℝ) : ℂ) * ω := by simp [S_poly, R]
    have hmem : S_poly.eval ω ∈ resolventSet ℂ A := by
      rw [hS]
      have hnorm : 1 < ‖((1 + s : ℝ) : ℂ) * ω‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (by linarith), hω_norm, mul_one]; linarith
      exact hfin.regular ⟨_, hnorm⟩
    have := hP0_eq (S_poly.eval ω) hmem
    simpa [P, Qp, eval_comp, hS, scalarRes] using this
  have hderiv_eq : ∀ θ : ℝ, scalarResDeriv A s x y θ =
      Complex.I * N.eval (Complex.exp ((θ : ℂ) * Complex.I)) /
        D.eval (Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    set ω := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hQne : Qp.eval ω ≠ 0 := hQp_ne ω hω_norm
    have hω_deriv : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * ω) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      refine ((Complex.hasDerivAt_exp _).comp θ h1).congr_deriv ?_
      dsimp [ω]; ring
    have hP_d : HasDerivAt (fun t : ℝ => P.eval (Complex.exp ((t : ℂ) * Complex.I)))
        ((Complex.I * ω) * (derivative P).eval ω) θ := by
      simpa [Function.comp_def, smul_eq_mul] using (P.hasDerivAt ω).scomp θ hω_deriv
    have hQ_d : HasDerivAt (fun t : ℝ => Qp.eval (Complex.exp ((t : ℂ) * Complex.I)))
        ((Complex.I * ω) * (derivative Qp).eval ω) θ := by
      simpa [Function.comp_def, smul_eq_mul] using (Qp.hasDerivAt ω).scomp θ hω_deriv
    have hdiv_d : HasDerivAt (fun t : ℝ => P.eval (Complex.exp ((t : ℂ) * Complex.I)) /
        Qp.eval (Complex.exp ((t : ℂ) * Complex.I)))
        (((Complex.I * ω) * (derivative P).eval ω * Qp.eval ω -
          P.eval ω * ((Complex.I * ω) * (derivative Qp).eval ω)) / (Qp.eval ω) ^ 2) θ :=
      hP_d.div hQ_d hQne
    have hsame : (fun t : ℝ => P.eval (Complex.exp ((t : ℂ) * Complex.I)) /
        Qp.eval (Complex.exp ((t : ℂ) * Complex.I))) = scalarRes A s x y :=
      funext fun t => (hf_eq t).symm
    rw [hsame] at hdiv_d
    have huniq := (hasDerivAt_scalarRes hfin hs x y θ).unique hdiv_d
    rw [huniq]
    simp only [N, D, eval_mul, eval_X, eval_sub, eval_pow]
    ring
  set eNeg : ℂ := Complex.exp (-(α : ℂ) * Complex.I)
  set ePos : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hconj_eNeg : starRingEnd ℂ eNeg = ePos := by
    dsimp [eNeg, ePos]
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  let Ns : ℂ[X] := polyConjRev (2 * d) N
  let Ds : ℂ[X] := polyConjRev (2 * d) D
  let H : ℂ[X] := C eNeg * N * Ds - C ePos * Ns * D
  have hN_c0 : N.coeff 0 = 0 := by dsimp [N]; simp
  have hNs_c0 : Ns.coeff 0 = 0 := by
    dsimp [Ns, polyConjRev]
    change (Polynomial.lcoeff ℂ 0) (∑ k ∈ Finset.range (2 * d + 1), _) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    change (C (starRingEnd ℂ (N.coeff k)) * X ^ (2 * d - k)).coeff 0 = 0
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h0
    · have hk' : k = 2 * d := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
      rw [hk']
      have : N.coeff (2 * d) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
    · simp
  have hH_c0 : H.coeff 0 = 0 := by dsimp [H]; simp [mul_coeff_zero, hN_c0, hNs_c0]
  have hNs_deg : Ns.natDegree ≤ 2 * d - 1 := by
    dsimp [Ns, polyConjRev]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    dsimp only [Function.comp_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp [hN_c0]
    · have h1 : (C (starRingEnd ℂ (N.coeff k)) * X ^ (2 * d - k)).natDegree ≤
          (X ^ (2 * d - k) : ℂ[X]).natDegree := natDegree_C_mul_le _ _
      have h2 : (X ^ (2 * d - k) : ℂ[X]).natDegree ≤ 2 * d - k := by simp
      omega
  have hDs_deg : Ds.natDegree ≤ 2 * d := polyConjRev_natDegree_le (2 * d) D
  have hH_deg : H.natDegree ≤ 4 * d - 1 := by
    have h1 : (C eNeg * N * Ds).natDegree ≤ 4 * d - 1 := by
      refine natDegree_mul_le.trans ?_
      have h1a : (C eNeg * N).natDegree ≤ N.natDegree := natDegree_C_mul_le _ _
      omega
    have h2 : (C ePos * Ns * D).natDegree ≤ 4 * d - 1 := by
      refine natDegree_mul_le.trans ?_
      have h2a : (C ePos * Ns).natDegree ≤ Ns.natDegree := natDegree_C_mul_le _ _
      omega
    exact (natDegree_sub_le _ _).trans (max_le h1 h2)
  let H₁ : ℂ[X] := H.divX
  have hH_fac : X * H₁ = H := by
    have := X_mul_divX_add H
    rw [hH_c0, map_zero, add_zero] at this
    exact this
  have hH₁_deg : H₁.natDegree ≤ 4 * m - 2 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have hzero_iff : ∀ θ : ℝ, u' θ = 0 ↔ H₁.eval (Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
    intro θ
    set ω := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hD_ne : D.eval ω ≠ 0 := by
      dsimp [D]; rw [eval_pow]; exact pow_ne_zero 2 (hQp_ne ω hω_norm)
    have hNs_ev : Ns.eval ω = ω ^ (2 * d) * starRingEnd ℂ (N.eval ω) :=
      polyConjRev_eval_circle (hN_deg.trans (by omega)) hω_norm
    have hDs_ev : Ds.eval ω = ω ^ (2 * d) * starRingEnd ℂ (D.eval ω) :=
      polyConjRev_eval_circle hD_deg hω_norm
    have hDs_ne : Ds.eval ω ≠ 0 := by
      rw [hDs_ev]
      exact mul_ne_zero (pow_ne_zero _ hω_ne) ((map_ne_zero (starRingEnd ℂ)).mpr hD_ne)
    have h2u : (2 : ℂ) * ((u' θ : ℝ) : ℂ) =
        Complex.I * H.eval ω / (D.eval ω * Ds.eval ω) := by
      set w := eNeg * scalarResDeriv A s x y θ
      have hre : (2 : ℂ) * ((w.re : ℝ) : ℂ) = w + starRingEnd ℂ w := by
        rw [Complex.add_conj w]; push_cast; ring
      change (2 : ℂ) * ((w.re : ℝ) : ℂ) = _
      rw [hre]
      have hw_eq : w = Complex.I * (eNeg * N.eval ω / D.eval ω) := by
        dsimp [w]; rw [hderiv_eq θ]; ring
      have hw_conj : starRingEnd ℂ w =
          -Complex.I * (ePos * Ns.eval ω / Ds.eval ω) := by
        rw [hw_eq, map_mul, Complex.conj_I, map_div₀, map_mul, hconj_eNeg]
        have hfrac : starRingEnd ℂ (N.eval ω) / starRingEnd ℂ (D.eval ω) =
            Ns.eval ω / Ds.eval ω := by
          rw [hNs_ev, hDs_ev, mul_div_mul_left _ _ (pow_ne_zero _ hω_ne)]
        rw [mul_div_assoc, hfrac, mul_div_assoc]
      rw [hw_conj, hw_eq]
      simp only [H, eval_sub, eval_mul, eval_C]
      field_simp [hD_ne, hDs_ne]
      ring
    constructor
    · intro hu0
      rw [hu0, Complex.ofReal_zero, mul_zero] at h2u
      have hnum0 : Complex.I * H.eval ω = 0 :=
        (div_eq_zero_iff.mp h2u.symm).resolve_right (mul_ne_zero hD_ne hDs_ne)
      have hH0 : H.eval ω = 0 := (mul_eq_zero.mp hnum0).resolve_left Complex.I_ne_zero
      rw [← hH_fac, eval_mul, eval_X] at hH0
      exact (mul_eq_zero.mp hH0).resolve_left hω_ne
    · intro hH₁0
      have hH0 : H.eval ω = 0 := by rw [← hH_fac, eval_mul, eval_X, hH₁0, mul_zero]
      rw [hH0, mul_zero, zero_div] at h2u
      have hu_c : ((u' θ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h2u).resolve_left two_ne_zero
      exact Complex.ofReal_eq_zero.mp hu_c
  by_cases hH₁_zero : H₁ = 0
  · left; intro θ; exact (hzero_iff θ).mpr (by rw [hH₁_zero, eval_zero])
  · right
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hQL : (Q : ℝ) * L = 2 * π := mul_div_cancel₀ (2 * π) hQ_pos.ne'
    have hL_pos : 0 < L := div_pos (mul_pos two_pos pi_pos) hQ_pos
    choose θWit hθWit using fun (q : {x // x ∈ Occ}) => (Finset.mem_filter.mp q.property).2
    let fRoot : {x // x ∈ Occ} → ℂ := fun q => Complex.exp ((θWit q : ℂ) * Complex.I)
    have hfRoot_mem : ∀ q : {x // x ∈ Occ}, fRoot q ∈ H₁.roots.toFinset := fun q => by
      rw [Multiset.mem_toFinset, mem_roots hH₁_zero]
      exact (hzero_iff (θWit q)).mp (hθWit q).2
    have hfRoot_inj : Function.Injective fRoot := by
      intro q₁ q₂ heq
      have h1_mem := (hθWit q₁).1
      have h2_mem := (hθWit q₂).1
      have h1_nn : 0 ≤ θWit q₁ := (mul_nonneg (Nat.cast_nonneg _) hL_pos.le).trans h1_mem.1
      have h2_nn : 0 ≤ θWit q₂ := (mul_nonneg (Nat.cast_nonneg _) hL_pos.le).trans h2_mem.1
      have h1_lt : θWit q₁ < 2 * π := by
        have hle : ((q₁.val.val : ℝ) + 1) ≤ (Q : ℝ) := by exact_mod_cast q₁.val.isLt
        exact h1_mem.2.trans_le ((mul_le_mul_of_nonneg_right hle hL_pos.le).trans_eq hQL)
      have h2_lt : θWit q₂ < 2 * π := by
        have hle : ((q₂.val.val : ℝ) + 1) ≤ (Q : ℝ) := by exact_mod_cast q₂.val.isLt
        exact h2_mem.2.trans_le ((mul_le_mul_of_nonneg_right hle hL_pos.le).trans_eq hQL)
      have hexp_diff : Complex.exp (((θWit q₁ - θWit q₂ : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast
        rw [sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
        exact heq
      rw [Complex.exp_eq_one_iff] at hexp_diff
      obtain ⟨k, hk⟩ := hexp_diff
      have hreal : θWit q₁ - θWit q₂ = (k : ℝ) * (2 * π) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h1 : ((θWit q₁ - θWit q₂ : ℝ) : ℂ) = ((k : ℝ) * (2 * π) : ℝ) := by
          have hk' : ((θWit q₁ - θWit q₂ : ℝ) : ℂ) * Complex.I =
              (((k : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
            push_cast at hk ⊢; linear_combination hk
          exact mul_right_cancel₀ hI hk'
        exact Complex.ofReal_injective h1
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hkn | hkp
        · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          nlinarith [pi_pos]
        · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith [pi_pos]
      have hθ_eq : θWit q₁ = θWit q₂ := by rw [hk0] at hreal; simp at hreal; linarith
      have hq_eq : q₁.val.val = q₂.val.val := by
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · have hle : ((q₁.val.val : ℝ) + 1) ≤ (q₂.val.val : ℝ) := by exact_mod_cast hlt
          have h1 : (((q₁.val.val : ℝ) + 1) * L) ≤ ((q₂.val.val : ℝ) * L) :=
            mul_le_mul_of_nonneg_right hle hL_pos.le
          linarith [h1_mem.2, h2_mem.1]
        · have hle : ((q₂.val.val : ℝ) + 1) ≤ (q₁.val.val : ℝ) := by exact_mod_cast hgt
          have h1 : (((q₂.val.val : ℝ) + 1) * L) ≤ ((q₁.val.val : ℝ) * L) :=
            mul_le_mul_of_nonneg_right hle hL_pos.le
          linarith [h2_mem.2, h1_mem.1]
      exact Subtype.ext (Fin.ext hq_eq)
    have hcard_le : Occ.card ≤ H₁.roots.toFinset.card := by
      have h1 : (Occ.attach.image fRoot).card = Occ.card := by
        rw [Finset.card_image_of_injective _ hfRoot_inj, Finset.card_attach]
      rw [← h1]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
      exact hfRoot_mem q
    have hroots_le : H₁.roots.toFinset.card ≤ H₁.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' H₁)
    omega

end RationalCriticalPoints

end ExactKreiss
