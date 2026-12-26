import Conjectures.Erdos349Completeness.Algebraic
import Mathlib.Data.Nat.Dist

/-!
# Countably many exceptional parameters

The floors and the nearest integers to `a n * y` are determined by a finite code, which gives
countability of the parameters with a spectral angle of large order.
-/

open Filter Topology

namespace Erdos349

private lemma term_ratio_limits {t α : ℝ} (ht : 0 < t) (hα : 1 < α) :
    Tendsto (fun n => (term t α n : ℝ) / α ^ (n + 1)) atTop (𝓝 t) ∧
      Tendsto (fun n => (term t α (n + 1) : ℝ) / term t α n) atTop (𝓝 α) := by
  have hα0 : 0 < α := by linarith
  have h1 : Tendsto (fun n => (term t α n : ℝ) / α ^ (n + 1)) atTop (𝓝 t) := by
    have h2 : Tendsto (fun n : ℕ => (α ^ (n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop_atTop_of_one_lt hα).comp (tendsto_add_atTop_nat 1))
    have h3 : Tendsto (fun n : ℕ => t - (α ^ (n + 1))⁻¹) atTop (𝓝 t) := by
      simpa using h2.const_sub t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have h := term_bounds ht hα0.le n
      have h4 : 0 < α ^ (n + 1) := pow_pos hα0 _
      rw [le_div_iff₀ h4, sub_mul, inv_mul_cancel₀ h4.ne']
      linarith [h.2]
    · rw [div_le_iff₀ (pow_pos hα0 _)]
      exact (term_bounds ht hα0.le n).1
  refine ⟨h1, ?_⟩
  have h2 := ((h1.comp (tendsto_add_atTop_nat 1)).div h1 ht.ne').const_mul α
  rw [div_self ht.ne', mul_one] at h2
  refine h2.congr fun n => ?_
  simp only [Pi.div_apply, Function.comp]
  have h3 : α ^ (n + 1) ≠ 0 := (pow_pos hα0 _).ne'
  rw [pow_succ α (n + 1)]
  field_simp

/-- The abstract uniqueness argument: if five consecutive common floors determine the next
floor up to an error of `J`, only countably many parameters carry a spectral angle of order
larger than `J`. -/
lemma countable_of_step (S : Set (ℝ × ℝ)) (J : ℕ)
    (hS : ∀ p ∈ S, 1 < p.1 ∧ p.1 ^ 3 < p.1 + 1 ∧ 0 < p.2)
    (hstep : ∀ p ∈ S, ∀ q ∈ S, ∀ m, 5 ≤ m →
      (∀ i, m - 4 ≤ i → i ≤ m → term p.2 p.1 i = term q.2 q.1 i) →
      Nat.dist (term p.2 p.1 (m + 1)) (term q.2 q.1 (m + 1)) ≤ J) :
    {x : (ℝ × ℝ) × UnitAddCircle | x.1 ∈ S ∧
      Tendsto (fun n => ‖term x.1.2 x.1.1 n • x.2‖) atTop (𝓝 0) ∧
      ∀ j ∈ Finset.Icc 1 J, j • x.2 ≠ 0}.Countable := by
  classical
  set E := {x : (ℝ × ℝ) × UnitAddCircle | x.1 ∈ S ∧
      Tendsto (fun n => ‖term x.1.2 x.1.1 n • x.2‖) atTop (𝓝 0) ∧
      ∀ j ∈ Finset.Icc 1 J, j • x.2 ≠ 0} with hE
  set a : (ℝ × ℝ) × UnitAddCircle → ℕ → ℕ := fun x => term x.1.2 x.1.1 with ha
  have hcode : ∀ x ∈ E, ∃ p N : ℕ, 0 < p ∧ 5 ≤ N ∧
      (∀ j ∈ Finset.Icc 1 J, 1 / (p : ℝ) ≤ ‖j • x.2‖) ∧
      ∀ n, N ≤ n → 0 < a x n ∧ a x (n + 1) ≤ 2 * a x n ∧ ‖a x n • x.2‖ < 1 / (8 * p) := by
    intro x hx
    obtain ⟨hxS, hlim, hne⟩ := hx
    obtain ⟨hα, hρ, ht⟩ := hS _ hxS
    have hα2 : x.1.1 < 2 := by
      by_contra h
      push Not at h
      have : 4 * x.1.1 ≤ x.1.1 ^ 3 := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h 2)
          (show 0 ≤ x.1.1 by linarith)
        rw [pow_succ]
        linarith
      linarith
    have h1 : ∀ᶠ p : ℕ in atTop, ∀ j ∈ (↑(Finset.Icc 1 J) : Set ℕ), 1 / (p : ℝ) ≤ ‖j • x.2‖ := by
      rw [eventually_all_finite (Finset.finite_toSet _)]
      intro j hj
      have h2 : 0 < ‖j • x.2‖ := norm_pos_iff.2 (hne j hj)
      exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const h2
    obtain ⟨p, hp, hp0⟩ := (h1.and (eventually_gt_atTop 0)).exists
    have h3 : (0 : ℝ) < 1 / (8 * p) := by
      have : (0 : ℝ) < p := by exact_mod_cast hp0
      positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (((term_eventually ht hα hα2).and (hlim.eventually_lt_const h3)).and (eventually_ge_atTop 5))
    refine ⟨p, N, hp0, (hN N le_rfl).2, fun j hj => hp j hj, fun n hn => ?_⟩
    obtain ⟨⟨⟨h4, -, h5⟩, h6⟩, -⟩ := hN n hn
    refine ⟨h4, ?_, h6⟩
    simp only [ha]
    exact_mod_cast h5
  choose! p N hp0 hN5 hsep hN using hcode
  choose y hy using fun θ : UnitAddCircle => exists_rep θ
  set ℓ : (ℝ × ℝ) × UnitAddCircle → ℕ → ℤ := fun x n => round ((a x n : ℝ) * y x.2) with hℓ
  have hdist : ∀ x n, |(a x n : ℝ) * y x.2 - ℓ x n| = ‖a x n • x.2‖ := by
    intro x n
    have h1 : a x n • x.2 = (((a x n : ℝ) * y x.2 : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← (hy x.2).1]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    rw [h1, UnitAddCircle.norm_eq]
  refine Set.MapsTo.countable_of_injOn
    (f := fun x => (p x, N x, (fun i : Fin 5 => a x (N x + i)), ℓ x (N x + 4)))
    (t := Set.univ) (Set.mapsTo_univ _ _) (fun x hx x' hx' h => ?_) Set.countable_univ
  simp only [Prod.mk.injEq] at h
  obtain ⟨hpp, hNN, hfl, hll⟩ := h
  set M := N x with hM
  rw [← hNN] at hfl hll
  set q := p x with hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp0 x hx
  have hinit : ∀ i, M ≤ i → i ≤ M + 4 → a x i = a x' i := by
    intro i h1 h2
    have h3 := congrFun hfl ⟨i - M, by omega⟩
    simp only at h3
    rwa [Nat.add_sub_cancel' h1] at h3
  have hind : ∀ m, M + 4 ≤ m → (∀ i, M ≤ i → i ≤ m → a x i = a x' i) ∧ ℓ x m = ℓ x' m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hinit, hll⟩
    | succ m hm ih =>
      obtain ⟨hfloor, hint⟩ := ih
      have h5 := hN5 x hx
      rw [← hM] at h5
      have hJ : Nat.dist (a x (m + 1)) (a x' (m + 1)) ≤ J :=
        hstep x.1 hx.1 x'.1 hx'.1 m (by omega) fun i h1 h2 => hfloor i (by omega) h2
      obtain ⟨hpos, -, hnm⟩ := hN x hx m (by omega)
      obtain ⟨-, -, hnm'⟩ := hN x' hx' m (by omega)
      obtain ⟨-, -, hn1⟩ := hN x hx (m + 1) (by omega)
      obtain ⟨-, h2', hn1'⟩ := hN x' hx' (m + 1) (by omega)
      obtain ⟨-, h2'', -⟩ := hN x' hx' m (by omega)
      rw [← hq] at hnm hn1
      rw [← hpp] at hnm' hn1'
      rw [← hfloor m (by omega) le_rfl] at h2'' hnm'
      have e1 := hdist x m
      have e2 := hdist x' m
      have e3 := hdist x (m + 1)
      have e4 := hdist x' (m + 1)
      rw [← hfloor m (by omega) le_rfl, ← hint] at e2
      set A : ℝ := (a x m : ℝ) with hA
      set B : ℝ := (a x (m + 1) : ℝ) with hB
      set B' : ℝ := (a x' (m + 1) : ℝ) with hB'
      have hA0 : 0 < A := by
        rw [hA]
        exact_mod_cast hpos
      have hB'0 : 0 ≤ B' := by
        rw [hB']
        positivity
      have hB'A : B' ≤ 2 * A := by
        rw [hB', hA]
        exact_mod_cast h2''
      set δ := y x.2 - y x'.2 with hδ
      have hAδ : A * |δ| < 2 * (1 / (8 * q)) := by
        have h1 : A * |δ| = |(A * y x.2 - ℓ x m) - (A * y x'.2 - ℓ x m)| := by
          rw [show (A * y x.2 - ℓ x m) - (A * y x'.2 - ℓ x m) = A * δ by rw [hδ]; ring,
            abs_mul, abs_of_pos hA0]
        rw [h1]
        refine lt_of_le_of_lt (abs_sub _ _) ?_
        rw [e1, e2]
        linarith
      have hB'δ : |B' * δ| < 4 * (1 / (8 * q)) := by
        rw [abs_mul, abs_of_nonneg hB'0]
        have h1 := mul_le_mul_of_nonneg_right hB'A (abs_nonneg δ)
        linarith
      have hsame : a x (m + 1) = a x' (m + 1) := by
        by_contra hne
        set j := Nat.dist (a x (m + 1)) (a x' (m + 1)) with hj
        have hj1 : j ∈ Finset.Icc 1 J :=
          Finset.mem_Icc.2 ⟨Nat.dist_pos_of_ne hne, hJ⟩
        have h1 := hsep x hx j hj1
        rw [← hq] at h1
        have hz : |(B - B') * y x.2 - ((ℓ x (m + 1) - ℓ x' (m + 1) : ℤ) : ℝ)|
            < 6 * (1 / (8 * q)) := by
          have h2 : (B - B') * y x.2 - ((ℓ x (m + 1) - ℓ x' (m + 1) : ℤ) : ℝ)
              = (B * y x.2 - ℓ x (m + 1)) - (B' * y x'.2 - ℓ x' (m + 1)) - B' * δ := by
            rw [hδ]
            push_cast
            ring
          rw [h2]
          refine lt_of_le_of_lt (abs_sub _ _) ?_
          have h3 := abs_sub (B * y x.2 - ℓ x (m + 1)) (B' * y x'.2 - ℓ x' (m + 1))
          linarith
        have h4 : ‖(((B - B') * y x.2 : ℝ) : UnitAddCircle)‖ < 6 * (1 / (8 * q)) := by
          rw [UnitAddCircle.norm_eq]
          exact lt_of_le_of_lt (round_le _ _) hz
        have h5 : ‖j • x.2‖ = ‖(((B - B') * y x.2 : ℝ) : UnitAddCircle)‖ := by
          have h6 : (((B - B') * y x.2 : ℝ) : UnitAddCircle)
              = a x (m + 1) • x.2 - a x' (m + 1) • x.2 := by
            conv_rhs => rw [← (hy x.2).1]
            rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub, nsmul_eq_mul,
              nsmul_eq_mul, sub_mul]
          rw [h6]
          rcases le_total (a x (m + 1)) (a x' (m + 1)) with h7 | h7
          · rw [hj, Nat.dist_eq_sub_of_le h7, ← norm_neg (_ - _), neg_sub, sub_nsmul _ h7,
              sub_eq_add_neg]
          · rw [hj, Nat.dist_eq_sub_of_le_right h7, sub_nsmul _ h7, sub_eq_add_neg]
        rw [h5] at h1
        have h8 : 6 * (1 / (8 * (q : ℝ))) ≤ 1 / q := by
          rw [show 6 * (1 / (8 * (q : ℝ))) = 3 / 4 * (1 / q) by ring]
          have : (0 : ℝ) ≤ 1 / q := by positivity
          linarith
        linarith
      refine ⟨fun i h1 h2 => ?_, ?_⟩
      · rcases Nat.le_succ_iff.1 h2 with h3 | h3
        · exact hfloor i h1 h3
        · rw [h3]
          exact hsame
      · have hBB : B' = B := by rw [hB, hB', hsame]
        have h1 : |((ℓ x (m + 1) : ℝ) - ℓ x' (m + 1))| < 1 := by
          have h2 : (ℓ x (m + 1) : ℝ) - ℓ x' (m + 1)
              = (B' * y x'.2 - ℓ x' (m + 1)) - (B * y x.2 - ℓ x (m + 1)) + B' * δ := by
            rw [hBB, hδ]
            ring
          rw [h2]
          refine lt_of_le_of_lt (abs_add_le _ _) ?_
          have h3 := abs_sub (B' * y x'.2 - ℓ x' (m + 1)) (B * y x.2 - ℓ x (m + 1))
          have h4 : (1 : ℝ) / (8 * q) ≤ 1 / 8 := by
            have h5 : (1 : ℝ) ≤ q := by exact_mod_cast hp0 x hx
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have h2 : |ℓ x (m + 1) - ℓ x' (m + 1)| < 1 := by exact_mod_cast h1
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)
  have hev : ∀ᶠ n in atTop, a x n = a x' n ∧ ℓ x n = ℓ x' n := by
    refine eventually_atTop.2 ⟨M + 4, fun n hn => ?_⟩
    exact ⟨(hind n hn).1 n (by omega) le_rfl, (hind n hn).2⟩
  obtain ⟨hα, -, ht⟩ := hS _ hx.1
  obtain ⟨hα', -, ht'⟩ := hS _ hx'.1
  have h1 := term_ratio_limits ht hα
  have h2 := term_ratio_limits ht' hα'
  have hαα : x.1.1 = x'.1.1 := by
    refine tendsto_nhds_unique h1.2 (h2.2.congr' ?_)
    filter_upwards [hev, (tendsto_add_atTop_nat 1).eventually hev] with n h3 h4
    simp only [ha] at h3 h4
    rw [h3.1, h4.1]
  have htt : x.1.2 = x'.1.2 := by
    refine tendsto_nhds_unique h1.1 (h2.1.congr' ?_)
    filter_upwards [hev] with n h3
    simp only [ha] at h3
    rw [h3.1, hαα]
  have hyy : y x.2 = y x'.2 := by
    have htop : Tendsto (fun n => (a x n : ℝ)) atTop atTop := by
      have hα0 : 0 < x.1.1 := by linarith
      have h3 : Tendsto (fun n => x.1.2 * x.1.1 ^ (n + 1) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1)
          (((tendsto_pow_atTop_atTop_of_one_lt hα).comp (tendsto_add_atTop_nat 1)).const_mul_atTop ht)
      refine tendsto_atTop_mono (fun n => ?_) h3
      have := (term_bounds ht hα0.le n).2
      simp only [ha]
      linarith
    have hlim : ∀ z ∈ E, Tendsto (fun n => (a z n : ℝ)) atTop atTop →
        Tendsto (fun n => (ℓ z n : ℝ) / a z n) atTop (𝓝 (y z.2)) := by
      intro z _ hz
      have h3 : Tendsto (fun n => y z.2 - (ℓ z n : ℝ) / a z n) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n => (a z n : ℝ)⁻¹) ?_
          (tendsto_inv_atTop_zero.comp hz)
        filter_upwards [hz.eventually_gt_atTop 0] with n hn
        have h4 : y z.2 - (ℓ z n : ℝ) / a z n = ((a z n : ℝ) * y z.2 - ℓ z n) / a z n := by
          field_simp
        have h5 : |(a z n : ℝ) * y z.2 - ℓ z n| ≤ 1 := by
          have h6 := abs_sub_round ((a z n : ℝ) * y z.2)
          exact h6.trans (by norm_num)
        rw [h4, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hn.le) h5
      have h7 := h3.const_sub (y z.2)
      simpa using h7
    have htop' : Tendsto (fun n => (a x' n : ℝ)) atTop atTop :=
      htop.congr' (hev.mono fun n hn => by rw [hn.1])
    refine tendsto_nhds_unique (hlim x hx htop) ((hlim x' hx' htop').congr' ?_)
    exact hev.mono fun n hn => by simp only [hn.1, hn.2]
  refine Prod.ext (Prod.ext hαα htt) ?_
  rw [← (hy x.2).1, ← (hy x'.2).1, hyy]

private lemma dist_le_of_floor {t α t' α' : ℝ} (ht : 0 < t) (hα : 0 ≤ α) (ht' : 0 < t')
    (hα' : 0 ≤ α') {n J : ℕ} {B : ℝ}
    (h : |t * α ^ (n + 1) - t' * α' ^ (n + 1)| < B) (hB : B ≤ J) :
    Nat.dist (term t α n) (term t' α' n) ≤ J := by
  have h1 := term_bounds ht hα n
  have h2 := term_bounds ht' hα' n
  rw [abs_lt] at h
  have h3 : (term t α n : ℝ) < term t' α' n + J + 1 := by linarith [h1.1, h2.2]
  have h4 : (term t' α' n : ℝ) < term t α n + J + 1 := by linarith [h2.1, h1.2]
  have h5 : term t α n < term t' α' n + J + 1 := by exact_mod_cast h3
  have h6 : term t' α' n < term t α n + J + 1 := by exact_mod_cast h4
  rw [Nat.dist]
  omega

private lemma abs_sub_lt_one_of_term_eq {t α t' α' : ℝ} (ht : 0 < t) (hα : 0 ≤ α) (ht' : 0 < t')
    (hα' : 0 ≤ α') {n : ℕ} (h : term t α n = term t' α' n) :
    |t * α ^ (n + 1) - t' * α' ^ (n + 1)| < 1 := by
  have h1 := term_bounds ht hα n
  have h2 := term_bounds ht' hα' n
  rw [h] at h1
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma lt_four_thirds {α : ℝ} (h1 : 1 < α) (hρ : α ^ 3 < α + 1) : α < 4 / 3 := by
  by_contra h
  push Not at h
  have h2 : (4 / 3 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  have h3 : α * ((4 / 3 : ℝ) ^ 2) ≤ α * α ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  rw [show α * α ^ 2 = α ^ 3 by ring] at h3
  linarith

private lemma step_general {t α t' α' : ℝ} (ht : 0 < t) (h1 : 1 < α) (hρ : α ^ 3 < α + 1)
    (ht' : 0 < t') (h1' : 1 < α') (hle : α' ≤ α) {m : ℕ} (hm : 5 ≤ m)
    (hfl : ∀ i, m - 4 ≤ i → i ≤ m → term t α i = term t' α' i) :
    |t * α ^ (m + 1 + 1) - t' * α' ^ (m + 1 + 1)| < 3 := by
  have hα0 : 0 ≤ α := by linarith
  have hα0' : 0 < α' := by linarith
  have hx := lt_four_thirds h1 hρ
  have hUm := abs_sub_lt_one_of_term_eq ht hα0 ht' hα0'.le (hfl m (by omega) le_rfl)
  have hUk := abs_sub_lt_one_of_term_eq ht hα0 ht' hα0'.le (hfl (m - 4) le_rfl (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [show k + 4 - 4 = k by omega] at hUk
  set V := α ^ 3 + α ^ 2 * α' + α * α' ^ 2 + α' ^ 3 with hV
  have hV0 : 0 < V := by positivity
  have hV4 : 4 * α' ^ 3 ≤ V := by
    have h3 : α' ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ hα0'.le hle 3
    have h4 : α' ^ 2 * α' ≤ α ^ 2 * α' :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα0'.le hle 2) hα0'.le
    have h5 : α' * α' ^ 2 ≤ α * α' ^ 2 := mul_le_mul_of_nonneg_right hle (by positivity)
    rw [hV]
    nlinarith
  set U := t * α ^ (k + 4 + 1) - t' * α' ^ (k + 4 + 1) with hU
  set W := t * α ^ (k + 1) - t' * α' ^ (k + 1) with hW
  have hid : t * α ^ (k + 4 + 1 + 1) - t' * α' ^ (k + 4 + 1 + 1)
      = (α + α' ^ 4 / V) * U - α ^ 4 * α' ^ 4 / V * W := by
    have h2 : V * (t * α ^ (k + 4 + 1 + 1) - t' * α' ^ (k + 4 + 1 + 1))
        = (α * V + α' ^ 4) * U - α ^ 4 * α' ^ 4 * W := by
      rw [hU, hW, hV]
      ring
    have h3 := hV0.ne'
    field_simp
    linear_combination h2
  rw [hid]
  have hc1 : α' ^ 4 / V ≤ α' / 4 := by
    rw [div_le_iff₀ hV0]
    have := mul_le_mul_of_nonneg_left hV4 (show 0 ≤ α' / 4 by positivity)
    nlinarith
  have hc2 : α ^ 4 * α' ^ 4 / V ≤ α ^ 4 * (α' / 4) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc1 (by positivity)
  have hc0 : 0 ≤ α + α' ^ 4 / V := add_nonneg hα0 (by positivity)
  have hc3 : 0 ≤ α ^ 4 * α' ^ 4 / V := by positivity
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hc3]
  have h4 := mul_le_mul_of_nonneg_left hUm.le hc0
  have h5 := mul_le_mul_of_nonneg_left hUk.le hc3
  have h6 : α ^ 4 ≤ (4 / 3) ^ 4 := pow_le_pow_left₀ hα0 hx.le 4
  have h7 : α' ≤ 4 / 3 := hle.trans hx.le
  have h8 : α ^ 4 * (α' / 4) ≤ (4 / 3) ^ 4 * ((4 / 3) / 4) :=
    mul_le_mul h6 (by linarith) (by positivity) (by positivity)
  have h9 : ((4 : ℝ) / 3) ^ 4 * ((4 / 3) / 4) = 256 / 243 := by norm_num
  linarith

/-- Outside countably many pairs the spectrum is `6`-torsion. -/
theorem countable_exceptions_six :
    {p : ℝ × ℝ | 1 < p.1 ∧ p.1 ^ 3 < p.1 + 1 ∧ 0 < p.2 ∧
      ∃ θ, InSpec 1 (term p.2 p.1) Set.univ θ ∧ 6 • θ ≠ 0}.Countable := by
  set S : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.1 ^ 3 < p.1 + 1 ∧ 0 < p.2} with hS
  have h := countable_of_step S 3 (fun p hp => hp) (by
    intro p hp q hq m hm hfl
    obtain ⟨h1, hρ, ht⟩ := hp
    obtain ⟨h1', hρ', ht'⟩ := hq
    rcases le_total q.1 p.1 with hle | hle
    · exact dist_le_of_floor ht (by linarith) ht' (by linarith)
        (step_general ht h1 hρ ht' h1' hle hm hfl) (by norm_num)
    · rw [Nat.dist_comm]
      exact dist_le_of_floor ht' (by linarith) ht (by linarith)
        (step_general ht' h1' hρ' ht h1 hle hm fun i a b => (hfl i a b).symm) (by norm_num))
  refine (h.image Prod.fst).mono fun p hp => ?_
  obtain ⟨h1, hρ, ht, θ, hθ, h6⟩ := hp
  refine ⟨(p, θ), ⟨⟨h1, hρ, ht⟩, ?_, fun j hj h0 => h6 ?_⟩, rfl⟩
  · have := Summable.tendsto_atTop_zero
      (f := Set.univ.indicator fun n => ‖term p.2 p.1 n • θ‖ ^ 1) hθ
    simpa using this
  · rw [Finset.mem_Icc] at hj
    have h3 : j ∣ 6 := by
      obtain ⟨h4, h5⟩ := hj
      interval_cases j <;> decide
    obtain ⟨k, hk⟩ := h3
    change j • θ = 0 at h0
    rw [hk, mul_comm, mul_smul, h0, smul_zero]

/-- On a set of parameters where the next floor is determined up to `2`, outside countably
many of them the spectrum is `2`-torsion. -/
private lemma countable_exceptions_two (S : Set (ℝ × ℝ))
    (hS : ∀ p ∈ S, 1 < p.1 ∧ p.1 ^ 3 < p.1 + 1 ∧ 0 < p.2)
    (hstep : ∀ p ∈ S, ∀ q ∈ S, ∀ m, 5 ≤ m →
      (∀ i, m - 4 ≤ i → i ≤ m → term p.2 p.1 i = term q.2 q.1 i) →
      Nat.dist (term p.2 p.1 (m + 1)) (term q.2 q.1 (m + 1)) ≤ 2) :
    {p : ℝ × ℝ | p ∈ S ∧ ∃ θ, InSpec 1 (term p.2 p.1) Set.univ θ ∧ 2 • θ ≠ 0}.Countable := by
  have h := countable_of_step S 2 hS hstep
  refine (h.image Prod.fst).mono fun p hp => ?_
  obtain ⟨hpS, θ, hθ, h2⟩ := hp
  refine ⟨(p, θ), ⟨hpS, ?_, fun j hj h0 => h2 ?_⟩, rfl⟩
  · have := Summable.tendsto_atTop_zero
      (f := Set.univ.indicator fun n => ‖term p.2 p.1 n • θ‖ ^ 1) hθ
    simpa using this
  · rw [Finset.mem_Icc] at hj
    have h3 : j ∣ 2 := by
      obtain ⟨h4, h5⟩ := hj
      interval_cases j <;> decide
    obtain ⟨k, hk⟩ := h3
    change j • θ = 0 at h0
    rw [hk, mul_comm, mul_smul, h0, smul_zero]

/-- For a fixed base, outside countably many multipliers the spectrum is `2`-torsion. -/
theorem countable_exceptions_base {α : ℝ} (h1 : 1 < α) (hρ : α ^ 3 < α + 1) :
    {t : ℝ | 0 < t ∧ ∃ θ, InSpec 1 (term t α) Set.univ θ ∧ 2 • θ ≠ 0}.Countable := by
  have h := countable_exceptions_two {p | p.1 = α ∧ 0 < p.2}
    (fun p hp => ⟨hp.1 ▸ h1, hp.1 ▸ hρ, hp.2⟩) (by
    rintro ⟨x, t⟩ ⟨rfl, ht⟩ ⟨x', t'⟩ ⟨rfl, ht'⟩ m hm hfl
    have hx0 : 0 ≤ x' := by linarith
    have hU := abs_sub_lt_one_of_term_eq ht hx0 ht' hx0 (hfl m (by omega) le_rfl)
    refine dist_le_of_floor ht hx0 ht' hx0 (B := 2) ?_ (by norm_num)
    have h2 : t * x' ^ (m + 1 + 1) - t' * x' ^ (m + 1 + 1)
        = x' * (t * x' ^ (m + 1) - t' * x' ^ (m + 1)) := by ring
    dsimp only at hU ⊢
    rw [h2, abs_mul, abs_of_nonneg hx0]
    have h3 := mul_le_mul_of_nonneg_left hU.le hx0
    linarith [lt_four_thirds h1 hρ])
  refine (h.image Prod.snd).mono fun t ht => ?_
  exact ⟨(α, t), ⟨⟨rfl, ht.1⟩, ht.2⟩, rfl⟩

/-- A mean value inequality for the ratio of consecutive differences. -/
private lemma diff_ratio {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (m : ℕ) :
    (m : ℝ) * (x ^ (m + 1) - y ^ (m + 1)) ≤ (m + 1) * x * (x ^ m - y ^ m) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, 1 ≤ z ∧ x = z * y :=
    ⟨x / y, (one_le_div hy).2 hyx, (div_mul_cancel₀ x hy.ne').symm⟩
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ z - 1 by linarith) (m + 1)
  rw [add_sub_cancel] at h1
  push_cast at h1
  have h2 : 0 ≤ y ^ (m + 1) * (z ^ (m + 1) - (1 + (m + 1) * (z - 1))) :=
    mul_nonneg (pow_nonneg hy.le _) (by linarith)
  have h3 : (m + 1) * (z * y) * ((z * y) ^ m - y ^ m)
      - m * ((z * y) ^ (m + 1) - y ^ (m + 1))
      = y ^ (m + 1) * (z ^ (m + 1) - (1 + (m + 1) * (z - 1))) := by
    rw [mul_pow, mul_pow, pow_succ z, pow_succ y]
    ring
  linarith

private lemma step_multiplier {t α α' : ℝ} (ht : 0 < t) (h1 : 1 < α) (hρ : α ^ 3 < α + 1)
    (h1' : 1 < α') (hle : α' ≤ α) {m : ℕ} (hm : 5 ≤ m)
    (hfl : term t α m = term t α' m) :
    |t * α ^ (m + 1 + 1) - t * α' ^ (m + 1 + 1)| < 2 := by
  have hα0 : 0 ≤ α := by linarith
  have hα0' : 0 < α' := by linarith
  have hU := abs_sub_lt_one_of_term_eq ht hα0 ht hα0'.le hfl
  have hpow : ∀ n : ℕ, 0 ≤ t * α ^ n - t * α' ^ n := fun n =>
    sub_nonneg.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0'.le hle n) ht.le)
  rw [abs_of_nonneg (hpow _)] at hU
  rw [abs_of_nonneg (hpow _)]
  have h2 := mul_le_mul_of_nonneg_left (diff_ratio hα0' hle (m + 1)) ht.le
  have h3 : ((m + 1 : ℕ) : ℝ) * (t * α ^ (m + 1 + 1) - t * α' ^ (m + 1 + 1))
      ≤ (((m + 1 : ℕ) : ℝ) + 1) * α * (t * α ^ (m + 1) - t * α' ^ (m + 1)) := by
    linear_combination h2
  have h4 : (((m + 1 : ℕ) : ℝ) + 1) * α * (t * α ^ (m + 1) - t * α' ^ (m + 1))
      ≤ (((m + 1 : ℕ) : ℝ) + 1) * α :=
    mul_le_of_le_one_right (by positivity) hU.le
  have h5 : (((m + 1 : ℕ) : ℝ) + 1) * α < ((m + 1 : ℕ) : ℝ) * 2 := by
    have h6 := lt_four_thirds h1 hρ
    have h7 : (5 : ℝ) ≤ m := by exact_mod_cast hm
    have h8 := mul_lt_mul_of_pos_left h6 (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h8 ⊢
    linarith
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (h3.trans h4) h5) (Nat.cast_nonneg _)

/-- For a fixed multiplier, outside countably many bases the spectrum is `2`-torsion. -/
theorem countable_exceptions_multiplier {t : ℝ} (ht : 0 < t) :
    {α : ℝ | 1 < α ∧ α ^ 3 < α + 1 ∧
      ∃ θ, InSpec 1 (term t α) Set.univ θ ∧ 2 • θ ≠ 0}.Countable := by
  have h := countable_exceptions_two {p | p.2 = t ∧ 1 < p.1 ∧ p.1 ^ 3 < p.1 + 1}
    (fun p hp => ⟨hp.2.1, hp.2.2, hp.1 ▸ ht⟩) (by
    rintro ⟨x, s⟩ ⟨hs, h1, hρ⟩ ⟨x', s'⟩ ⟨hs', h1', hρ'⟩ m hm hfl
    dsimp only at hs hs' h1 h1' hρ hρ' hfl ⊢
    subst s s'
    have hfm := hfl m (by omega) le_rfl
    rcases le_total x' x with hle | hle
    · exact dist_le_of_floor ht (by linarith) ht (by linarith)
        (step_multiplier ht h1 hρ h1' hle hm hfm) (by norm_num)
    · rw [Nat.dist_comm]
      exact dist_le_of_floor ht (by linarith) ht (by linarith)
        (step_multiplier ht h1' hρ' h1 hle hm hfm.symm) (by norm_num))
  refine (h.image Prod.fst).mono fun α hα => ?_
  exact ⟨(α, t), ⟨⟨rfl, hα.1, hα.2.1⟩, hα.2.2⟩, rfl⟩

end Erdos349
