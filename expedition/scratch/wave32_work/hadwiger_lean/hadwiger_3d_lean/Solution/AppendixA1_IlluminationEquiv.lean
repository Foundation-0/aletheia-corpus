import Solution.Section2_Prelims

open Set Metric Filter
open scoped Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-!
# Appendix A.1: Proof of Proposition 2.15 (Equivalence of Covering and Illumination, `03/`, p. 18)

Proves the complete 4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` of Proposition 2.15 following
Appendix A.1 of `03/hadwiger_3d.tex` step-by-step:
- `(i) ↔ (ii)`: `(ii) → (i)` is immediate; `(i) → (ii)` takes `λ = max_{i ∈ [m]} λ_i ∈ (0, 1)`
  and enlarges each homothet `λ_i K + v_i` around any point `p ∈ K`.
- `(ii) → (iii)`: shrinking `K` by `λ ∈ (0, 1)` around any `p₀ ∈ int(K)` places `λ K + v_i`
  inside `int(K) + w_i` with `w_i = v_i - (1 - λ) p₀`.
- `(iii) → (ii)`: fixes `p₀ ∈ int(K)`, sets `K₀ = K - p₀` (`0 ∈ int(K₀)`), evaluates the
  continuous function `f(y) = min_{1 ≤ i ≤ m} μ_{K₀}(y - w_i) < 1` on compact `K₀` via
  Lemma 2.8, sets `λ = max(1/2, max_{y ∈ K₀} f(y)) ∈ (0, 1)`, and recovers `v_i = w_i + (1 - λ) p₀`.
- `(iii) → (iv)`: sets `u_i = -w_i` if `w_i ≠ 0` and `u_i = e₁` if `w_i = 0`; for `x ∈ ∂K =
  K \ int(K)` covered by `int(K) + w_i`, `w_i ≠ 0`, so `u_i = -w_i ≠ 0` and `x + 1 · u_i ∈ int(K)`.
- `(iv) → (iii)`: defines `U_i(s) = int(K) - s u_i`, proves `0 < s₁ < s₂ ⟹ K ∩ U_i(s₂) ⊆
  K ∩ U_i(s₁)` by convexity, forms the nested relatively open cover `W_n = ⋃_{i=1}^m (K ∩ U_i(1/n))`
  (`n ≥ 1`), covers `∂K` via `n ≥ 1 / t_x` and `int(K)` via `n > ‖u₁‖₂ / ρ`, and extracts a
  single `N ≥ 1` with `w_i = -(1 / N) u_i` by compactness of `K`.
-/

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hcont_s : Continuous (fun x => s.inf' hs (fun i => f i x)) :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun x => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (s.inf' hs (fun i => f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]
    exact hcont_a.min hcont_s

/-- Appendix A.1, `(i) ↔ (ii)`: non-uniform smaller positive homothets are equivalent to
uniform-ratio smaller positive homothets (`λ = max_{i ∈ [m]} λ_i ∈ (0, 1)`, enlarging around
any `p ∈ K`). -/
theorem prop215_i_iff_ii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    Prop215_i K m ↔ Prop215_ii K m := by
  constructor
  · rintro ⟨lam_i, v, hlam_i, hcov⟩
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let lam : ℝ := (Finset.univ : Finset (Fin m)).sup' hne lam_i
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hne lam_i
    have hlam0 : 0 < lam := by
      change lam = lam_i i_max at hi_max
      linarith [(hlam_i i_max).1]
    have hlam1 : lam < 1 := by
      change lam = lam_i i_max at hi_max
      linarith [(hlam_i i_max).2]
    obtain ⟨p, hpK⟩ := hK.nonempty
    refine ⟨lam, hlam0, hlam1, fun i => v i - (lam - lam_i i) • p, ?_⟩
    intro x hxK
    have hmem := hcov hxK
    rw [mem_iUnion] at hmem ⊢
    obtain ⟨i, y, hyK, rfl⟩ := hmem
    have hle : lam_i i ≤ lam := Finset.le_sup' lam_i (Finset.mem_univ i)
    let θ : ℝ := lam_i i / lam
    have hθ0 : 0 ≤ θ := div_nonneg (hlam_i i).1.le hlam0.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hlam0).mpr hle)
    have hqK : θ • y + (1 - θ) • p ∈ K := hK.convex hyK hpK hθ0 hθ1 (by ring)
    refine ⟨i, θ • y + (1 - θ) • p, hqK, ?_⟩
    dsimp only [θ]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hlam0.ne']
    have h1 : lam * (1 - lam_i i / lam) = lam - lam_i i := by field_simp
    rw [h1]
    abel
  · rintro ⟨lam, hlam0, hlam1, v, hcov⟩
    exact ⟨fun _ => lam, v, fun _ => ⟨hlam0, hlam1⟩, hcov⟩

/-- Appendix A.1, `(ii) → (iii)`: shrinking `K` by `λ ∈ (0, 1)` around `p₀ ∈ int(K)` places
`λ K + v_i ⊆ int(K) + w_i` with `w_i = v_i - (1 - λ) p₀`. -/
theorem prop215_ii_imp_iii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} :
    Prop215_ii K m → Prop215_iii K m := by
  rintro ⟨lam, hlam0, hlam1, v, hcov⟩
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  refine ⟨fun i => v i - (1 - lam) • p₀, ?_⟩
  intro x hxK
  have hmem := hcov hxK
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, y, hyK, rfl⟩ := hmem
  have hint : (1 - (1 - lam)) • y + (1 - lam) • p₀ ∈ interior K :=
    convex_interior_segment_of_mem hK.convex hp₀ hyK (sub_pos.mpr hlam1) (by linarith)
  rw [sub_sub_cancel] at hint
  refine ⟨i, lam • y + (1 - lam) • p₀, hint, ?_⟩
  dsimp only
  abel

/-- Appendix A.1, `(iii) → (ii)`: via `K₀ = K - p₀`, `f(y) = min_{1 ≤ i ≤ m} μ_{K₀}(y - w_i) < 1`
on compact `K₀` (Lemma 2.8), and `λ = max(1/2, max_{y ∈ K₀} f(y)) ∈ (0, 1)`. -/
theorem prop215_iii_imp_ii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    Prop215_iii K m → Prop215_ii K m := by
  rintro ⟨w, hcov⟩
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
  let K₀ : Set R3 := T '' K
  have hK₀ : IsConvexBody K₀ := by simpa [K₀, T] using hK.translate (-p₀)
  have hK₀_int : interior K₀ = T '' interior K := (T.image_interior K).symm
  have h0_int : (0 : R3) ∈ interior K₀ := by
    rw [hK₀_int]; exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : R3 → ℝ := fun y =>
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i => minkowskiGauge K₀ (y - w i))
  have hf_cont : Continuous f :=
    continuous_finset_inf' Finset.univ hne_fin _ fun i _ =>
      (convexBody_gauge_continuous hK₀ h0_int).comp (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ y ∈ K₀, f y < 1 := by
    rintro y ⟨x, hxK, rfl⟩
    have hx_cov := hcov hxK
    rw [mem_iUnion] at hx_cov
    obtain ⟨i, z, hz_int, hzx⟩ := hx_cov
    have hmem : T x - w i ∈ interior K₀ := by
      rw [hK₀_int]
      refine ⟨z, hz_int, ?_⟩
      change z + -p₀ = (x + -p₀) - w i
      dsimp only at hzx
      rw [← hzx]; abel
    have hlt : minkowskiGauge K₀ (T x - w i) < 1 :=
      (mem_interior_iff_gauge_lt_one hK₀ h0_int _).mp hmem
    exact lt_of_le_of_lt
      (Finset.inf'_le (f := fun j => minkowskiGauge K₀ (T x - w j)) (Finset.mem_univ i)) hlt
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hK₀.isCompact.exists_isMaxOn hK₀.nonempty hf_cont.continuousOn
  let lam : ℝ := max (1 / 2) (f y_max)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlam1 : lam < 1 := max_lt (by norm_num) (hf_lt_one y_max hy_max_mem)
  refine ⟨lam, hlam0, hlam1, fun i => w i + (1 - lam) • p₀, ?_⟩
  intro x hxK
  have hyK₀ : T x ∈ K₀ := mem_image_of_mem T hxK
  have hfle : f (T x) ≤ lam := (hy_max hyK₀).trans (le_max_right _ _)
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun j => minkowskiGauge K₀ (T x - w j))
  have hgi : minkowskiGauge K₀ (T x - w i) ≤ lam := by
    change f (T x) = minkowskiGauge K₀ (T x - w i) at hi_eq
    linarith
  have hmem_lam : T x - w i ∈ lam • K₀ :=
    (mem_smul_iff_gauge_le hK₀ h0_int hlam0 _).mpr hgi
  rcases hmem_lam with ⟨y₀, ⟨q, hqK, rfl⟩, hy₀_eq⟩
  rw [mem_iUnion]
  refine ⟨i, q, hqK, ?_⟩
  have hmul : lam • (q + -p₀) = (x + -p₀) - w i := hy₀_eq
  rw [smul_add, smul_neg] at hmul
  dsimp only
  rw [sub_smul, one_smul]
  calc lam • q + (w i + (p₀ - lam • p₀))
      = (lam • q + -(lam • p₀)) + w i + p₀ := by abel
    _ = ((x + -p₀) - w i) + w i + p₀ := by rw [hmul]
    _ = x := by abel

/-- Appendix A.1, `(iii) → (iv)`: define `u_i = -w_i` if `w_i ≠ 0`, and `u_i = e₁` if `w_i = 0`.
Every `x ∈ ∂K = K \ int(K)` covered by `int(K) + w_i` forces `w_i ≠ 0`, so `u_i = -w_i ≠ 0`
illuminates `x` with `t = 1`. -/
theorem prop215_iii_imp_iv {K : Set R3} (hK : IsConvexBody K) {m : ℕ} :
    Prop215_iii K m → Prop215_iv K m := by
  classical
  rintro ⟨w, hcov⟩
  let u : Fin m → R3 := fun i => if w i ≠ 0 then -w i else stdBasisVec 0
  have hu_ne : ∀ i : Fin m, u i ≠ 0 := by
    intro i
    dsimp only [u]
    split_ifs with hwi
    · exact neg_ne_zero.mpr hwi
    · intro h0
      have h1 : ‖stdBasisVec 0‖ = 1 := norm_stdBasisVec 0
      rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨u, hu_ne, fun x hxfr => ?_⟩
  have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hxfr).1
  have hx_not_int : x ∉ interior K := hxfr.2
  have hmem := hcov hxK
  rw [mem_iUnion] at hmem
  obtain ⟨i, z, hz_int, hzx⟩ := hmem
  have hwi : w i ≠ 0 := by
    intro hw0
    dsimp only at hzx
    rw [hw0, add_zero] at hzx
    exact hx_not_int (hzx ▸ hz_int)
  refine ⟨i, hu_ne i, 1, zero_lt_one, ?_⟩
  have hui : u i = -w i := if_pos hwi
  rw [hui, one_smul]
  have hxz : x + -w i = z := by
    dsimp only at hzx
    rw [← hzx]; abel
  rwa [hxz]

/-- Appendix A.1, `(iv) → (iii)`: via `U_i(s) = int(K) - s u_i`, monotonicity
`0 < s₁ < s₂ ⟹ K ∩ U_i(s₂) ⊆ K ∩ U_i(s₁)`, and the nested relatively open cover
`W_n = ⋃_{i=1}^m (K ∩ U_i(1/(n+1)))` of compact `K`. -/
theorem prop215_iv_imp_iii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    Prop215_iv K m → Prop215_iii K m := by
  rintro ⟨u, hillum⟩
  -- Define `U_i(s) = int(K) - s u_i = {x | x + s • u_i ∈ int(K)}`.
  let U : Fin m → ℝ → Set R3 := fun i s => {x : R3 | x + s • u i ∈ interior K}
  have hU_open : ∀ (i : Fin m) (s : ℝ), IsOpen (U i s) := fun i s =>
    isOpen_interior.preimage (continuous_id.add continuous_const)
  -- Explicit monotonicity lemma from Appendix A.1: `0 < s₁ ≤ s₂ ⟹ K ∩ U_i(s₂) ⊆ K ∩ U_i(s₁)`.
  have hU_mono : ∀ (i : Fin m) {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ →
      K ∩ U i s₂ ⊆ K ∩ U i s₁ := by
    intro i s₁ s₂ hs₁ hs₁₂ x ⟨hxK, hxU⟩
    refine ⟨hxK, ?_⟩
    have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
    let θ : ℝ := s₁ / s₂
    have hθ0 : 0 < θ := div_pos hs₁ hs₂
    have hθ1 : θ ≤ 1 := (div_le_one hs₂).mpr hs₁₂
    have hcombo : (1 - θ) • x + θ • (x + s₂ • u i) = x + s₁ • u i := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hs₂.ne']
    show x + s₁ • u i ∈ interior K
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hxU hxK hθ0 hθ1
  -- Nested open sets `V_n = ⋃_{i=1}^m U_i(1 / (n + 1))` (`W_n = K ∩ V_n` in `03/`).
  let V : ℕ → Set R3 := fun n => ⋃ i : Fin m, U i (1 / ((n : ℝ) + 1))
  have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n => isOpen_iUnion fun i => hU_open i _
  have hW_mono : ∀ {n N : ℕ}, n ≤ N → K ∩ V n ⊆ K ∩ V N := by
    intro n N hnN x ⟨hxK, hxV⟩
    rw [mem_iUnion] at hxV
    obtain ⟨i, hxUi⟩ := hxV
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
    have hmem := hU_mono i hpos hle ⟨hxK, hxUi⟩
    exact ⟨hxK, mem_iUnion.mpr ⟨i, hmem.2⟩⟩
  have hcover : K ⊆ ⋃ n : ℕ, V n := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · let i₀ : Fin m := ⟨0, hm⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖u i₀‖ / ρ)
      refine ⟨n, mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdist : dist (x + (1 / ((n : ℝ) + 1)) • u i₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hn_pos), one_div]
        have hlt : ‖u i₀‖ / ρ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : ‖u i₀‖ < ((n : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hn_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by rw [convexBody_frontier_eq hK]; exact ⟨hxK, hxint⟩
      obtain ⟨i, _, t, ht, hxt⟩ := hillum.2 x hxfr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
      refine ⟨n, mem_iUnion.mpr ⟨i, ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_le_t : 1 / ((n : ℝ) + 1) ≤ t := by
        have h1 : 1 / t < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have h2 : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        exact ((div_lt_iff₀ hn_pos).mpr (by linarith)).le
      exact (hU_mono i (by positivity) hs_le_t ⟨hxK, hxt⟩).2
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover V hV_open hcover
  let N : ℕ := s.sup id
  refine ⟨fun i => -((1 / ((N : ℝ) + 1)) • u i), ?_⟩
  intro x hxK
  have hx_union := hs hxK
  simp only [mem_iUnion, exists_prop] at hx_union
  obtain ⟨n, hns, hxn⟩ := hx_union
  have hxN : x ∈ (K ∩ V N) := hW_mono (Finset.le_sup (f := id) hns) ⟨hxK, hxn⟩
  rcases mem_iUnion.mp hxN.2 with ⟨i, hi⟩
  rw [mem_iUnion]
  refine ⟨i, x + (1 / ((N : ℝ) + 1)) • u i, hi, ?_⟩
  dsimp only; abel

/-- **Proposition 2.15 (Equivalence of covering and illumination `[Bol60]`)**:
For every convex body `K ⊂ ℝ³` and every integer `m ≥ 1`, statements `(i)`, `(ii)`, `(iii)`,
and `(iv)` are pairwise equivalent. -/
theorem prop_equiv_illumination {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    (Prop215_i K m ↔ Prop215_ii K m) ∧
    (Prop215_ii K m ↔ Prop215_iii K m) ∧
    (Prop215_iii K m ↔ Prop215_iv K m) ∧
    (Prop215_iv K m ↔ Prop215_ii K m) ∧
    (Prop215_iv K m ↔ CoveredByHomothets K m) := by
  have h12 := prop215_i_iff_ii hK hm
  have h23 : Prop215_ii K m ↔ Prop215_iii K m :=
    ⟨prop215_ii_imp_iii hK, prop215_iii_imp_ii hK hm⟩
  have h34 : Prop215_iii K m ↔ Prop215_iv K m :=
    ⟨prop215_iii_imp_iv hK, prop215_iv_imp_iii hK hm⟩
  have h42 : Prop215_iv K m ↔ Prop215_ii K m := h34.symm.trans h23.symm
  have hcov : CoveredByHomothets K m ↔ Prop215_i K m :=
    ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
  exact ⟨h12, h23, h34, h42, h42.trans (h12.symm.trans hcov.symm)⟩

end

end Hadwiger3D
