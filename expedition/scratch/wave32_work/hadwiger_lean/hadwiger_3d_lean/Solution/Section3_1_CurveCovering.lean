import Solution.Section2_Prelims

open Set Metric Filter Finset
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

/-!
# Subsection 3.1: Covering Short Curves by a Single Homothet (`03/`, Lemma 3.1, p. 8)

Formalizes **Sariel Har-Peled's Helly-free proof** of Lemma 3.1 (`\lemlab{curve-covering}`,
lines 482–541 of `03/hadwiger_3d.tex`) verbatim, with **zero use of Helly's theorem**:
1. For each integer `N ≥ 1`, partition `[α, β]` (`α < β`) into `N` equal subintervals
   `α = t₀ < t₁ < … < t_N = β`, set `x_j = γ(t_j)` and `d_r = x_{r+1} - x_r`.
2. Choose a longest chord `u_r, w_r ∈ K` parallel to `d_r` and oriented in the same direction
   (`u_r = w_r = 0` when `d_r = 0`); when `d_r ≠ 0`, maximality places
   `½(w_r - u_r) ∈ ∂Δ`, so `‖w_r - u_r‖_Δ = 2`, and `ζ_r = ‖d_r‖_Δ / ‖w_r - u_r‖_Δ = ½ ‖d_r‖_Δ`
   gives `d_r = ζ_r • (w_r - u_r)` with `ζ = ∑_{r=1}^N ζ_r ≤ ½ |γ|_Δ ≤ λ₀`.
3. Define `v_N = x_0 - ∑_{r=1}^N ζ_r • u_r ∈ {x_0} - ζ • K ⊆ {x_0} - λ₀ • K`, and prove by
   telescoping and convexity of `K` (using `u_r, w_r, 0 ∈ K` and `ζ ≤ λ₀`) that every vertex
   `x_j` (and hence the entire polygonal approximation `x_0 x_1 … x_N`) satisfies
   `x_j - v_N = ∑_{r < j} ζ_r • w_r + ∑_{r ≥ j} ζ_r • u_r ∈ ζ • K ⊆ λ₀ • K`.
4. Since `v_N ∈ {γ(α)} - λ₀ • K` lies in a compact set, extract a convergent subsequence
   `v_{N_k} → v`; for any `t ∈ [α, β]`, the nearest grid point `t_{j_k}^{(N_k)} → t`, so
   `γ(t_{j_k}^{(N_k)}) - v_{N_k} ∈ λ₀ • K` converges by continuity of `γ` to `γ(t) - v ∈ λ₀ • K`
   because `K` (hence `λ₀ • K`) is closed.
5. When `γ[α, β] ⊆ ∂K`, `γ[α, β] - {v} ⊆ λ₀ • K ⊆ int(K)` (since `0 ∈ int(K)` and `λ₀ < 1`),
   forcing `v ≠ 0` because `∂K ∩ int(K) = ∅`, so `u = -v ∈ ℝ³ \ {0}` illuminates `γ[α, β]`.
-/

/-- Longest parallel chord lemma (lines 500–506 of `03/`):
Given a convex body `K ⊂ ℝ³` with `0 ∈ int(K)`, `Δ = ½(K - K)`, and any chord difference
`d ∈ ℝ³`, there exist `u, w ∈ K` maximizing `‖w' - u'‖₂` among all chords `w' - u'` (`u', w' ∈ K`)
positively parallel to `d` (with `u = w = 0` when `d = 0`), such that:
- if `d ≠ 0`, then `½(w - u) ∈ ∂Δ`, `‖w - u‖_Δ = 2`, and `ζ = ‖d‖_Δ / ‖w - u‖_Δ = ½ ‖d‖_Δ`;
- in all cases, `ζ = ½ ‖d‖_Δ ≥ 0` satisfies `d = ζ • (w - u)`. -/
theorem exists_longest_parallel_chord {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) (d : R3) :
    let Δ := centralSymmetral K
    let ζ := (1 / 2 : ℝ) * minkowskiNorm Δ d
    ∃ u ∈ K, ∃ w ∈ K,
      0 ≤ ζ ∧
      d = ζ • (w - u) ∧
      (d = 0 → u = 0 ∧ w = 0 ∧ ζ = 0) ∧
      (d ≠ 0 →
        (1 / 2 : ℝ) • (w - u) ∈ frontier Δ ∧
        minkowskiNorm Δ (w - u) = 2 ∧
        ζ = minkowskiNorm Δ d / minkowskiNorm Δ (w - u) ∧
        ∀ u' ∈ K, ∀ w' ∈ K, ∀ s : ℝ, 0 ≤ s → w' - u' = s • d → ‖w' - u'‖ ≤ ‖w - u‖) := by
  dsimp only
  set Δ : Set R3 := centralSymmetral K
  have hΔ : IsConvexBody Δ := centralSymmetral_isConvexBody hK
  have hΔ0 : (0 : R3) ∈ interior Δ := zero_mem_interior_centralSymmetral hK
  have h0K : (0 : R3) ∈ K := interior_subset h0
  by_cases hd0 : d = 0
  · refine ⟨0, h0K, 0, h0K, by simp [hd0], by simp [hd0],
      fun _ => ⟨rfl, rfl, by simp [hd0]⟩, fun hne => (hne hd0).elim⟩
  · have hnd_pos : 0 < minkowskiNorm Δ d := gauge_pos_of_ne_zero hΔ hΔ0 hd0
    let z : R3 := (minkowskiNorm Δ d)⁻¹ • d
    have hz_gauge : minkowskiNorm Δ z = 1 := by
      dsimp only [z]
      unfold minkowskiNorm
      rw [convexBody_gauge_smul_of_nonneg Δ (inv_nonneg.mpr (by unfold minkowskiNorm at hnd_pos; exact hnd_pos.le)),
        inv_mul_cancel₀ (by unfold minkowskiNorm at hnd_pos; exact hnd_pos.ne')]
    have hz_fr : z ∈ frontier Δ := (mem_frontier_iff_gauge_eq_one hΔ hΔ0 z).mpr hz_gauge
    have hz_mem : z ∈ Δ := (convexBody_frontier_eq hΔ ▸ hz_fr).1
    rcases hz_mem with ⟨w, hwK, u, huK, hzwu⟩
    have hhalf_wu : (1 / 2 : ℝ) • (w - u) = z := hzwu.symm
    have hwu_eq : w - u = (2 : ℝ) • z := by
      calc w - u = (2 : ℝ) • ((1 / 2 : ℝ) • (w - u)) := by rw [smul_smul]; norm_num
        _ = (2 : ℝ) • z := by rw [hhalf_wu]
    have hwu_normΔ : minkowskiNorm Δ (w - u) = 2 := by
      rw [hwu_eq]
      unfold minkowskiNorm at hz_gauge ⊢
      rw [convexBody_gauge_smul_of_nonneg Δ two_pos.le, hz_gauge, mul_one]
    refine ⟨u, huK, w, hwK, mul_nonneg (by norm_num) (gauge_nonneg _), ?_,
      fun h => (hd0 h).elim, fun _ => ⟨?_, hwu_normΔ, ?_, ?_⟩⟩
    · rw [hwu_eq]
      dsimp only [z]
      rw [smul_smul, smul_smul]
      have h1 : (1 / 2 : ℝ) * minkowskiNorm Δ d * 2 * (minkowskiNorm Δ d)⁻¹ = 1 := by
        have hne := hnd_pos.ne'
        field_simp
      rw [h1, one_smul]
    · rwa [hhalf_wu]
    · rw [hwu_normΔ]; ring
    · intro u' hu' w' hw' s hs hpar
      have hhalf' : (1 / 2 : ℝ) • (w' - u') ∈ Δ := ⟨w', hw', u', hu', rfl⟩
      have hg_le : minkowskiNorm Δ ((1 / 2 : ℝ) • (w' - u')) ≤ 1 :=
        (mem_iff_gauge_le_one hΔ hΔ0 _).mp hhalf'
      rw [hpar, smul_smul] at hg_le
      unfold minkowskiNorm at hg_le hnd_pos
      rw [convexBody_gauge_smul_of_nonneg Δ (mul_nonneg (by norm_num) hs)] at hg_le
      have hs_le : s ≤ 2 * (minkowskiNorm Δ d)⁻¹ := by
        unfold minkowskiNorm
        have h1 : s * gauge Δ d ≤ 2 := by linarith
        exact (le_div_iff₀ hnd_pos).mpr h1 |> fun h => by simpa [div_eq_mul_inv] using h
      rw [hpar, hwu_eq]
      dsimp only [z]
      unfold minkowskiNorm
      rw [smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs, abs_of_pos (mul_pos two_pos (inv_pos.mpr hnd_pos))]
      exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg d)

/-- Convex-combination helper for Minkowski sums (lines 516–530 of `03/`):
If `K` is convex with `0 ∈ K`, `z : Fin N → R3` takes values in `K`, `ζ_r ≥ 0`, and
`ζ = ∑_r ζ_r ≤ λ₀` (`λ₀ > 0`), then `∑_r ζ_r • z_r ∈ ζ • K` and `ζ • K ⊆ λ₀ • K`. -/
private lemma sum_smul_mem_zeta_and_lam_smul {K : Set R3} (hK_conv : Convex ℝ K)
    (h0K : (0 : R3) ∈ K) {N : ℕ} {z : Fin N → R3} (hz : ∀ r : Fin N, z r ∈ K)
    {ζ : Fin N → ℝ} (hζ : ∀ r : Fin N, 0 ≤ ζ r)
    {lam0 : ℝ} (hlam0_pos : 0 < lam0) (hsum_le : ∑ r : Fin N, ζ r ≤ lam0) :
    (∑ r : Fin N, ζ r • z r ∈ (∑ r : Fin N, ζ r) • K) ∧
    ((∑ r : Fin N, ζ r) • K ⊆ lam0 • K) := by
  set S : ℝ := ∑ r : Fin N, ζ r
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun r _ => hζ r
  refine ⟨?_, ?_⟩
  · by_cases hS0 : S = 0
    · have hall0 : ∀ r : Fin N, ζ r = 0 := fun r =>
        le_antisymm
          (by
            have hle := Finset.single_le_sum (fun i _ => hζ i) (Finset.mem_univ r)
            linarith)
          (hζ r)
      have hsum0 : ∑ r : Fin N, ζ r • z r = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hall0 r, zero_smul]
      rw [hsum0, hS0]
      exact ⟨0, h0K, zero_smul ℝ (0 : R3)⟩
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      let w : Fin N → ℝ := fun r => ζ r / S
      have hw_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w r :=
        fun r _ => div_nonneg (hζ r) hS_pos.le
      have hw_sum : ∑ r : Fin N, w r = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div, div_self hS_pos.ne']
      have hcomb_K : ∑ r : Fin N, w r • z r ∈ K :=
        hK_conv.sum_mem hw_nonneg hw_sum fun r _ => hz r
      refine ⟨∑ r : Fin N, w r • z r, hcomb_K, ?_⟩
      dsimp only
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [w]
      rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
  · rintro _ ⟨q, hqK, rfl⟩
    let θ : ℝ := S / lam0
    have hθ0 : 0 ≤ θ := div_nonneg hS_nonneg hlam0_pos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hlam0_pos).mpr hsum_le)
    have hq' : θ • q + (1 - θ) • (0 : R3) ∈ K :=
      hK_conv hqK h0K hθ0 hθ1 (by ring)
    rw [smul_zero, add_zero] at hq'
    refine ⟨θ • q, hq', ?_⟩
    dsimp only [θ]
    rw [smul_smul, mul_div_cancel₀ _ hlam0_pos.ne']

/-- Telescoping identity on `Fin (N + 1)`:
`x j = x 0 + ∑_{r : Fin N} (if r < j then x (r + 1) - x r else 0)`. -/
private lemma fin_telescoping_prefix {N : ℕ} (x : Fin (N + 1) → R3) (j : Fin (N + 1)) :
    x j = x 0 + ∑ r : Fin N, if r.val < j.val then x r.succ - x r.castSucc else 0 := by
  induction j using Fin.induction with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : (∑ r : Fin N, if r.val < k.succ.val then x r.succ - x r.castSucc else 0) =
        (∑ r : Fin N, if r.val < k.val then x r.succ - x r.castSucc else 0) +
          (x k.succ - x k.castSucc) := by
      have hterm : ∀ r : Fin N,
          (if r.val < k.succ.val then x r.succ - x r.castSucc else 0) =
            (if r.val < k.val then x r.succ - x r.castSucc else 0) +
              (if r = k then x r.succ - x r.castSucc else 0) := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          simp [Fin.val_succ]
        · have hne_val : r.val ≠ k.val := fun h => hrk (Fin.ext h)
          have hiff : (r.val < k.succ.val) ↔ (r.val < k.val) := by
            simp only [Fin.val_succ]; omega
          rw [if_neg hrk, add_zero]
          by_cases hlt : r.val < k.val
          · rw [if_pos (hiff.mpr hlt), if_pos hlt]
          · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have ih' : x k.castSucc =
        x 0 + ∑ r : Fin N, if r.val < k.val then x r.succ - x r.castSucc else 0 := ih
    rw [hsplit, ← add_assoc, ← ih']
    abel

/-- Uniform mesh approximation on `[α, β]`: for every `N ≥ 1` and `t ∈ [α, β]`, there exists
a grid index `j : Fin (N + 1)` such that `t_N(j) ∈ [α, β]` and `|t_N(j) - t| ≤ (β - α) / N`. -/
private lemma exists_nearest_uniform_grid_point {α β : ℝ} (hαβ : α < β) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    let tGrid : Fin (N + 1) → ℝ := fun j => α + (j.val : ℝ) / (N : ℝ) * (β - α)
    ∃ j : Fin (N + 1), tGrid j ∈ Set.Icc α β ∧ |tGrid j - t| ≤ (β - α) / (N : ℝ) := by
  intro tGrid
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : 0 < β - α := sub_pos.mpr hαβ
  have htGrid_mem : ∀ j : Fin (N + 1), tGrid j ∈ Set.Icc α β := by
    intro j
    have hj_le : (j.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hdiv0 : 0 ≤ (j.val : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv1 : (j.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj_le
    dsimp only [tGrid]
    exact ⟨by nlinarith, by nlinarith⟩
  by_cases htb : t = β
  · refine ⟨Fin.last N, htGrid_mem (Fin.last N), ?_⟩
    have hlast_eq : tGrid (Fin.last N) = β := by
      dsimp only [tGrid]
      rw [Fin.val_last, div_self hN_pos.ne', one_mul, add_sub_cancel]
    rw [hlast_eq, htb, sub_self, abs_zero]
    exact div_nonneg hba_pos.le hN_pos.le
  · have ht_lt : t < β := lt_of_le_of_ne ht.2 htb
    let s : ℝ := (t - α) / (β - α) * (N : ℝ)
    have hs_nonneg : 0 ≤ s :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le) hN_pos.le
    have hs_lt_N : s < (N : ℝ) := by
      dsimp only [s]
      have hlt1 : (t - α) / (β - α) < 1 := (div_lt_one hba_pos).mpr (by linarith)
      nlinarith
    let m : ℕ := ⌊s⌋₊
    have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs_nonneg
    have hs_lt_m1 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
    have hm_lt_N : m < N := by
      exact_mod_cast lt_of_le_of_lt hm_le hs_lt_N
    let j : Fin (N + 1) := ⟨m, by omega⟩
    refine ⟨j, htGrid_mem j, ?_⟩
    have hlo : tGrid j ≤ t := by
      dsimp only [tGrid, j]
      have h1 : (m : ℝ) / (N : ℝ) * (β - α) ≤ t - α := by
        have h2 : (m : ℝ) ≤ (t - α) / (β - α) * (N : ℝ) := hm_le
        have h3 := (div_le_iff₀ hN_pos).mpr h2
        have h4 := (le_div_iff₀ hba_pos).mp h3
        linarith
      linarith
    have hhi : t - tGrid j ≤ (β - α) / (N : ℝ) := by
      dsimp only [tGrid, j]
      have h1 : (t - α) / (β - α) * (N : ℝ) < (m : ℝ) + 1 := hs_lt_m1
      have h2 : (t - α) / (β - α) < ((m : ℝ) + 1) / (N : ℝ) := ( lt_div_iff₀ hN_pos ).mpr h1
      have h3 : t - α < ((m : ℝ) + 1) / (N : ℝ) * (β - α) := (div_lt_iff₀ hba_pos).mp h2
      have h4 : ((m : ℝ) + 1) / (N : ℝ) * (β - α) =
          (m : ℝ) / (N : ℝ) * (β - α) + (β - α) / (N : ℝ) := by ring
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact hhi

/-- **Lemma 3.1 (Covering short curves by a single homothet — Helly-free proof)**:
Let `K ⊂ ℝ³` be a convex body with `0 ∈ int(K)` and central symmetral `Δ = ½(K - K)`.
Let `γ : [α, β] → ℝ³` (`α < β`) be continuous on `[α, β]` with `|γ|_Δ < 2`, and set
`λ₀ = max(½ |γ|_Δ, ½) ∈ [½, 1)`. Then:
1. There exists `v ∈ ℝ³` such that `γ[α, β] ⊆ λ₀ K + v`.
2. If moreover `γ[α, β] ⊆ ∂K`, then `v ≠ 0` and `u = -v ∈ ℝ³ \ {0}` illuminates every point
   of `γ[α, β]` in `K`. -/
theorem lemma_curve_covering_short {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K)
    {α β : ℝ} (hαβ : α < β)
    {γ : ℝ → R3} (hγ : ContinuousOn γ (Set.Icc α β))
    (hlen : cLength (centralSymmetral K) γ α β < 2) :
    let Δ := centralSymmetral K
    let lam0 : ℝ := max ((1 / 2 : ℝ) * (cLength Δ γ α β).toReal) (1 / 2)
    lam0 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
    ∃ v : R3,
      γ '' Set.Icc α β ⊆ posHomothet K lam0 v ∧
      (γ '' Set.Icc α β ⊆ frontier K →
        v ≠ 0 ∧ ∀ x ∈ γ '' Set.Icc α β, IlluminatesPoint K (-v) x) := by
  dsimp only
  set Δ : Set R3 := centralSymmetral K
  set L : ℝ := (cLength Δ γ α β).toReal
  set lam0 : ℝ := max ((1 / 2 : ℝ) * L) (1 / 2)
  have hfin : cLength Δ γ α β ≠ ⊤ := ne_top_of_lt (hlen.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  have hL_eq : ENNReal.ofReal L = cLength Δ γ α β := ENNReal.ofReal_toReal hfin
  have hL_lt2 : L < 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← hL_eq, h2] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlen
  have hlam0_ge : (1 / 2 : ℝ) ≤ lam0 := le_max_right _ _
  have hlam0_lt1 : lam0 < 1 := max_lt (by linarith) (by norm_num)
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le (by norm_num) hlam0_ge
  have hhalfL_le : (1 / 2 : ℝ) * L ≤ lam0 := le_max_left _ _
  have h0K : (0 : R3) ∈ K := interior_subset h0
  -- Step 1: Polygonal chord construction for every integer `N ≥ 1`.
  have hpoly : ∀ (N : ℕ) (hN : 1 ≤ N),
      let tGrid : Fin (N + 1) → ℝ := fun j => α + (j.val : ℝ) / (N : ℝ) * (β - α)
      ∃ v_N : R3,
        v_N ∈ (fun q => γ α - lam0 • q) '' K ∧
        (∀ j : Fin (N + 1), γ (tGrid j) - v_N ∈ lam0 • K) ∧
        (∀ r : Fin N, segment ℝ (γ (tGrid r.castSucc)) (γ (tGrid r.succ)) ⊆
          posHomothet K lam0 v_N) := by
    intro N hN tGrid
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hba_pos : 0 < β - α := sub_pos.mpr hαβ
    have ht_strict : StrictMono tGrid := by
      intro i j hij
      dsimp only [tGrid]
      have hij_r : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      have hdiv_lt : (i.val : ℝ) / (N : ℝ) < (j.val : ℝ) / (N : ℝ) :=
        div_lt_div_of_pos_right hij_r hN_pos
      nlinarith
    have ht0 : tGrid 0 = α := by simp [tGrid]
    have htlast : tGrid (Fin.last N) = β := by
      dsimp only [tGrid]
      rw [Fin.val_last, div_self hN_pos.ne', one_mul, add_sub_cancel]
    let P_N : StrictPartition α β := ⟨N, hN, tGrid, ht_strict, ht0, htlast⟩
    let x : Fin (N + 1) → R3 := fun j => γ (tGrid j)
    let d : Fin N → R3 := fun r => x r.succ - x r.castSucc
    let ζ : Fin N → ℝ := fun r => (1 / 2 : ℝ) * minkowskiNorm Δ (d r)
    have hchord_ex : ∀ r : Fin N, ∃ u ∈ K, ∃ w ∈ K, 0 ≤ ζ r ∧ d r = ζ r • (w - u) := by
      intro r
      obtain ⟨u, hu, w, hw, hζr, hdr, _, _⟩ := exists_longest_parallel_chord hK h0 (d r)
      exact ⟨u, hu, w, hw, hζr, hdr⟩
    choose u huK w hwK hζ_nonneg hd_eq using hchord_ex
    -- Bound `∑_{r=1}^N ζ_r ≤ ½ |γ|_Δ ≤ λ₀`.
    have hsum_d_le_L : ∑ r : Fin N, minkowskiNorm Δ (d r) ≤ L := by
      have hle_iSup : ∑ r : Fin N, ENNReal.ofReal (minkowskiNorm Δ (d r)) ≤ cLength Δ γ α β :=
        le_iSup (fun Q : StrictPartition α β =>
          ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm Δ (γ (Q.t r.succ) - γ (Q.t r.castSucc)))) P_N
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => gauge_nonneg _)] at hle_iSup
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_iSup
    have hζ_sum_le : ∑ r : Fin N, ζ r ≤ lam0 := by
      have h1 : ∑ r : Fin N, ζ r = (1 / 2 : ℝ) * ∑ r : Fin N, minkowskiNorm Δ (d r) := by
        dsimp only [ζ]; rw [← Finset.mul_sum]
      linarith
    -- Define `v_N = x_0 - ∑_{r=1}^N ζ_r • u_r ∈ x_0 - ζ K ⊆ x_0 - λ₀ K`.
    let v_N : R3 := x 0 - ∑ r : Fin N, ζ r • u r
    have hv_N_mem : v_N ∈ (fun q => γ α - lam0 • q) '' K := by
      obtain ⟨h_in_zeta, h_sub_lam⟩ :=
        sum_smul_mem_zeta_and_lam_smul hK.convex h0K huK hζ_nonneg hlam0_pos hζ_sum_le
      rcases h_sub_lam h_in_zeta with ⟨q, hqK, hq_eq⟩
      refine ⟨q, hqK, ?_⟩
      have hx0_eq : x 0 = γ α := by simp [x, ht0]
      dsimp only [v_N]
      rw [hx0_eq, ← hq_eq]
    -- Show `x_j - v_N = ∑_{r < j} ζ_r • w_r + ∑_{r ≥ j} ζ_r • u_r ∈ ζ K ⊆ λ₀ K`.
    have hxj_mem : ∀ j : Fin (N + 1), x j - v_N ∈ lam0 • K := by
      intro j
      let p : Fin N → R3 := fun r => if r.val < j.val then w r else u r
      have hpK : ∀ r : Fin N, p r ∈ K := fun r => by
        dsimp only [p]; split_ifs; exacts [hwK r, huK r]
      have htele : x j - v_N = ∑ r : Fin N, ζ r • p r := by
        have hx_tele := fin_telescoping_prefix x j
        dsimp only [v_N]
        rw [hx_tele]
        have hrew : (x 0 + ∑ r : Fin N, if r.val < j.val then x r.succ - x r.castSucc else 0) -
            (x 0 - ∑ r : Fin N, ζ r • u r) =
            ∑ r : Fin N, ((if r.val < j.val then d r else 0) + ζ r • u r) := by
          have hcancel : (x 0 + ∑ r : Fin N, if r.val < j.val then x r.succ - x r.castSucc else 0) -
              (x 0 - ∑ r : Fin N, ζ r • u r) =
              (∑ r : Fin N, if r.val < j.val then d r else 0) + ∑ r : Fin N, ζ r • u r := by
            dsimp only [d]; abel
          rw [hcancel, ← Finset.sum_add_distrib]
        rw [hrew]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [p]
        split_ifs with hrj
        · rw [hd_eq r, smul_sub, sub_add_cancel]
        · rw [zero_add]
      rw [htele]
      obtain ⟨h_in_zeta, h_sub_lam⟩ :=
        sum_smul_mem_zeta_and_lam_smul hK.convex h0K hpK hζ_nonneg hlam0_pos hζ_sum_le
      exact h_sub_lam h_in_zeta
    -- Polygonal segments `[x_r, x_{r+1}] ⊆ λ₀ K + v_N` by convexity of `λ₀ K + v_N`.
    have hpos_conv : Convex ℝ (posHomothet K lam0 v_N) := by
      have hlin : Convex ℝ (lam0 • K) := hK.convex.smul lam0
      have heq : posHomothet K lam0 v_N = (fun z => z + v_N) '' (lam0 • K) := by
        ext z; simp only [posHomothet, Set.mem_image]
        exact ⟨fun ⟨q, hq, h⟩ => ⟨lam0 • q, ⟨q, hq, rfl⟩, h⟩,
          fun ⟨_, ⟨q, hq, rfl⟩, h⟩ => ⟨q, hq, h⟩⟩
      rw [heq]
      simpa [add_comm] using hlin.translate v_N
    have hseg_sub : ∀ r : Fin N, segment ℝ (x r.castSucc) (x r.succ) ⊆ posHomothet K lam0 v_N := by
      intro r
      have hvert : ∀ j : Fin (N + 1), x j ∈ posHomothet K lam0 v_N := fun j => by
        rcases hxj_mem j with ⟨q, hqK, hq_eq⟩
        refine ⟨q, hqK, ?_⟩
        dsimp only at hq_eq ⊢
        rw [hq_eq]; abel
      exact hpos_conv.segment_subset (hvert r.castSucc) (hvert r.succ)
    exact ⟨v_N, hv_N_mem, hxj_mem, hseg_sub⟩
  -- Step 2: Compactness of `{γ(α)} - λ₀ K` gives a convergent subsequence `v_{N_k} → v`.
  choose vSeq hvSeq_mem hvSeq_grid _ using fun n : ℕ => hpoly (n + 1) (Nat.succ_pos n)
  let S₀ : Set R3 := (fun q => γ α - lam0 • q) '' K
  have hS₀_comp : IsCompact S₀ :=
    hK.isCompact.image (continuous_const.sub (((continuous_const : Continuous fun _ : R3 => lam0)).smul continuous_id))
  obtain ⟨v, _, φ, hφ_mono, hv_tend⟩ := hS₀_comp.tendsto_subseq hvSeq_mem
  -- Step 3: Continuity of `γ` + uniform mesh `(β - α) / (φ k + 1) → 0` + closedness of `λ₀ K`.
  have hlamK_closed : IsClosed (lam0 • K) := by
    have hcomp : IsCompact ((fun q : R3 => lam0 • q) '' K) :=
      hK.isCompact.image (((continuous_const : Continuous fun _ : R3 => lam0)).smul continuous_id)
    have heq : (fun q : R3 => lam0 • q) '' K = lam0 • K := rfl
    rw [heq] at hcomp
    exact hcomp.isClosed
  have hcover_curve : γ '' Set.Icc α β ⊆ posHomothet K lam0 v := by
    rintro _ ⟨t, ht, rfl⟩
    let N_k : ℕ → ℕ := fun k => φ k + 1
    let tGrid_k : (k : ℕ) → Fin (N_k k + 1) → ℝ :=
      fun k j => α + (j.val : ℝ) / (N_k k : ℝ) * (β - α)
    have hgrid_near : ∀ k : ℕ, ∃ j : Fin (N_k k + 1),
        tGrid_k k j ∈ Set.Icc α β ∧ |tGrid_k k j - t| ≤ (β - α) / (N_k k : ℝ) :=
      fun k => exists_nearest_uniform_grid_point hαβ (Nat.succ_pos (φ k)) ht
    choose j_k hj_mem hj_dist using hgrid_near
    have hmesh_tend : Tendsto (fun k : ℕ => (β - α) / (N_k k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ => (β - α) * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1.const_mul (β - α)
      refine squeeze_zero (fun k => div_nonneg (sub_pos.mpr hαβ).le (by positivity)) (fun k => ?_) h2
      have hφ_ge : (k : ℝ) + 1 ≤ (N_k k : ℝ) := by
        dsimp only [N_k]; push_cast
        linarith [show (k : ℝ) ≤ (φ k : ℝ) from Nat.cast_le.mpr (hφ_mono.id_le k)]
      calc (β - α) / (N_k k : ℝ)
          ≤ (β - α) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_left (sub_pos.mpr hαβ).le (by positivity) hφ_ge
        _ = (β - α) * (1 / ((k : ℝ) + 1)) := by ring
    have ht_tend : Tendsto (fun k : ℕ => tGrid_k k (j_k k)) atTop (𝓝 t) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hmesh_tend.eventually (gt_mem_nhds hε)] with k hk
      rw [Real.dist_eq]
      exact (hj_dist k).trans_lt hk
    have hγ_tend : Tendsto (fun k : ℕ => γ (tGrid_k k (j_k k))) atTop (𝓝 (γ t)) :=
      (hγ.continuousWithinAt ht).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
          (Eventually.of_forall hj_mem))
    have hdiff_tend : Tendsto (fun k : ℕ => γ (tGrid_k k (j_k k)) - vSeq (φ k))
        atTop (𝓝 (γ t - v)) :=
      hγ_tend.sub hv_tend
    have hmem_lamK : γ t - v ∈ lam0 • K :=
      hlamK_closed.mem_of_tendsto hdiff_tend
        (Eventually.of_forall fun k => hvSeq_grid (φ k) (j_k k))
    rcases hmem_lamK with ⟨q, hqK, hq_eq⟩
    refine ⟨q, hqK, ?_⟩
    dsimp only at hq_eq ⊢
    rw [hq_eq]; abel
  -- Step 4: Illumination when `γ[α, β] ⊆ ∂K`.
  refine ⟨⟨hlam0_ge, hlam0_lt1⟩, v, hcover_curve, fun hγ_fr => ?_⟩
  have hlamK_sub_int : lam0 • K ⊆ interior K := by
    rintro _ ⟨q, hqK, rfl⟩
    have hcomb := convex_interior_segment_of_mem hK.convex h0 hqK
      (sub_pos.mpr hlam0_lt1) (by linarith : 1 - lam0 ≤ 1)
    simpa [sub_sub_cancel] using hcomb
  have hsub_int : ∀ x ∈ γ '' Set.Icc α β, x - v ∈ interior K := by
    intro x hx
    rcases hcover_curve hx with ⟨q, hqK, hq_eq⟩
    dsimp only at hq_eq
    have hxv : x - v = lam0 • q := by rw [← hq_eq]; abel
    rw [hxv]
    exact hlamK_sub_int ⟨q, hqK, rfl⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hα_mem : γ α ∈ γ '' Set.Icc α β := ⟨α, ⟨le_rfl, hαβ.le⟩, rfl⟩
    have hα_fr : γ α ∈ frontier K := hγ_fr hα_mem
    have hα_int : γ α - v ∈ interior K := hsub_int (γ α) hα_mem
    rw [hv0, sub_zero] at hα_int
    exact hα_fr.2 hα_int
  refine ⟨hv_ne, fun x hx => ⟨neg_ne_zero.mpr hv_ne, 1, zero_lt_one, ?_⟩⟩
  rw [one_smul, ← sub_eq_add_neg]
  exact hsub_int x hx

end

end Hadwiger3D
