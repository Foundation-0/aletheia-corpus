import Ising.Shared.Foundations.Prelude

/-!
# Coefficientwise convergence from pointwise convergence

A family of power series with coefficients bounded by `1/n` whose sums converge pointwise on
`(0, 1)` converges coefficientwise, and the limit of the sums is the sum of the limit series.
-/

open Filter Topology

namespace Ising3D

/-- Tannery's theorem for power series on `[0,1)`: termwise convergence of coefficients bounded
by `1` gives convergence of the sums. -/
lemma tendsto_tsum_mul_pow_of_tendsto {ι : Type*} {F : Filter ι} (c : ι → ℕ → ℝ) (b : ℕ → ℝ)
    (hc : ∀ i n, |c i n| ≤ 1) (hcb : ∀ n, Tendsto (fun i ↦ c i n) F (𝓝 (b n)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun i ↦ ∑' n, c i n * x ^ n) F (𝓝 (∑' n, b n * x ^ n)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ x ^ n)
    (summable_geometric_of_lt_one hx0 hx1) (fun n ↦ (hcb n).mul_const _)
    (Eventually.of_forall fun i n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0]
  exact mul_le_of_le_one_left (pow_nonneg hx0 n) (hc i n)

/-- A power series with coefficients bounded by `2` whose sum vanishes on `(0,1)` has all
coefficients zero. -/
lemma eq_zero_of_tsum_mul_pow_eq_zero (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 2)
    (h : ∀ x : ℝ, 0 < x → x < 1 → ∑' n, d n * x ^ n = 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hne
    have hpos : 0 < |d n| := abs_pos.mpr hne
    set x : ℝ := min (1 / 2) (|d n| / 8)
    have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
    have hx2 : x ≤ 1 / 2 := min_le_left _ _
    have hx8 : x ≤ |d n| / 8 := min_le_right _ _
    have hx1 : x < 1 := by linarith
    have hsum : Summable (fun m ↦ d m * x ^ m) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hx0.le hx1).mul_left 2) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_right (hd m) (by positivity)
    have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
    rw [h x hx0 hx1, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
      rw [ih m (Finset.mem_range.mp hm), zero_mul], zero_add] at hsplit
    have htail : |∑' k, d (k + (n + 1)) * x ^ (k + (n + 1))| ≤
        2 * x ^ (n + 1) * (1 - x)⁻¹ := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded
        ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left (2 * x ^ (n + 1))) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0, pow_add]
      have := hd (k + (n + 1))
      have := pow_pos hx0 k
      have := pow_pos hx0 (n + 1)
      calc |d (k + (n + 1))| * (x ^ k * x ^ (n + 1)) ≤ 2 * (x ^ k * x ^ (n + 1)) := by
            gcongr
        _ = 2 * x ^ (n + 1) * x ^ k := by ring
    have hinv : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    have hxn : 0 < x ^ n := pow_pos hx0 n
    have hmain : |d n| * x ^ n ≤ 4 * x * x ^ n := by
      have heq : d n * x ^ n = -∑' k, d (k + (n + 1)) * x ^ (k + (n + 1)) := by linarith
      have h1 : |d n| * x ^ n = |∑' k, d (k + (n + 1)) * x ^ (k + (n + 1))| := by
        rw [← abs_of_pos hxn, ← abs_mul, heq, abs_neg]
      rw [h1]
      calc _ ≤ 2 * x ^ (n + 1) * (1 - x)⁻¹ := htail
        _ ≤ 2 * x ^ (n + 1) * 2 := by gcongr
        _ = 4 * x * x ^ n := by ring
    have hle : |d n| ≤ 4 * x := le_of_mul_le_mul_right hmain hxn
    linarith

/-- Pointwise convergence on `(0,1)` plus the uniform bound `|c_n| ≤ 1/n` gives coefficientwise
convergence and identifies the limit function. -/
theorem exists_tendsto_coeff_of_tendsto_tsum {ι : Type*} (l : Filter ι) [l.NeBot]
    (c : ι → ℕ → ℝ) (g : ℝ → ℝ) (h0 : ∀ i, c i 0 = 0)
    (hb : ∀ i n, 1 ≤ n → |c i n| ≤ 1 / n)
    (hg : ∀ x : ℝ, 0 < x → x < 1 → Tendsto (fun i ↦ ∑' n : ℕ, c i n * x ^ n) l (𝓝 (g x))) :
    ∃ b : ℕ → ℝ, (∀ n, Tendsto (fun i ↦ c i n) l (𝓝 (b n))) ∧ b 0 = 0 ∧
      (∀ n, 1 ≤ n → |b n| ≤ 1 / n) ∧
      ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n : ℕ ↦ b n * x ^ n) (g x) := by
  have hc1 : ∀ i n, |c i n| ≤ 1 := by
    intro i n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0 i]
    · refine (hb i n hn).trans ?_
      rw [div_le_one (by exact_mod_cast hn)]
      exact_mod_cast hn
  -- along every ultrafilter finer than `l`, the coefficients converge and the limit series
  -- sums to `g` on `(0,1)`
  have key : ∀ V : Ultrafilter ι, ↑V ≤ l → ∃ b : ℕ → ℝ, (∀ n, |b n| ≤ 1) ∧
      (∀ n, Tendsto (fun i ↦ c i n) V (𝓝 (b n))) ∧
      ∀ x : ℝ, 0 < x → x < 1 → ∑' n, b n * x ^ n = g x := by
    intro V hV
    have hex : ∀ n, ∃ a ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun i ↦ c i n) V (𝓝 a) := by
      intro n
      have hmem : Set.Icc (-1 : ℝ) 1 ∈ V.map (fun i ↦ c i n) := by
        rw [Ultrafilter.mem_map]
        exact Filter.univ_mem' fun i ↦ abs_le.mp (hc1 i n)
      obtain ⟨a, ha, hle⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
      exact ⟨a, ha, by rwa [Ultrafilter.coe_map] at hle⟩
    choose b hbI hbT using hex
    refine ⟨b, fun n ↦ abs_le.mpr (hbI n), hbT, fun x hx0 hx1 ↦ ?_⟩
    exact tendsto_nhds_unique (tendsto_tsum_mul_pow_of_tendsto c b hc1 hbT hx0.le hx1)
      ((hg x hx0 hx1).mono_left hV)
  obtain ⟨b, hb1, -, hbg⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  have hT : ∀ n, Tendsto (fun i ↦ c i n) l (𝓝 (b n)) := by
    intro n
    rw [tendsto_iff_ultrafilter]
    intro V hV
    obtain ⟨b', hb'1, hb'T, hb'g⟩ := key V hV
    have hbb : ∀ m, b' m - b m = 0 := by
      refine eq_zero_of_tsum_mul_pow_eq_zero (fun m ↦ b' m - b m)
        (fun m ↦ (abs_sub _ _).trans (by linarith [hb'1 m, hb1 m])) fun x hx0 hx1 ↦ ?_
      have hs : ∀ a : ℕ → ℝ, (∀ m, |a m| ≤ 1) → Summable (fun m ↦ a m * x ^ m) := by
        intro a ha
        refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0.le hx1) fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
        exact mul_le_of_le_one_left (by positivity) (ha m)
      simp_rw [sub_mul]
      rw [(hs b' hb'1).tsum_sub (hs b hb1), hb'g x hx0 hx1, hbg x hx0 hx1, sub_self]
    have := hb'T n
    rwa [show b' n = b n by linarith [hbb n]] at this
  refine ⟨b, hT, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hT 0) ?_
    simp_rw [h0]
    exact tendsto_const_nhds
  · intro n hn
    exact le_of_tendsto' (hT n).abs fun i ↦ hb i n hn
  · intro x hx0 hx1
    have hsum : Summable (fun n ↦ b n * x ^ n) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0.le hx1) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
      exact mul_le_of_le_one_left (by positivity) (hb1 m)
    rw [← hbg x hx0 hx1]
    exact hsum.hasSum

end Ising3D
