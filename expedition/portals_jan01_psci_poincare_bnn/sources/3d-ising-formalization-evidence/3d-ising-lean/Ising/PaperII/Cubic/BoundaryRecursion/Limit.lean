import Ising.PaperII.Cubic.BoundaryRecursion.Real

/-!
# The real thermodynamic limit on `[0, 1]³` (stage AD)

`manuscript/cubic_ising_ams.tex`, Theorem 4.2 (`bulk:thermodynamic`, tex 677-763), cube part:

* `cubAD_tendsto_f`, `cubAD_tendstoUniformlyOn_f`: `f_N(t) = N⁻³ log P^□_N(t) → φ₃(t)` for every
  `t ∈ [0, 1]³` (endpoints `t_i = 1` included), uniformly on `[0, 1]³`;
* `cubAD_phi3_error`: `0 ≤ φ₃(t) - f_L(t) ≤ A(t)/L ≤ 3 log 2 / L` for every `L ≥ 1`;
* `cubAD_sum_dyadic_eq`, `cubAD_hasSum_dyadic`, `cubAD_tendstoUniformlyOn_dyadic`: the dyadic
  series `φ₃ = Σ_m log Q_{2^m} / (8 · 2^{3m})`, with partial sums `f_{2^M}` converging uniformly.

Proof route: the sandwich `cubAD_f_sandwich` makes `(f_N(t))_N` a Cauchy sequence, so it
converges to its `limUnder` `φ₃(t)`; letting `N → ∞` in the sandwich gives the error bound, which
is uniform in `t` and yields both uniform convergence statements.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-! ### Helpers -/

/-- For `1 ≤ L ≤ n` and `t ∈ [0, 1]³`, `|f_n(t) - f_L(t)| ≤ A(t)/L + 3L A(t)/n`. -/
theorem cubAD_li_abs_le (L n : ℕ) (hL : 1 ≤ L) (hLn : L ≤ n) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    |cubAD_f n t - cubAD_f L t| ≤ cubAD_A t / L + 3 * L * cubAD_A t / n := by
  obtain ⟨h1, h2⟩ := cubAD_f_sandwich L n hL hLn ht
  have hAL : 0 ≤ cubAD_A t / L := div_nonneg (cubAD_A_nonneg ht) (Nat.cast_nonneg L)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ### Convergence -/

/-- `N⁻³ log P^□_N(t) → φ₃(t)` for every `t ∈ [0, 1]³` (eq. `bulk:real-pressure`,
tex 679-685). -/
theorem cubAD_tendsto_f {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    Tendsto (fun N : ℕ ↦ cubAD_f N t) atTop (𝓝 (cubAD_phi3 t)) := by
  have hc : CauchySeq (fun N : ℕ ↦ cubAD_f N t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hA := cubAD_A_nonneg ht
    obtain ⟨L, hL⟩ := exists_nat_gt (4 * cubAD_A t / ε)
    have hLpos : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hLpos)
    obtain ⟨K, hK⟩ := exists_nat_gt (12 * L * cubAD_A t / ε)
    have hAL : cubAD_A t / L < ε / 4 := by
      rw [div_lt_iff₀ hLpos]
      have := (div_lt_iff₀ hε).1 hL
      linarith
    have bound : ∀ n ≥ max K L, |cubAD_f n t - cubAD_f L t| < ε / 2 := by
      intro n hn
      have hLn : L ≤ n := le_of_max_le_right hn
      have hKn : (K : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
      have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hLpos (by exact_mod_cast hLn)
      have h3 : 3 * L * cubAD_A t / n < ε / 4 := by
        rw [div_lt_iff₀ hnpos]
        have := (div_lt_iff₀ hε).1 hK
        nlinarith
      have := cubAD_li_abs_le L n hL1 hLn ht
      linarith
    refine ⟨max K L, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc |cubAD_f m t - cubAD_f n t|
        ≤ |cubAD_f m t - cubAD_f L t| + |cubAD_f L t - cubAD_f n t| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [abs_sub_comm (cubAD_f L t)]
          exact add_lt_add (bound m hm) (bound n hn)
      _ = ε := by ring
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- The basic error bound (eq. `bulk:basic-error`, tex 686-691): for every `L ≥ 1` and
`t ∈ [0, 1]³`, `0 ≤ φ₃(t) - f_L(t) ≤ A(t)/L ≤ 3 log 2 / L`. -/
theorem cubAD_phi3_error (L : ℕ) (hL : 1 ≤ L) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 ≤ cubAD_phi3 t - cubAD_f L t ∧ cubAD_phi3 t - cubAD_f L t ≤ cubAD_A t / L ∧
      cubAD_A t / L ≤ 3 * Real.log 2 / L := by
  have hlim := cubAD_tendsto_f ht
  have h0 : Tendsto (fun N : ℕ ↦ 3 * L * cubAD_A t / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hev : ∀ᶠ N : ℕ in atTop, L ≤ N := eventually_ge_atTop L
  refine ⟨?_, ?_, div_le_div_of_nonneg_right (cubAD_A_le ht) (Nat.cast_nonneg L)⟩
  · have h1 : Tendsto (fun N : ℕ ↦ cubAD_f L t - 3 * L * cubAD_A t / (N : ℝ)) atTop
        (𝓝 (cubAD_f L t - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    have := le_of_tendsto_of_tendsto h1 hlim
      (hev.mono fun N hN ↦ (cubAD_f_sandwich L N hL hN ht).1)
    linarith
  · have h2 : Tendsto (fun N : ℕ ↦ cubAD_f L t + cubAD_A t / L + 3 * L * cubAD_A t / (N : ℝ))
        atTop (𝓝 (cubAD_f L t + cubAD_A t / L + 0)) := tendsto_const_nhds.add h0
    rw [add_zero] at h2
    have := le_of_tendsto_of_tendsto hlim h2
      (hev.mono fun N hN ↦ (cubAD_f_sandwich L N hL hN ht).2)
    linarith

/-- The convergence `f_N → φ₃` is uniform on `[0, 1]³` (tex 685, 760-763). -/
theorem cubAD_tendstoUniformlyOn_f :
    TendstoUniformlyOn (fun N : ℕ ↦ cubAD_f N) cubAD_phi3 atTop
      (Set.Icc (0 : Fin 3 → ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * Real.log 2 / ε)
  filter_upwards [eventually_ge_atTop (max K 1)] with n hn t ht
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨h1, h2, h3⟩ := cubAD_phi3_error n hn1 ht
  rw [Real.dist_eq, abs_of_nonneg h1]
  have h4 : 3 * Real.log 2 / n < ε := by
    rw [div_lt_iff₀ hnpos]
    have := (div_lt_iff₀ hε).1 hK
    nlinarith
  linarith

/-! ### The dyadic series -/

/-- The telescoping identity `f_{2^M} = Σ_{m < M} log Q_{2^m} / (8 · 2^{3m})` (tex 714-720). -/
theorem cubAD_sum_dyadic_eq (M : ℕ) {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    ∑ m ∈ Finset.range M, Real.log (cubAD_Q (2 ^ m) t) / (8 * (2 : ℝ) ^ (3 * m)) =
      cubAD_f (2 ^ M) t := by
  induction M with
  | zero => simp [cubAD_f, cubAD_re_P_one]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h := cubAD_f_double_sub (2 ^ M) Nat.one_le_two_pow ht
    have hc : ((2 ^ M : ℕ) : ℝ) ^ 3 = (2 : ℝ) ^ (3 * M) := by
      push_cast
      rw [← pow_mul, mul_comm]
    rw [hc] at h
    rw [show 2 ^ (M + 1) = 2 * 2 ^ M from pow_succ' 2 M]
    linarith

/-- The dyadic series (eq. `bulk:dyadic-series`, tex 692-698):
`φ₃(t) = Σ_{m ≥ 0} log Q_{2^m}(t) / (8 · 2^{3m})` for every `t ∈ [0, 1]³`. -/
theorem cubAD_hasSum_dyadic {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    HasSum (fun m : ℕ ↦ Real.log (cubAD_Q (2 ^ m) t) / (8 * (2 : ℝ) ^ (3 * m)))
      (cubAD_phi3 t) := by
  have hnn : ∀ m : ℕ, 0 ≤ Real.log (cubAD_Q (2 ^ m) t) / (8 * (2 : ℝ) ^ (3 * m)) :=
    fun m ↦ div_nonneg (Real.log_nonneg (cubAD_Q_bounds _ ht).1) (by positivity)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  exact ((cubAD_tendsto_f ht).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr
    fun n ↦ (cubAD_sum_dyadic_eq n ht).symm

/-- The dyadic series converges uniformly on `[0, 1]³` (tex 699). -/
theorem cubAD_tendstoUniformlyOn_dyadic :
    TendstoUniformlyOn (fun M : ℕ ↦ fun t : Fin 3 → ℝ ↦
        ∑ m ∈ Finset.range M, Real.log (cubAD_Q (2 ^ m) t) / (8 * (2 : ℝ) ^ (3 * m)))
      cubAD_phi3 atTop (Set.Icc (0 : Fin 3 → ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.1 cubAD_tendstoUniformlyOn_f ε hε
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h] with M hM t ht
  simpa only [cubAD_sum_dyadic_eq M ht] using hM t ht

end

end Ising3D
