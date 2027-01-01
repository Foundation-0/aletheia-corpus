import Ising.Shared.HighField.Operator.TorusLogZ

/-!
# AOO construction, stage S7: the gauge identity and the Perron squeeze

* `aooTransferPerron_tendsto_log_trace`: for a matrix `T` with positive entries and a positive
  right eigenvector `T r = λ r`, `λ > 0`, the traces of the powers are squeezed,
  `a D λ^M ≤ tr T^M ≤ D λ^M` for `M ≥ 1` (`D` the dimension, `a > 0` a constant), without any
  spectral-gap input; hence `(c M)⁻¹ log tr T^M → c⁻¹ log λ`.
* `aooTransfer_apply_eq`: with occupancies `n = (1 - σ)/2`, `m = (1 - τ)/2`, `W = e^{-6K}`,
  `T(n, m) = e^{(3K + h) N} W^{|n|} W^{-|m|} ∏_{i ∈ m} α_i(n)` ((8.1) of the source);
* `aooTransfer_mulVec_gauge`: `(T r_u)(n) = e^{(3K + h) N} W^{|n|} Z_L(u; n)` for
  `r_u(m) = W^{|m|} e^{u(m)}` (the gauge identity (8.2));
* `aooTransfer_tendsto_log_trace_of_fixed`: if the real potential `u` solves
  `u(n) = log Z_L(u; n) - log Z_L(u; ∅)`, then `r_u` is a positive eigenvector with eigenvalue
  `e^{(3K + h) N} Z_L(u; ∅)`, and the trace limit (8.3) follows.
-/

open Filter Topology Finset

namespace Ising3D

/-- The powers of a matrix with nonnegative entries have nonnegative entries. -/
theorem aooTransferPerron_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (hT : ∀ i j, 0 ≤ T i j) (M : ℕ) (i j : ι) : 0 ≤ (T ^ M) i j := by
  induction M generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hT l j)

/-- An eigenvector of a matrix is an eigenvector of its powers: `T r = λ r` gives
`T^M r = λ^M r`. -/
theorem aooTransferPerron_pow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) {lam : ℝ} {r : ι → ℝ} (hTr : T.mulVec r = lam • r) (M : ℕ) :
    (T ^ M).mulVec r = lam ^ M • r := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hpow : lam ^ (k + 1) = lam * lam ^ k := by ring
    rw [pow_succ, ← Matrix.mulVec_mulVec, hTr, Matrix.mulVec_smul, ih, smul_smul, hpow]

/-- **Two-sided trace bound**: if the matrix `T` has positive entries and `T r = λ r` for a
positive vector `r` and `λ > 0`, then there is a constant `c₁ > 0` with
`c₁ λ^M ≤ tr T^M ≤ D λ^M` for all `M ≥ 1`, `D` the dimension. With `a` the least entry of `T`
and `r_min`, `r_max` the extreme entries of `r`, one may take `c₁ = D a r_min / (r_max λ)`. -/
theorem aooTransferPerron_trace_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℝ) (hT : ∀ i j, 0 < T i j) {lam : ℝ} {r : ι → ℝ} (hlam : 0 < lam)
    (hr : ∀ i, 0 < r i) (hTr : T.mulVec r = lam • r) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ M : ℕ, 1 ≤ M →
      c₁ * lam ^ M ≤ (T ^ M).trace ∧ (T ^ M).trace ≤ Fintype.card ι * lam ^ M := by
  have hpow := aooTransferPerron_pow_nonneg T fun i j ↦ (hT i j).le
  have hrow : ∀ (M : ℕ) (i : ι), ∑ j, (T ^ M) i j * r j = lam ^ M * r i := by
    intro M i
    have h := congrFun (aooTransferPerron_pow_mulVec T hTr M) i
    simpa [Matrix.mulVec, dotProduct] using h
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (ι × ι))
    (fun q ↦ T q.1 q.2) Finset.univ_nonempty
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) r
    Finset.univ_nonempty
  obtain ⟨imin, -, himin⟩ := Finset.exists_min_image (Finset.univ : Finset ι) r
    Finset.univ_nonempty
  have ha0 : 0 < T p.1 p.2 := hT _ _
  have hale : ∀ i j, T p.1 p.2 ≤ T i j := fun i j ↦ hp (i, j) (Finset.mem_univ _)
  have hrmax : 0 < r imax := hr _
  have hrmin : 0 < r imin := hr _
  have hD : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card ι * (T p.1 p.2 * r imin / (r imax * lam)), by positivity,
    fun M hM ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    have hdiag : ∀ i, T p.1 p.2 * r imin / (r imax * lam) * lam ^ (k + 1) ≤
        (T ^ (k + 1)) i i := by
      intro i
      have h1 : (T ^ (k + 1)) i i = ∑ j, (T ^ k) i j * T j i := by
        rw [pow_succ, Matrix.mul_apply]
      have h2 : ∑ j, (T ^ k) i j * (T p.1 p.2 / r imax * r j) ≤ ∑ j, (T ^ k) i j * T j i := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hpow k i j)
        calc T p.1 p.2 / r imax * r j ≤ T p.1 p.2 / r imax * r imax := by
              gcongr
              exact himax j (Finset.mem_univ _)
          _ = T p.1 p.2 := by field_simp
          _ ≤ T j i := hale j i
      have h3 : ∑ j, (T ^ k) i j * (T p.1 p.2 / r imax * r j) =
          T p.1 p.2 / r imax * (lam ^ k * r i) := by
        rw [← hrow k i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have h4 : T p.1 p.2 * r imin / (r imax * lam) * lam ^ (k + 1) ≤
          T p.1 p.2 / r imax * (lam ^ k * r i) := by
        have h5 : T p.1 p.2 * r imin / (r imax * lam) * lam ^ (k + 1) =
            T p.1 p.2 / r imax * (lam ^ k * r imin) := by
          field_simp
          ring
        rw [h5]
        gcongr
        exact himin i (Finset.mem_univ _)
      linarith
    calc (Fintype.card ι : ℝ) * (T p.1 p.2 * r imin / (r imax * lam)) * lam ^ (k + 1)
        = ∑ _i : ι, T p.1 p.2 * r imin / (r imax * lam) * lam ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ ∑ i, (T ^ (k + 1)) i i := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (T ^ (k + 1)).trace := rfl
  · have hdiag : ∀ i, (T ^ M) i i ≤ lam ^ M := by
      intro i
      have h1 : (T ^ M) i i * r i ≤ ∑ j, (T ^ M) i j * r j :=
        Finset.single_le_sum (f := fun j ↦ (T ^ M) i j * r j)
          (fun j _ ↦ mul_nonneg (hpow M i j) (hr j).le) (Finset.mem_univ i)
      rw [hrow M i] at h1
      exact le_of_mul_le_mul_right h1 (hr i)
    calc (T ^ M).trace = ∑ i, (T ^ M) i i := rfl
      _ ≤ ∑ _i : ι, lam ^ M := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = Fintype.card ι * lam ^ M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Perron squeeze**: if the matrix `T` has positive entries and `T r = λ r` for a positive
vector `r` and `λ > 0`, then `(c M)⁻¹ log tr T^M → c⁻¹ log λ` as `M → ∞` (for `c > 0`). -/
theorem aooTransferPerron_tendsto_log_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℝ) (hT : ∀ i j, 0 < T i j) {lam : ℝ} {r : ι → ℝ} (hlam : 0 < lam)
    (hr : ∀ i, 0 < r i) (hTr : T.mulVec r = lam • r) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℕ ↦ Real.log ((T ^ M).trace) / (c * M)) atTop
      (𝓝 (Real.log lam / c)) := by
  obtain ⟨c₁, hc₁, hb⟩ := aooTransferPerron_trace_bounds T hT hlam hr hTr
  have hD : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlim : ∀ x : ℝ, Tendsto (fun M : ℕ ↦ Real.log lam / c + x / (c * M)) atTop
      (𝓝 (Real.log lam / c)) := by
    intro x
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (x / c)).const_add (Real.log lam / c)
    rw [add_zero] at h0
    refine h0.congr fun M ↦ ?_
    rw [div_mul_eq_div_div]
  have hsplit : ∀ (x : ℝ) (M : ℕ), 1 ≤ M → Real.log lam / c + x / (c * M) =
      (x + M * Real.log lam) / (c * M) := by
    intro x M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (Real.log c₁))
    (hlim (Real.log (Fintype.card ι))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hpos : 0 < c₁ * lam ^ M := by positivity
    have hlog := Real.log_le_log hpos (hb M hM).1
    rw [Real.log_mul hc₁.ne' (pow_pos hlam M).ne', Real.log_pow] at hlog
    rw [hsplit _ M hM]
    gcongr
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hpos : 0 < (T ^ M).trace := lt_of_lt_of_le (by positivity) (hb M hM).1
    have hlog := Real.log_le_log hpos (hb M hM).2
    rw [Real.log_mul hD.ne' (pow_pos hlam M).ne', Real.log_pow] at hlog
    rw [hsplit _ M hM]
    gcongr

/-- **Spin sums in occupancy variables**: for the spins `σ_i = 1 - 2 [i ∈ m]` of an occupancy
configuration `m`, `Σ_i σ_i A_i = Σ_i A_i - 2 Σ_{i ∈ m} A_i`. -/
theorem aooTransfer_sum_spin_mul {α : Type*} [Fintype α] [DecidableEq α] (m : Finset α)
    (A : α → ℝ) : ∑ i, aooSpinOf m i * A i = ∑ i, A i - 2 * ∑ i ∈ m, A i := by
  have h : ∑ i ∈ m, A i = ∑ i, if i ∈ m then A i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold aooSpinOf
  split_ifs <;> ring

/-- **Translated spin sums**: on a finite additive group, the total spin of an occupancy
configuration `n` is unchanged by a translation, `Σ_i σ_{i + d} = N - 2 |n|`, `N` the number
of sites. -/
theorem aooTransfer_sum_spin_shift {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (n : Finset α) (d : α) :
    ∑ i, aooSpinOf n (i + d) = (Fintype.card α : ℝ) - 2 * n.card := by
  rw [Fintype.sum_equiv (Equiv.addRight d) (fun i ↦ aooSpinOf n (i + d)) (aooSpinOf n)
    fun i ↦ rfl]
  have h := aooTransfer_sum_spin_mul n fun _ ↦ (1 : ℝ)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

/-- **The activity as an exponential**: at `w = e^{-2K}`, `z = e^{-2h}`,
`α_i(n) = exp(-2h - 4K #{j : i + d_j ∉ n})`. -/
theorem aooTransfer_alpha_eq_exp (L : ℕ) (K h : ℝ) (i : AooTL L) (n : Finset (AooTL L)) :
    aooTorusAlphaR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) i n =
      Real.exp (-2 * h + ∑ j : Fin 3,
        if i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) ∈ n then 0 else -4 * K) := by
  unfold aooTorusAlphaR
  rw [Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [Real.exp_zero]
  · rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring

variable (L : ℕ) [NeZero L]

/-- **The exponent of the transfer matrix in occupancy variables**: for any three offsets
`d_j` on the torus, with `σ = 1 - 2 [· ∈ n]`, `τ = 1 - 2 [· ∈ m]` and `N = L²`,
`Σ_i τ_i (K Σ_j σ_{i + d_j} + h) = (3K + h) N - 6K |n| + 6K |m|
  + Σ_{i ∈ m} (-2h - 4K #{j : i + d_j ∉ n})`. -/
theorem aooTransfer_exponent_eq (K h : ℝ) (d : Fin 3 → AooTL L) (n m : Finset (AooTL L)) :
    ∑ i : AooTL L, aooSpinOf m i * (∑ j : Fin 3, K * aooSpinOf n (i + d j) + h) =
      (3 * K + h) * (L : ℝ) ^ 2 + n.card * (-6 * K) +
        (m.card * (6 * K) +
          ∑ i ∈ m, (-2 * h + ∑ j : Fin 3, if i + d j ∈ n then 0 else -4 * K)) := by
  have hN : (Fintype.card (AooTL L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h1 : ∑ i : AooTL L, (∑ j : Fin 3, K * aooSpinOf n (i + d j) + h) =
      (3 * K + h) * (L : ℝ) ^ 2 + n.card * (-6 * K) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hN]
    simp only [← Finset.mul_sum, aooTransfer_sum_spin_shift, hN]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hpt : ∀ i : AooTL L, -2 * (∑ j : Fin 3, K * aooSpinOf n (i + d j) + h) =
      6 * K + (-2 * h + ∑ j : Fin 3, if i + d j ∈ n then 0 else -4 * K) := by
    intro i
    simp only [Fin.sum_univ_three, aooSpinOf]
    split_ifs <;> ring
  have h2 : -2 * ∑ i ∈ m, (∑ j : Fin 3, K * aooSpinOf n (i + d j) + h) =
      m.card * (6 * K) +
        ∑ i ∈ m, (-2 * h + ∑ j : Fin 3, if i + d j ∈ n then 0 else -4 * K) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
  rw [aooTransfer_sum_spin_mul, h1]
  linarith

/-- **The transfer matrix in occupancy variables** ((8.1) of the source): with `W = e^{-6K}`,
`T(n, m) = e^{(3K + h) N} W^{|n|} W^{-|m|} ∏_{i ∈ m} α_i(n)`, `N = L²`, the activities being
taken at `w = e^{-2K}`, `z = e^{-2h}`. -/
theorem aooTransfer_apply_eq (K h : ℝ) (n m : Finset (AooTL L)) :
    aooTransfer L K h n m =
      Real.exp ((3 * K + h) * (L : ℝ) ^ 2) * Real.exp (-6 * K) ^ n.card *
        (Real.exp (6 * K) ^ m.card *
          ∏ i ∈ m, aooTorusAlphaR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) i n) := by
  simp only [aooTransfer_alpha_eq_exp]
  rw [← Real.exp_sum, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  unfold aooTransfer
  congr 1
  exact aooTransfer_exponent_eq L K h
    (fun j ↦ (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L))) n m

/-- **Gauge identity** ((8.2) of the source): for a real potential `u` and
`r_u(m) = W^{|m|} e^{u(m)}`, `W = e^{-6K}`,
`(T r_u)(n) = e^{(3K + h) N} W^{|n|} Z_L(u; n)`. -/
theorem aooTransfer_mulVec_gauge (K h : ℝ) (u : Finset (AooTL L) → ℝ)
    (n : Finset (AooTL L)) :
    (aooTransfer L K h).mulVec (fun m ↦ Real.exp (-6 * K) ^ m.card * Real.exp (u m)) n =
      Real.exp ((3 * K + h) * (L : ℝ) ^ 2) * Real.exp (-6 * K) ^ n.card *
        aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u n := by
  unfold aooTorusZR
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [aooTransfer_apply_eq]
  have h1 : Real.exp (6 * K) ^ m.card * Real.exp (-6 * K) ^ m.card = 1 := by
    rw [← mul_pow, ← Real.exp_add]
    have h0 : 6 * K + -6 * K = 0 := by ring
    rw [h0, Real.exp_zero, one_pow]
  linear_combination (Real.exp ((3 * K + h) * (L : ℝ) ^ 2) * Real.exp (-6 * K) ^ n.card *
    Real.exp (u m) * ∏ i ∈ m, aooTorusAlphaR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) i n) * h1

/-- **Trace limit from a real fixed potential**: if the real potential `u` solves the
eigenvector equation `u(n) = log Z_L(u; n) - log Z_L(u; ∅)` at `w = e^{-2K}`, `z = e^{-2h}`,
then `(L² M)⁻¹ log tr T^M → 3K + h + L⁻² log Z_L(u; ∅)`. -/
theorem aooTransfer_tendsto_log_trace_of_fixed (K h : ℝ) {u : Finset (AooTL L) → ℝ}
    (hu : ∀ n, u n = Real.log (aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u n) -
      Real.log (aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅)) :
    Tendsto (fun M : ℕ ↦ Real.log ((aooTransfer L K h ^ M).trace) / ((L : ℝ) ^ 2 * M)) atTop
      (𝓝 (3 * K + h +
        Real.log (aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅) /
          (L : ℝ) ^ 2)) := by
  have hZpos : ∀ n, 0 < aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u n :=
    fun n ↦ aooTorusZR_pos L _ (Real.exp_pos _).le u n
  have hexpu : ∀ n, aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u n =
      aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅ * Real.exp (u n) := by
    intro n
    have h1 : Real.exp (u n) = aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u n /
        aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅ := by
      rw [hu n, Real.exp_sub, Real.exp_log (hZpos n), Real.exp_log (hZpos ∅)]
    rw [h1, mul_div_cancel₀ _ (hZpos ∅).ne']
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hN : 0 < (L : ℝ) ^ 2 := by positivity
  have hlam : 0 < Real.exp ((3 * K + h) * (L : ℝ) ^ 2) *
      aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅ :=
    mul_pos (Real.exp_pos _) (hZpos ∅)
  have hTr : (aooTransfer L K h).mulVec
      (fun m ↦ Real.exp (-6 * K) ^ m.card * Real.exp (u m)) =
      (Real.exp ((3 * K + h) * (L : ℝ) ^ 2) *
        aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅) •
        (fun m : Finset (AooTL L) ↦ Real.exp (-6 * K) ^ m.card * Real.exp (u m)) := by
    funext n
    rw [aooTransfer_mulVec_gauge, Pi.smul_apply, smul_eq_mul, hexpu n]
    ring
  have key := aooTransferPerron_tendsto_log_trace (aooTransfer L K h)
    (fun n m ↦ Real.exp_pos _) hlam (fun m ↦ by positivity) hTr hN
  have hval : Real.log (Real.exp ((3 * K + h) * (L : ℝ) ^ 2) *
      aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅) / (L : ℝ) ^ 2 =
      3 * K + h + Real.log (aooTorusZR L (Real.exp (-2 * K)) (Real.exp (-2 * h)) u ∅) /
        (L : ℝ) ^ 2 := by
    rw [Real.log_mul (Real.exp_pos _).ne' (hZpos ∅).ne', Real.log_exp]
    field_simp
  rw [hval] at key
  exact key

end Ising3D
