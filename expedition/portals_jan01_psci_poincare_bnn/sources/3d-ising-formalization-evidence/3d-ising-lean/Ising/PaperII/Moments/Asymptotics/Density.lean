import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAC: the monotone density theorem and the elementary endpoint bound

Generic real analysis used by `cubic_ising_onsager.tex`, l. 3987 (proof of the moment
characterisation (field:spontaneous) of the spontaneous magnetisation). No Ising object occurs.

* `exAC_monotone_density`: for a nonincreasing real sequence `a`, if
  `n ^ (-ρ) * ∑_{k ≤ n} a k → L`, then `n ^ (1 - ρ) * a n → ρ * L` (monotone density theorem,
  Bingham-Goldie-Teugels, Sec. 1.7, in the form used for sequences). No sign condition on `a`
  and no restriction on the real index `ρ` is needed.
* `exAC_summable_antitone`: a nonnegative nonincreasing sequence has a power series which
  converges on `[0, 1)`.
* `exAC_partial_lower`: `(n + 1) * x ^ n * a n ≤ ∑ a k x ^ k` for `0 ≤ x ≤ 1`, the paper's
  "the terms through degree `n` give `S(1 - 1/n) ≥ (n + 1) (1 - 1/n) ^ n M_n`".
* `exAC_sqrt_mul_tendsto_zero_elementary`: the paper's elementary argument for the case of zero
  limit: if `√(1 - x) * ∑ a n x ^ n → 0` as `x → 1⁻`, then `√n * a n → 0`.
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology

/-- Block estimate for the partial sums of a nonincreasing sequence: for `m ≤ n`,
`(n - m) * a n ≤ ∑_{k ≤ n} a k - ∑_{k ≤ m} a k ≤ (n - m) * a m`. -/
theorem exAC_dens_block (a : ℕ → ℝ) (ha : Antitone a) {m n : ℕ} (hmn : m ≤ n) :
    ((n : ℝ) - m) * a n ≤
        ∑ k ∈ Finset.range (n + 1), a k - ∑ k ∈ Finset.range (m + 1), a k ∧
      ∑ k ∈ Finset.range (n + 1), a k - ∑ k ∈ Finset.range (m + 1), a k ≤
        ((n : ℝ) - m) * a m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_range_succ _ (n + 1)]
    have h1 : a (n + 1) ≤ a n := ha (Nat.le_succ n)
    have h2 : a (n + 1) ≤ a m := ha (by omega)
    have h3 : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 hmn)
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    push_cast
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

/-- Dilation of the regularly varying partial sums: if `n ^ (-ρ) * ∑_{k ≤ n} a k → L` and
`lam > 0`, then `n ^ (-ρ) * ∑_{k ≤ ⌊lam * n⌋} a k → lam ^ ρ * L`. -/
theorem exAC_dens_dilate (a : ℕ → ℝ) (ρ L lam : ℝ) (hlam : 0 < lam)
    (hU : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (⌊lam * (n : ℝ)⌋₊ + 1), a k)
      atTop (𝓝 (lam ^ ρ * L)) := by
  have hm : Tendsto (fun n : ℕ => ⌊lam * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_mul_atTop lam hlam
  have hq : Tendsto (fun n : ℕ => ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop
  have hq2 : Tendsto (fun n : ℕ => ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n) ^ ρ) atTop (𝓝 (lam ^ ρ)) :=
    hq.rpow_const (Or.inl hlam.ne')
  refine (hq2.mul (hU.comp hm)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with n hn hmn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < (⌊lam * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hmn
  simp only [Function.comp_apply]
  rw [Real.div_rpow hm'.le hn'.le, Real.rpow_neg hm'.le, Real.rpow_neg hn'.le]
  field_simp

/-- The block quotient: if `n ^ (-ρ) * ∑_{k ≤ n} a k → L`, `lam > 0` and `lam ≠ 1`, then with
`m = ⌊lam * n⌋` the quotient `n ^ (-ρ) * (∑_{k ≤ m} a k - ∑_{k ≤ n} a k) / (m / n - 1)` tends
to `L * ((lam ^ ρ - 1) / (lam - 1))`. -/
theorem exAC_dens_quot (a : ℕ → ℝ) (ρ L lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (hU : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) *
        (∑ k ∈ Finset.range (⌊lam * (n : ℝ)⌋₊ + 1), a k - ∑ k ∈ Finset.range (n + 1), a k) /
          ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n - 1)) atTop
      (𝓝 (L * ((lam ^ ρ - 1) / (lam - 1)))) := by
  have hq : Tendsto (fun n : ℕ => ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop
  have h := ((exAC_dens_dilate a ρ L lam hlam hU).sub hU).div (hq.sub_const 1)
    (sub_ne_zero.2 hlam1)
  have he : (lam ^ ρ * L - L) / (lam - 1) = L * ((lam ^ ρ - 1) / (lam - 1)) := by ring
  rw [he] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply, mul_sub]

/-- Lower block comparison: for a nonincreasing sequence and `lam > 1`, eventually (with
`m = ⌊lam * n⌋ > n`) the block quotient
`n ^ (-ρ) * (∑_{k ≤ m} a k - ∑_{k ≤ n} a k) / (m / n - 1)` is at most `n ^ (1 - ρ) * a n`. -/
theorem exAC_dens_lower (a : ℕ → ℝ) (ρ lam : ℝ) (ha : Antitone a) (hlam : 1 < lam) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ρ) *
        (∑ k ∈ Finset.range (⌊lam * (n : ℝ)⌋₊ + 1), a k - ∑ k ∈ Finset.range (n + 1), a k) /
          ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n - 1) ≤ (n : ℝ) ^ (1 - ρ) * a n := by
  have hq : Tendsto (fun n : ℕ => ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop (zero_le_one.trans hlam.le)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hq.eventually_const_lt hlam] with n hn hmn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (n : ℝ) < (⌊lam * (n : ℝ)⌋₊ : ℝ) := by rwa [one_lt_div hn'] at hmn
  have hle : n ≤ ⌊lam * (n : ℝ)⌋₊ := by exact_mod_cast hmn'.le
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ (-ρ) := Real.rpow_nonneg hn'.le _
  have hpow : (n : ℝ) ^ (1 - ρ) = n * (n : ℝ) ^ (-ρ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_one]
  have hb := mul_le_mul_of_nonneg_left (exAC_dens_block a ha hle).2 hc
  rw [div_le_iff₀ (sub_pos.2 hmn), hpow]
  have he : (n : ℝ) * (n : ℝ) ^ (-ρ) * a n * ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n - 1) =
      (n : ℝ) ^ (-ρ) * (((⌊lam * (n : ℝ)⌋₊ : ℝ) - n) * a n) := by
    field_simp
  rw [he]
  exact hb

/-- Upper block comparison: for a nonincreasing sequence and `0 < lam < 1`, eventually (with
`m = ⌊lam * n⌋ < n`) `n ^ (1 - ρ) * a n` is at most the block quotient
`n ^ (-ρ) * (∑_{k ≤ m} a k - ∑_{k ≤ n} a k) / (m / n - 1)`. -/
theorem exAC_dens_upper (a : ℕ → ℝ) (ρ lam : ℝ) (ha : Antitone a) (hlam0 : 0 < lam)
    (hlam : lam < 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - ρ) * a n ≤ (n : ℝ) ^ (-ρ) *
        (∑ k ∈ Finset.range (⌊lam * (n : ℝ)⌋₊ + 1), a k - ∑ k ∈ Finset.range (n + 1), a k) /
          ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n - 1) := by
  have hq : Tendsto (fun n : ℕ => ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop hlam0.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hq.eventually_lt_const hlam] with n hn hmn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (⌊lam * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) := by rwa [div_lt_one hn'] at hmn
  have hle : ⌊lam * (n : ℝ)⌋₊ ≤ n := by exact_mod_cast hmn'.le
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ (-ρ) := Real.rpow_nonneg hn'.le _
  have hpow : (n : ℝ) ^ (1 - ρ) = n * (n : ℝ) ^ (-ρ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_one]
  have hb := mul_le_mul_of_nonneg_left (exAC_dens_block a ha hle).1 hc
  rw [le_div_iff_of_neg (sub_neg.2 hmn), hpow]
  have he : (n : ℝ) * (n : ℝ) ^ (-ρ) * a n * ((⌊lam * (n : ℝ)⌋₊ : ℝ) / n - 1) =
      -((n : ℝ) ^ (-ρ) * (((n : ℝ) - (⌊lam * (n : ℝ)⌋₊ : ℝ)) * a n)) := by
    field_simp
    ring
  rw [he]
  linarith

/-- The difference quotient of `lam ↦ lam ^ ρ` at `1`: `(lam ^ ρ - 1) / (lam - 1) → ρ` as
`lam → 1`, `lam ≠ 1`. -/
theorem exAC_dens_slope (ρ : ℝ) :
    Tendsto (fun lam : ℝ => (lam ^ ρ - 1) / (lam - 1)) (𝓝[≠] 1) (𝓝 ρ) := by
  have h := Real.hasDerivAt_rpow_const (x := 1) (p := ρ) (Or.inl one_ne_zero)
  rw [hasDerivAt_iff_tendsto_slope] at h
  simp only [Real.one_rpow, mul_one] at h
  refine h.congr fun lam => ?_
  rw [slope_def_field, Real.one_rpow]

/-- Monotone density theorem for sequences (Bingham-Goldie-Teugels, Sec. 1.7; used at
`cubic_ising_onsager.tex`, l. 3987). If the real sequence `a` is nonincreasing and
`n ^ (-ρ) * ∑_{k ≤ n} a k` tends to `L`, then `n ^ (1 - ρ) * a n` tends to `ρ * L`.
The proof compares `a n` with the increments of the partial sums over the blocks
`(n, ⌊λ n⌋]` (`λ > 1`) and `(⌊λ n⌋, n]` (`λ < 1`) and lets `λ → 1`; it needs neither
`0 ≤ a n` nor a restriction on `ρ`. -/
theorem exAC_monotone_density (a : ℕ → ℝ) (ρ L : ℝ) (ha : Antitone a)
    (hU : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ρ) * a n) atTop (𝓝 (ρ * L)) := by
  have hs : Tendsto (fun lam : ℝ => L * ((lam ^ ρ - 1) / (lam - 1))) (𝓝[≠] 1)
      (𝓝 (ρ * L)) := by
    have h := (exAC_dens_slope ρ).const_mul L
    rwa [mul_comm L ρ] at h
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h1 : ∀ᶠ lam in 𝓝[>] (1 : ℝ), b < L * ((lam ^ ρ - 1) / (lam - 1)) :=
      (hs.mono_left (nhdsGT_le_nhdsNE 1)).eventually_const_lt hb
    obtain ⟨lam, hb1, hlam⟩ := (h1.and self_mem_nhdsWithin).exists
    have hlam1 : (1 : ℝ) < lam := hlam
    have hq := exAC_dens_quot a ρ L lam (zero_lt_one.trans hlam1) hlam1.ne' hU
    filter_upwards [hq.eventually_const_lt hb1, exAC_dens_lower a ρ lam ha hlam1] with n h2 h3
    exact h2.trans_le h3
  · have h1 : ∀ᶠ lam in 𝓝[<] (1 : ℝ), L * ((lam ^ ρ - 1) / (lam - 1)) < b :=
      (hs.mono_left (nhdsLT_le_nhdsNE 1)).eventually_lt_const hb
    obtain ⟨lam, hb1, hlam⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have hq := exAC_dens_quot a ρ L lam hlam.1 hlam.2.ne hU
    filter_upwards [hq.eventually_lt_const hb1, exAC_dens_upper a ρ lam ha hlam.1 hlam.2]
      with n h2 h3
    exact h3.trans_lt h2

/-- A nonnegative nonincreasing sequence is bounded by `a 0`, so its power series converges
for `0 ≤ x < 1`. -/
theorem exAC_summable_antitone (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : Summable (fun n : ℕ => a n * x ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha0 n) (pow_nonneg hx0 n))
    (fun n => ?_) ((summable_geometric_of_lt_one hx0 hx1).mul_left (a 0))
  exact mul_le_mul_of_nonneg_right (ha (Nat.zero_le n)) (pow_nonneg hx0 n)

/-- The terms through degree `n` of the power series of a nonnegative nonincreasing sequence:
for `0 ≤ x ≤ 1`, `(n + 1) * x ^ n * a n ≤ ∑_k a k x ^ k` (`cubic_ising_onsager.tex`, l. 3987,
where it is used at `x = 1 - 1/n`). -/
theorem exAC_partial_lower (a : ℕ → ℝ) (S x : ℝ) (n : ℕ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : Antitone a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hS : HasSum (fun k : ℕ => a k * x ^ k) S) :
    ((n : ℝ) + 1) * x ^ n * a n ≤ S := by
  have h1 : ∑ k ∈ Finset.range (n + 1), a k * x ^ k ≤ S :=
    sum_le_hasSum _ (fun k _ => mul_nonneg (ha0 k) (pow_nonneg hx0 k)) hS
  have h2 : ∑ _k ∈ Finset.range (n + 1), a n * x ^ n ≤
      ∑ k ∈ Finset.range (n + 1), a k * x ^ k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact mul_le_mul (ha hk') (pow_le_pow_of_le_one hx0 hx1 hk') (pow_nonneg hx0 n) (ha0 k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- The elementary argument of `cubic_ising_onsager.tex`, l. 3987, for a vanishing limit: if
`a` is nonnegative and nonincreasing and `√(1 - x) * ∑ a n x ^ n → 0` as `x → 1⁻`, then
`√n * a n → 0`. (Evaluate at `x = 1 - 1/(2n)` and use `exAC_partial_lower` together with
`(1 - 1/(2n)) ^ n ≥ 1/2` for `n ≥ 1`.) No Tauberian theorem is used. -/
theorem exAC_sqrt_mul_tendsto_zero_elementary (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha : Antitone a)
    (hlim : Tendsto (fun x : ℝ => √(1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * a n) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (2 * n)) atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).const_sub 1
      rw [sub_zero] at h
      refine h.congr fun n => ?_
      rw [div_div]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      simp only [Set.mem_Iio]
      linarith
  have h := (hlim.comp hx).const_mul (2 * √2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _) (ha0 n)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht0 : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hx0 : (0 : ℝ) ≤ 1 - 1 / (2 * (n : ℝ)) := by linarith
  have hx1 : (1 : ℝ) - 1 / (2 * (n : ℝ)) < 1 := by linarith
  have hS := (exAC_summable_antitone a ha0 ha _ hx0 hx1).hasSum
  have hpl := exAC_partial_lower a _ _ n ha0 ha hx0 hx1.le hS
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
    have hb := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith) n
    have he : (1 : ℝ) + n * -(1 / (2 * (n : ℝ))) = 1 / 2 := by
      field_simp
      ring
    rw [he, ← sub_eq_add_neg] at hb
    exact hb
  have hsq : √(n : ℝ) = √2 * n * √(1 - (1 - 1 / (2 * (n : ℝ)))) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hn'.le (by positivity)]
    have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : √(1 - (1 - 1 / (2 * (n : ℝ)))) * √(1 - (1 - 1 / (2 * (n : ℝ)))) =
        1 - (1 - 1 / (2 * (n : ℝ))) := Real.mul_self_sqrt (by linarith)
    have h4 : √(2 : ℝ) * n * √(1 - (1 - 1 / (2 * (n : ℝ)))) *
        (√(2 : ℝ) * n * √(1 - (1 - 1 / (2 * (n : ℝ))))) =
        (√(2 : ℝ) * √2) * n * n *
          (√(1 - (1 - 1 / (2 * (n : ℝ)))) * √(1 - (1 - 1 / (2 * (n : ℝ))))) := by ring
    rw [h4, h2, h3]
    field_simp
    ring
  have hna : (n : ℝ) * a n ≤ 2 * ∑' k : ℕ, a k * (1 - 1 / (2 * (n : ℝ))) ^ k := by
    have h5 : ((n : ℝ) + 1) * (1 / 2) * a n ≤
        ((n : ℝ) + 1) * (1 - 1 / (2 * (n : ℝ))) ^ n * a n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern (by positivity)) (ha0 n)
    nlinarith [ha0 n]
  simp only [Function.comp_apply]
  rw [hsq]
  have hs0 : (0 : ℝ) ≤ √2 * √(1 - (1 - 1 / (2 * (n : ℝ)))) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left hna hs0
  linarith

end Ising3D
