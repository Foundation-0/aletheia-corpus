import Ising.Shared.Arithmetic.MeromorphicFunctions.Definitions

/-!
# Convergent germs and the ring of meromorphic germs at `0`

Analytic bookkeeping for Theorem 1.4.

* `artMerGeom f`: the coefficients of `f ∈ ℂ⟦z⟧` are bounded by `C Bⁿ` (positive radius of
  convergence). Such series form a subring `artMerConv`, and on it `f ↦ artMerGerm f` (the
  germ on the punctured neighbourhood `𝓝[≠] 0` of the sum of `f`) respects sums, products and
  powers (`artMerGerm_add`, `artMerGerm_mul`, …; Cauchy products of absolutely convergent
  series).
* A solution of `y' = a y` with `a` geometrically bounded is geometrically bounded
  (`artMer_geom_of_derivative_eq_mul`).
* `artMerMer`: the subring of germs at `0` (on `𝓝[≠] 0`) of functions meromorphic on `ℂ`; it has
  no zero divisors, since a meromorphic germ vanishes identically or nowhere near `0`.
* `artMer_transcendental_iff`: `artMerTranscendental h` holds iff the germ of the sum of `h` is
  transcendental over `artMerMer` in the sense of Mathlib's `Transcendental` (no nonzero
  polynomial over `artMerMer` vanishes at it).
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-! ## Geometric coefficient bounds -/

/-- `f` has geometrically bounded coefficients, `‖fₙ‖ ≤ C Bⁿ` for some `C` and `B > 0`
(equivalently, `f` has a positive radius of convergence). -/
def artMerGeom (f : ℂ⟦X⟧) : Prop := ∃ C B : ℝ, 0 < B ∧ ∀ n, ‖coeff n f‖ ≤ C * B ^ n

/-- The constant of a coefficient bound `‖fₙ‖ ≤ C Bⁿ` is nonnegative. -/
theorem artMer_bound_const_nonneg {f : ℂ⟦X⟧} {C B : ℝ} (h : ∀ n, ‖coeff n f‖ ≤ C * B ^ n) :
    0 ≤ C := by
  simpa using (norm_nonneg _).trans (h 0)

/-- Sums of geometrically bounded series are geometrically bounded. -/
theorem artMer_geom_add {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    artMerGeom (f + g) := by
  obtain ⟨C₁, B₁, hB₁, h₁⟩ := hf
  obtain ⟨C₂, B₂, hB₂, h₂⟩ := hg
  have hC₁ := artMer_bound_const_nonneg h₁
  have hC₂ := artMer_bound_const_nonneg h₂
  refine ⟨C₁ + C₂, max B₁ B₂, lt_max_of_lt_left hB₁, fun n ↦ ?_⟩
  have e₁ : B₁ ^ n ≤ max B₁ B₂ ^ n := pow_le_pow_left₀ hB₁.le (le_max_left _ _) n
  have e₂ : B₂ ^ n ≤ max B₁ B₂ ^ n := pow_le_pow_left₀ hB₂.le (le_max_right _ _) n
  rw [map_add]
  calc ‖coeff n f + coeff n g‖ ≤ ‖coeff n f‖ + ‖coeff n g‖ := norm_add_le _ _
    _ ≤ C₁ * B₁ ^ n + C₂ * B₂ ^ n := add_le_add (h₁ n) (h₂ n)
    _ ≤ C₁ * max B₁ B₂ ^ n + C₂ * max B₁ B₂ ^ n := by gcongr
    _ = (C₁ + C₂) * max B₁ B₂ ^ n := by ring

/-- Negatives of geometrically bounded series are geometrically bounded. -/
theorem artMer_geom_neg {f : ℂ⟦X⟧} (hf : artMerGeom f) : artMerGeom (-f) := by
  obtain ⟨C, B, hB, h⟩ := hf
  exact ⟨C, B, hB, fun n ↦ by rw [map_neg, norm_neg]; exact h n⟩

/-- Products of geometrically bounded series are geometrically bounded. -/
theorem artMer_geom_mul {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    artMerGeom (f * g) := by
  obtain ⟨C₁, B₁, hB₁, h₁⟩ := hf
  obtain ⟨C₂, B₂, hB₂, h₂⟩ := hg
  have hC₁ := artMer_bound_const_nonneg h₁
  have hC₂ := artMer_bound_const_nonneg h₂
  set B := max B₁ B₂ with hB
  have hB0 : 0 < B := lt_max_of_lt_left hB₁
  refine ⟨C₁ * C₂, 2 * B, by positivity, fun n ↦ ?_⟩
  rw [coeff_mul]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖coeff p.1 f * coeff p.2 g‖ ≤ C₁ * C₂ * B ^ n := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have e₁ : B₁ ^ p.1 ≤ B ^ p.1 := pow_le_pow_left₀ hB₁.le (le_max_left _ _) _
    have e₂ : B₂ ^ p.2 ≤ B ^ p.2 := pow_le_pow_left₀ hB₂.le (le_max_right _ _) _
    rw [norm_mul, ← hp, pow_add]
    calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖ ≤ (C₁ * B₁ ^ p.1) * (C₂ * B₂ ^ p.2) :=
          mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * B ^ p.1) * (C₂ * B ^ p.2) := by gcongr
      _ = C₁ * C₂ * (B ^ p.1 * B ^ p.2) := by ring
  have h2n : ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 f * coeff p.2 g‖
      ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 f * coeff p.2 g‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, C₁ * C₂ * B ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * (C₁ * C₂ * B ^ n) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 ^ n * (C₁ * C₂ * B ^ n) := by gcongr
    _ = C₁ * C₂ * (2 * B) ^ n := by ring

/-- Constants are geometrically bounded. -/
theorem artMer_geom_C (a : ℂ) : artMerGeom (C a) := by
  refine ⟨‖a‖, 1, one_pos, fun n ↦ ?_⟩
  rw [coeff_C, one_pow, mul_one]
  split_ifs <;> simp

/-- The variable `z` is geometrically bounded. -/
theorem artMer_geom_X : artMerGeom (X : ℂ⟦X⟧) := by
  refine ⟨1, 1, one_pos, fun n ↦ ?_⟩
  rw [coeff_X, one_pow, mul_one]
  split_ifs <;> simp

/-- The subring of `ℂ⟦z⟧` of geometrically bounded series (positive radius of convergence). -/
def artMerConv : Subring ℂ⟦X⟧ where
  carrier := {f | artMerGeom f}
  zero_mem' := ⟨0, 1, one_pos, fun n ↦ by simp⟩
  one_mem' := by
    have h := artMer_geom_C 1
    rwa [map_one] at h
  add_mem' := artMer_geom_add
  neg_mem' := artMer_geom_neg
  mul_mem' := artMer_geom_mul

/-- Membership in `artMerConv` is `artMerGeom`. -/
theorem artMer_mem_conv {f : ℂ⟦X⟧} : f ∈ artMerConv ↔ artMerGeom f := Iff.rfl

/-! ## Sums of convergent series near `0` -/

/-- For `‖fₙ‖ ≤ C Bⁿ` and `‖z‖ < 1/B` the series `Σ fₙ zⁿ` converges absolutely. -/
theorem artMer_summable_of_bound {f : ℂ⟦X⟧} {C B : ℝ} (hB : 0 < B)
    (h : ∀ n, ‖coeff n f‖ ≤ C * B ^ n) {z : ℂ} (hz : ‖z‖ < B⁻¹) :
    Summable fun n ↦ ‖coeff n f * z ^ n‖ := by
  have hr0 : 0 ≤ B * ‖z‖ := by positivity
  have hr1 : B * ‖z‖ < 1 := by
    calc B * ‖z‖ < B * B⁻¹ := mul_lt_mul_of_pos_left hz hB
      _ = 1 := mul_inv_cancel₀ hB.ne'
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

/-- A geometrically bounded series converges absolutely near `0`. -/
theorem artMer_eventually_summable {f : ℂ⟦X⟧} (hf : artMerGeom f) :
    ∀ᶠ z in 𝓝 (0 : ℂ), Summable fun n ↦ ‖coeff n f * z ^ n‖ := by
  obtain ⟨C, B, hB, h⟩ := hf
  have h0 : ‖(0 : ℂ)‖ < B⁻¹ := by simpa using inv_pos.mpr hB
  filter_upwards [(continuous_norm.tendsto (0 : ℂ)).eventually_lt_const h0] with z hz
  exact artMer_summable_of_bound hB h hz

/-- The sum is additive near `0` on geometrically bounded series. -/
theorem artMerSum_add {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    ∀ᶠ z in 𝓝 (0 : ℂ), artMerSum (f + g) z = artMerSum f z + artMerSum g z := by
  filter_upwards [artMer_eventually_summable hf, artMer_eventually_summable hg] with z h₁ h₂
  simp only [artMerSum, map_add, add_mul]
  exact h₁.of_norm.tsum_add h₂.of_norm

/-- The sum is multiplicative near `0` on geometrically bounded series (Cauchy product). -/
theorem artMerSum_mul {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    ∀ᶠ z in 𝓝 (0 : ℂ), artMerSum (f * g) z = artMerSum f z * artMerSum g z := by
  filter_upwards [artMer_eventually_summable hf, artMer_eventually_summable hg] with z h₁ h₂
  simp only [artMerSum]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁ h₂]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]
  ring

/-- The sum of a constant series is constant. -/
theorem artMerSum_C (a : ℂ) (z : ℂ) : artMerSum (C a) z = a := by
  rw [artMerSum, tsum_eq_single 0 fun n hn ↦ by simp [coeff_C, hn]]
  simp

/-- The sum of the series `z` is `z`. -/
theorem artMerSum_X (z : ℂ) : artMerSum X z = z := by
  rw [artMerSum, tsum_eq_single 1 fun n hn ↦ by simp [coeff_X, hn]]
  simp

/-- The germ at `0` (on the punctured neighbourhood) of the sum of a series. -/
def artMerGerm (f : ℂ⟦X⟧) : Germ (𝓝[≠] (0 : ℂ)) ℂ := (artMerSum f : ℂ → ℂ)

/-- An identity near `0` gives an identity of germs on `𝓝[≠] 0`. -/
theorem artMer_germ_eq_of_eventually {φ ψ : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 (0 : ℂ), φ z = ψ z) :
    (φ : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ψ :=
  Germ.coe_eq.mpr (h.filter_mono nhdsWithin_le_nhds)

/-- The germ of a sum of convergent series is the sum of the germs. -/
theorem artMerGerm_add {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    artMerGerm (f + g) = artMerGerm f + artMerGerm g := by
  rw [artMerGerm, artMerGerm, artMerGerm, ← Germ.coe_add]
  exact artMer_germ_eq_of_eventually (artMerSum_add hf hg)

/-- The germ of a product of convergent series is the product of the germs. -/
theorem artMerGerm_mul {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    artMerGerm (f * g) = artMerGerm f * artMerGerm g := by
  rw [artMerGerm, artMerGerm, artMerGerm, ← Germ.coe_mul]
  exact artMer_germ_eq_of_eventually (artMerSum_mul hf hg)

/-- The sum of `-f` is `-(Σ fₙ zⁿ)`. -/
theorem artMerSum_neg (f : ℂ⟦X⟧) (z : ℂ) : artMerSum (-f) z = -artMerSum f z := by
  simp only [artMerSum, map_neg, neg_mul, tsum_neg]

/-- The germ of `-f` is minus the germ of `f`. -/
theorem artMerGerm_neg (f : ℂ⟦X⟧) : artMerGerm (-f) = -artMerGerm f := by
  rw [artMerGerm, artMerGerm, ← Germ.coe_neg,
    show artMerSum (-f) = -artMerSum f from funext (artMerSum_neg f)]

/-- The germ of a difference of convergent series is the difference of the germs. -/
theorem artMerGerm_sub {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    artMerGerm (f - g) = artMerGerm f - artMerGerm g := by
  rw [sub_eq_add_neg, artMerGerm_add hf (artMer_geom_neg hg), artMerGerm_neg, ← sub_eq_add_neg]

/-- The germ of a constant series is the constant germ. -/
theorem artMerGerm_C (a : ℂ) : artMerGerm (C a) = ((fun _ : ℂ ↦ a) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  rw [artMerGerm, show artMerSum (C a) = fun _ : ℂ ↦ a from funext (artMerSum_C a)]

/-- The germ of `1`. -/
theorem artMerGerm_one : artMerGerm (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C : ℂ →+* ℂ⟦X⟧), artMerGerm_C]
  rfl

/-- Numerals as germs of constant functions. -/
theorem artMer_germ_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((fun _ : ℂ ↦ (OfNat.ofNat n : ℂ)) : Germ _ ℂ) :=
  rfl

/-- The germ of a numeral. -/
theorem artMerGerm_ofNat (n : ℕ) [n.AtLeastTwo] :
    artMerGerm (OfNat.ofNat n : ℂ⟦X⟧) = OfNat.ofNat n := by
  rw [← map_ofNat (C : ℂ →+* ℂ⟦X⟧) n, artMerGerm_C, artMer_germ_ofNat]

/-- `1` is geometrically bounded. -/
theorem artMer_geom_one : artMerGeom (1 : ℂ⟦X⟧) := artMerConv.one_mem

/-- Numerals are geometrically bounded. -/
theorem artMer_geom_ofNat (n : ℕ) [n.AtLeastTwo] : artMerGeom (OfNat.ofNat n : ℂ⟦X⟧) := by
  have h := artMer_geom_C (OfNat.ofNat n : ℂ)
  rwa [map_ofNat] at h

/-- Powers of geometrically bounded series are geometrically bounded. -/
theorem artMer_geom_pow {f : ℂ⟦X⟧} (hf : artMerGeom f) (n : ℕ) : artMerGeom (f ^ n) :=
  artMerConv.pow_mem hf n

/-- Differences of geometrically bounded series are geometrically bounded. -/
theorem artMer_geom_sub {f g : ℂ⟦X⟧} (hf : artMerGeom f) (hg : artMerGeom g) :
    artMerGeom (f - g) :=
  artMerConv.sub_mem hf hg

/-- The germ of a power of a convergent series is the power of the germ. -/
theorem artMerGerm_pow {f : ℂ⟦X⟧} (hf : artMerGeom f) (n : ℕ) :
    artMerGerm (f ^ n) = artMerGerm f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, artMerGerm_one]
  | succ n ih => rw [pow_succ, artMerGerm_mul (artMer_geom_pow hf n) hf, ih, pow_succ]

/-- The germ of the series `z` is the germ of the identity. -/
theorem artMerGerm_X : artMerGerm X = ((fun z : ℂ ↦ z) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  rw [artMerGerm, show artMerSum X = fun z : ℂ ↦ z from funext artMerSum_X]

/-! ## Linear differential equations of order one -/

/-- **Majorant bound.** If `y' = a y` and `‖aₙ‖ ≤ C Bⁿ`, then `‖yₙ‖ ≤ ‖y₀‖ Kⁿ` with
`K = 2(B + C) + 1`: the recursion `(n+1) y_{n+1} = Σ_{i+j=n} a_i y_j` and
`Σ_{i ≤ n} Bⁱ K^{n-i} ≤ 2 Kⁿ`, `2C ≤ K`. -/
theorem artMer_geom_of_derivative_eq_mul (y a : ℂ⟦X⟧)
    (hy : PowerSeries.derivative y = a * y) (ha : artMerGeom a) : artMerGeom y := by
  obtain ⟨C, B, hB, hC⟩ := ha
  have hC0 : 0 ≤ C := artMer_bound_const_nonneg hC
  set K : ℝ := 2 * (B + C) + 1 with hK
  have hK0 : 0 < K := by positivity
  set Y : ℝ := ‖coeff 0 y‖ with hY
  have hY0 : 0 ≤ Y := norm_nonneg _
  refine ⟨Y, K, hK0, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [hY]
    · have hcoef := congrArg (coeff n) hy
      rw [coeff_derivative, coeff_mul] at hcoef
      have hgeo : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, B ^ p.1 * K ^ p.2 ≤ 2 * K ^ n := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ B ^ i * K ^ j)]
        have hBK : B ≤ K / 2 := by rw [hK]; linarith
        calc ∑ i ∈ Finset.range (n + 1), B ^ i * K ^ (n - i)
            ≤ ∑ i ∈ Finset.range (n + 1), K ^ n * (1 / 2 : ℝ) ^ i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have e : (K / 2) ^ i * K ^ (n - i) = K ^ n * (1 / 2 : ℝ) ^ i := by
                rw [div_pow, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' hi',
                  one_div_pow, mul_one_div]
              rw [← e]
              gcongr
          _ = K ^ n * ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
          _ ≤ K ^ n * 2 := by gcongr; exact sum_geometric_two_le _
          _ = 2 * K ^ n := by ring
      have hsum : ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 a * coeff p.2 y‖ ≤
          C * Y * (2 * K ^ n) := by
        calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 a * coeff p.2 y‖
            ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 a * coeff p.2 y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, C * Y * (B ^ p.1 * K ^ p.2) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp' : p.2 < n + 1 := by
                rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
                omega
              rw [norm_mul]
              calc ‖coeff p.1 a‖ * ‖coeff p.2 y‖ ≤ (C * B ^ p.1) * (Y * K ^ p.2) :=
                    mul_le_mul (hC _) (ih _ hp') (norm_nonneg _) (by positivity)
                _ = C * Y * (B ^ p.1 * K ^ p.2) := by ring
          _ = C * Y * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, B ^ p.1 * K ^ p.2 := by
              rw [Finset.mul_sum]
          _ ≤ C * Y * (2 * K ^ n) := by gcongr
      have hnorm : ‖coeff (n + 1) y‖ * ((n : ℝ) + 1) ≤ C * Y * (2 * K ^ n) := by
        have e : ‖coeff (n + 1) y * ((n : ℂ) + 1)‖ = ‖coeff (n + 1) y‖ * ((n : ℝ) + 1) := by
          rw [norm_mul]
          congr 1
          exact_mod_cast Complex.norm_natCast (n + 1)
        rw [← e, hcoef]
        exact hsum
      have h1 : ‖coeff (n + 1) y‖ ≤ ‖coeff (n + 1) y‖ * ((n : ℝ) + 1) :=
        le_mul_of_one_le_right (norm_nonneg _) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have h2 : 2 * C ≤ K := by rw [hK]; linarith
      calc ‖coeff (n + 1) y‖ ≤ C * Y * (2 * K ^ n) := h1.trans hnorm
        _ = (2 * C) * (Y * K ^ n) := by ring
        _ ≤ K * (Y * K ^ n) := by gcongr
        _ = Y * K ^ (n + 1) := by ring

/-! ## Meromorphic germs -/

/-- The subring of germs on `𝓝[≠] 0` of functions meromorphic on `ℂ`: the image of `Mer(ℂ)` under
Laurent expansion at `0`. -/
def artMerMer : Subring (Germ (𝓝[≠] (0 : ℂ)) ℂ) where
  carrier := {g | ∃ c : ℂ → ℂ, MeromorphicOn c Set.univ ∧ (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g}
  zero_mem' := ⟨fun _ ↦ 0, MeromorphicOn.const 0, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, MeromorphicOn.const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, hc.add hd, rfl⟩
  neg_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨-c, hc.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c * d, hc.mul hd, rfl⟩

/-- The germ of a function meromorphic on `ℂ` lies in `artMerMer`. -/
theorem artMer_coe_mem_mer {c : ℂ → ℂ} (hc : MeromorphicOn c Set.univ) :
    (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) ∈ artMerMer :=
  ⟨c, hc, rfl⟩

/-- A germ of a meromorphic function is zero iff the function vanishes on a punctured
neighbourhood of `0`. -/
theorem artMer_coe_eq_zero_iff {c : ℂ → ℂ} :
    (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z = 0 :=
  Germ.coe_eq

/-- `artMerMer` has no zero divisors: a meromorphic germ at `0` vanishes identically near `0` or
does not vanish on a punctured neighbourhood of `0`. -/
instance artMer_noZeroDivisors : NoZeroDivisors artMerMer where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨_, c, hc, rfl⟩ ⟨_, d, hd, rfl⟩ h
    have h' : ((c * d : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 := congrArg Subtype.val h
    rw [artMer_coe_eq_zero_iff] at h'
    rcases (hc 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h₁ | h₁
    · exact Or.inl (Subtype.ext (artMer_coe_eq_zero_iff.mpr h₁))
    rcases (hd 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h₂ | h₂
    · exact Or.inr (Subtype.ext (artMer_coe_eq_zero_iff.mpr h₂))
    exfalso
    obtain ⟨z, hz, h1z, h2z⟩ := (h'.and (h₁.and h₂)).exists
    exact mul_ne_zero h1z h2z hz

/-- The algebra map from `artMerMer` to germs is the inclusion. -/
theorem artMer_algebraMap_mer (g : artMerMer) :
    algebraMap artMerMer (Germ (𝓝[≠] (0 : ℂ)) ℂ) g = g := rfl

/-- **Bridge to Mathlib's transcendence.** `artMerTranscendental h` iff the germ of the sum of `h`
is transcendental over the ring `artMerMer` of meromorphic germs. -/
theorem artMer_transcendental_iff (h : ℂ⟦X⟧) :
    artMerTranscendental h ↔ Transcendental artMerMer (artMerGerm h) := by
  classical
  constructor
  · rintro htr ⟨p, hp0, hp⟩
    have hmem : ∀ i, ∃ c : ℂ → ℂ, MeromorphicOn c Set.univ ∧
        (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (p.coeff i : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
      fun i ↦ (p.coeff i).2
    choose c hc hcp using hmem
    refine htr p.natDegree (fun i ↦ c i) (fun i ↦ hc i) ⟨⟨p.natDegree, Nat.lt_succ_self _⟩, ?_⟩ ?_
    · intro h0
      apply hp0
      rw [← Polynomial.leadingCoeff_eq_zero]
      exact Subtype.ext ((hcp _).symm.trans (artMer_coe_eq_zero_iff.mpr h0))
    · rw [← artMer_coe_eq_zero_iff]
      rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hp
      rw [← hp]
      change (Germ.coeRingHom (𝓝[≠] (0 : ℂ)))
        (fun z ↦ ∑ i : Fin (p.natDegree + 1), c i z * artMerSum h z ^ (i : ℕ)) = _
      have e : (fun z ↦ ∑ i : Fin (p.natDegree + 1), c i z * artMerSum h z ^ (i : ℕ)) =
          ∑ i : Fin (p.natDegree + 1), c i * artMerSum h ^ (i : ℕ) := by
        funext z
        simp
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Algebra.smul_def, artMer_algebraMap_mer]
      exact congrArg₂ (· * ·) (hcp i) rfl
  · intro htr n c hc hne hrel
    apply htr
    refine ⟨∑ i : Fin (n + 1), Polynomial.C (⟨(c i : Germ (𝓝[≠] (0 : ℂ)) ℂ),
      artMer_coe_mem_mer (hc i)⟩ : artMerMer) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hne
      intro h0
      apply hi₀
      have := congrArg (fun P : artMerMer[X] ↦ P.coeff i₀) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Polynomial.coeff_zero] at this
      exact artMer_coe_eq_zero_iff.mp (congrArg Subtype.val this)
    · rw [map_sum]
      have e : (fun z ↦ ∑ i : Fin (n + 1), c i z * artMerSum h z ^ (i : ℕ)) =
          ∑ i : Fin (n + 1), c i * artMerSum h ^ (i : ℕ) := by
        funext z
        simp
      have h0 := artMer_coe_eq_zero_iff.mpr hrel
      rw [show ((fun z ↦ ∑ i : Fin (n + 1), c i z * artMerSum h z ^ (i : ℕ)) :
          Germ (𝓝[≠] (0 : ℂ)) ℂ) = Germ.coeRingHom (𝓝[≠] (0 : ℂ))
            (fun z ↦ ∑ i : Fin (n + 1), c i z * artMerSum h z ^ (i : ℕ)) from rfl,
        e, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, artMer_algebraMap_mer]
      rfl

end Ising3D
