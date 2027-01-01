import Ising.Shared.Strips.Slices.CycloDenom
import Ising.Shared.Strips.Slices.SliceInversion

/-!
# The reciprocal quotient and the rational normal form of the slices (upstream FNC-RU-v1)

Upstream claim FNC-RU-v1 (RU1–RU3). Let `f(q, u, v)` satisfy `f(q, u, v) + f(1/q, u, v) =
log (1 - u) + log (1 - v)`, and put `s(q) = (1 + q)/(1 - q)`, `w(q) = q/(1 - q)²`.

* RU1: `f = L/2 + s(q) H(w(q), u, v)` for a unique `H` with coefficients in `ℂ(w)`, regular at
  `w = 0` when the coefficients of `f` are regular at `q = 0`.
* RU2 (conditional upstream on explicit pole hypotheses): for `j, k ≥ 1`, `n = j + k`, the
  coefficient `H_{jk}` has the unique partial-fraction form `P(w) + N(w)/D_n(w)` with
  `deg P ≤ n - 1`, `deg N < d_n = deg D_n`, where
  `D_n(w) = (w + 1/4)^{max(n-2,0)} ∏_{r=3}^{⌊(n+1)/2⌋} Q_r(w)^{2n-4r+3}` and
  `Q_r(w) = ∏_{ζ, ζ^{-1} primitive r-th roots} (w - ζ/(1 - ζ)²)`.

In the library the coefficient of `u^j v^k` of the free energy is the slice
`R_{j,k} = slice htFreeEnergy j k`, the expansion of a rational function of `q`. The library
supplies all hypotheses of RU2: the reciprocal law (`slice_htFreeEnergy_reciprocal`, planar
variants), and the sharp common denominator `∏_{d=1}^{⌊(n+1)/2⌋} Φ_d^{2n+3-4d}`
(`quickCyclo_slice_denomSharp_dvd`, from the caps `slice_htFreeEnergy_poleCap`,
`quickQ1Cap_regAt_one` and the absence of other poles, `quickCyclo_slice_regAt`). So here RU1
and RU2 are proved unconditionally for the slices.

Definitions: `quickFncRu_s`, `quickFncRu_w`; the substitution `quickFncRu_wSub : ℚ(w) → ℚ(q)`,
`H ↦ H(w(q))`, an injective ring hom; `quickFncRu_Q r` (`r ≥ 3`): the monic polynomial with
`Q_r(w(q)) (1 - q)^{φ(r)} = Φ_r(q)/Φ_r(1)` (`quickFncRu_aeval_w_Q`, `quickFncRu_Q_monic`); it
vanishes at `w(ζ) = ζ/(1 - ζ)²` for every primitive `r`-th root of unity `ζ`
(`quickFncRu_aeval_Q_primitiveRoot`), and as `ζ`, `ζ⁻¹` give the same value and
`deg Q_r = φ(r)/2`, it is the product over the reciprocal pairs; and `quickFncRu_D n = D_n`
(monic, `D_n(0) ≠ 0`).

The core step (`quickFncRu_core`): a reciprocal-odd `g = N(q)/D♯_n(q)` with
`D♯_n = ∏_{d=1}^{⌊(n+1)/2⌋} Φ_d^{2n+3-4d}` has a numerator palindromic of degree
`δ_n = 2(n - 1 + deg D_n)` (`+ 1` for `n ≤ 2`, where `q + 1` divides it), hence
`g = s(q) A(w)/D_n(w)` with `deg A ≤ n - 1 + deg D_n`.

Main statements:
* `quickFncRu_slice_RU1`: for `j, k ≥ 1`, `R_{j,k} = s · H(w)` for a unique `H ∈ ℚ(w)`, and `H`
  is regular at `w = 0`; `quickFncRu_slice_RU1_left`, `quickFncRu_slice_RU1_right`: the planar
  slices, `R_{m,0} + 1/(2m) = s · H(w)` (here `[u^m] L/2 = -1/(2m)`);
* `quickFncRu_slice_RU2`: for `j, k ≥ 1` this `H` is `P(w) + N(w)/D_n(w)` with
  `deg P ≤ n - 1` and `deg N < deg D_n`, uniquely;
* `quickFncRu_reciprocal_s_mul_wSub`: conversely every `s · H(w)` is reciprocal-odd (the
  one-axis identity of RU1).

Tools: the homogenised transform `hom_M(A)(q) = Σ_{k ≤ M} a_k q^k (1 - q)^{2(M-k)}`, so that
`A(w(q)) (1 - q)^{2M} = hom_M(A)(q)`, and the palindromic lemma `quickFncRu_exists_hom`: every
polynomial of degree `≤ 2M` with `t_{2M-i} = t_i` is `hom_M(A)` with `deg A ≤ M`.

RU3 (dimension `n + d_n` of the partial-fraction space and the jet constraints) concerns the
abstract space, not the slices, and is not formalised here; the uniqueness part of
`quickFncRu_slice_RU2` is the injectivity half of the dimension count.
-/

open scoped Polynomial PowerSeries LaurentSeries nonZeroDivisors

namespace Ising3D

noncomputable section

/-! ### The variables `s` and `w` -/

/-- `w(q) = q/(1 - q)²`. -/
def quickFncRu_w : RatFunc ℚ := RatFunc.X / (1 - RatFunc.X) ^ 2

/-- `s(q) = (1 + q)/(1 - q)`. -/
def quickFncRu_s : RatFunc ℚ := (1 + RatFunc.X) / (1 - RatFunc.X)

/-- `1 - q ≠ 0` in `ℚ(q)`. -/
theorem quickFncRu_one_sub_X_ne_zero : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  refine RatFunc.algebraMap_ne_zero fun h ↦ ?_
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- `1 + q ≠ 0` in `ℚ(q)`. -/
theorem quickFncRu_one_add_X_ne_zero : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := one_add_X_ne_zero

/-- The homogenised `w`-transform `hom_M(A)(q) = Σ_{k ≤ M} a_k q^k (1 - q)^{2(M - k)}`. -/
def quickFncRu_hom (M : ℕ) (A : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (M + 1),
    Polynomial.C (A.coeff k) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (2 * (M - k))

/-- `A(w(q)) (1 - q)^{2M} = hom_M(A)(q)` when `deg A ≤ M`. -/
theorem quickFncRu_aeval_w_mul {A : ℚ[X]} {M : ℕ} (hA : A.natDegree ≤ M) :
    Polynomial.aeval quickFncRu_w A * (1 - RatFunc.X) ^ (2 * M) =
      algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_hom M A) := by
  conv_lhs => rw [A.as_sum_range' (M + 1) (by omega)]
  rw [map_sum, Finset.sum_mul, quickFncRu_hom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := quickFncRu_one_sub_X_ne_zero
  rw [Polynomial.aeval_monomial, map_mul, map_mul, map_pow, map_pow, map_sub, map_one,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, quickFncRu_w, div_pow, ← pow_mul,
    show 2 * M = 2 * k + 2 * (M - k) by omega, pow_add, ratFunc_C_eq_ratCast]
  field_simp
  simp [eq_ratCast, mul_comm]

/-- The coefficient of `q^i` of `hom_M(A)` is `a_i` when `a_k = 0` for all `k < i`. -/
theorem quickFncRu_coeff_hom_of_lt {A : ℚ[X]} {M i : ℕ} (hi : i ≤ M)
    (hlow : ∀ k < i, A.coeff k = 0) : (quickFncRu_hom M A).coeff i = A.coeff i := by
  rw [quickFncRu_hom, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp only [le_rfl, ↓reduceIte, Nat.sub_self]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  · intro k _ hki
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    rcases lt_or_gt_of_ne hki with h | h
    · rw [hlow k h, zero_mul]
    · have hki' : ¬ k ≤ i := by omega
      simp only [hki', ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- `hom_M` is injective on polynomials of degree `≤ M`: `hom_M(A) = 0` forces `A = 0`. -/
theorem quickFncRu_eq_zero_of_hom_eq_zero {A : ℚ[X]} {M : ℕ} (hA : A.natDegree ≤ M)
    (h : quickFncRu_hom M A = 0) : A = 0 := by
  by_contra hA0
  have hi : A.natTrailingDegree ≤ M := (Polynomial.natTrailingDegree_le_natDegree A).trans hA
  have hc := quickFncRu_coeff_hom_of_lt hi
    (fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk)
  rw [h, Polynomial.coeff_zero] at hc
  exact Polynomial.trailingCoeff_ne_zero.mpr hA0 hc.symm

/-- `w(q)` is transcendental over `ℚ`: `A ↦ A(w(q))` is injective on `ℚ[w]`. -/
theorem quickFncRu_aeval_w_injective :
    Function.Injective (Polynomial.aeval (R := ℚ) quickFncRu_w) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  have h := quickFncRu_aeval_w_mul (A := A) le_rfl
  rw [hA, zero_mul, eq_comm, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)] at h
  exact quickFncRu_eq_zero_of_hom_eq_zero le_rfl h

/-- The evaluation `ℚ[w] → ℚ(q)` at `w(q)` sends non-zero-divisors to non-zero-divisors. -/
theorem quickFncRu_le_comap :
    ℚ[X]⁰ ≤ (RatFunc ℚ)⁰.comap
      (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) quickFncRu_w) := by
  refine nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ fun p q h ↦ ?_
  apply quickFncRu_aeval_w_injective
  rwa [Polynomial.coe_eval₂RingHom, ← Polynomial.aeval_def, ← Polynomial.aeval_def] at h

/-- The substitution `ℚ(w) → ℚ(q)`, `H ↦ H(w(q))`. -/
def quickFncRu_wSub : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom _ quickFncRu_le_comap

/-- On polynomials the substitution is evaluation at `w(q)`. -/
theorem quickFncRu_wSub_algebraMap (p : ℚ[X]) :
    quickFncRu_wSub (algebraMap ℚ[X] (RatFunc ℚ) p) = Polynomial.aeval quickFncRu_w p := by
  have h := RatFunc.liftRingHom_apply_div _ quickFncRu_le_comap p 1
  rw [map_one, div_one, map_one, div_one] at h
  rw [quickFncRu_wSub, h, Polynomial.coe_eval₂RingHom, Polynomial.aeval_def]

/-- The substitution is injective. -/
theorem quickFncRu_wSub_injective : Function.Injective quickFncRu_wSub :=
  quickFncRu_wSub.injective

/-! ### The palindromic lemma -/

/-- `hom_M(A)(1) = a_M`. -/
theorem quickFncRu_eval_one_hom (M : ℕ) (A : ℚ[X]) :
    (quickFncRu_hom M A).eval 1 = A.coeff M := by
  rw [quickFncRu_hom, Polynomial.eval_finsetSum, Finset.sum_eq_single M]
  · simp
  · intro k hk hkM
    have : 0 < 2 * (M - k) := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp [zero_pow this.ne']
  · intro h
    exact absurd (Finset.self_mem_range_succ M) h

/-- `hom_M(A)(0) = a_0`. -/
theorem quickFncRu_eval_zero_hom (M : ℕ) (A : ℚ[X]) :
    (quickFncRu_hom M A).eval 0 = A.coeff 0 := by
  rw [quickFncRu_hom, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [zero_pow hk0]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h

/-- The coefficients of `(1 - q)^{2m}` are palindromic. -/
theorem quickFncRu_coeff_one_sub_X_pow (m i : ℕ) (hi : i ≤ 2 * m) :
    ((1 - Polynomial.X : ℚ[X]) ^ (2 * m)).coeff (2 * m - i) =
      ((1 - Polynomial.X : ℚ[X]) ^ (2 * m)).coeff i := by
  have h : (1 - Polynomial.X : ℚ[X]) ^ (2 * m) = (Polynomial.X + Polynomial.C (-1)) ^ (2 * m) := by
    rw [Polynomial.C_neg, Polynomial.C_1, ← sub_eq_add_neg, ← neg_sub, neg_pow,
      (even_two_mul m).neg_one_pow, one_mul]
  rw [h, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_add_C_pow,
    Nat.choose_symm hi, Nat.sub_sub_self hi]
  congr 1
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_one_pow, (Nat.even_sub hi |>.mpr (iff_of_true (even_two_mul m) he)).neg_one_pow]
  · rw [ho.neg_one_pow, ((Nat.odd_sub hi).mpr (iff_of_false
      (Nat.not_odd_iff_even.mpr (even_two_mul m)) (Nat.not_even_iff_odd.mpr ho))).neg_one_pow]

/-- **Palindromic lemma.** A polynomial `T` of degree `≤ 2M` with `t_{2M-i} = t_i` for all
`i ≤ 2M` is `hom_M(A)` for a polynomial `A` of degree `≤ M`. -/
theorem quickFncRu_exists_hom : ∀ (M : ℕ) (T : ℚ[X]), T.natDegree ≤ 2 * M →
    (∀ i ≤ 2 * M, T.coeff (2 * M - i) = T.coeff i) →
    ∃ A : ℚ[X], A.natDegree ≤ M ∧ quickFncRu_hom M A = T := by
  intro M
  induction M with
  | zero =>
    intro T hT _
    refine ⟨Polynomial.C (T.coeff 0), by simp, ?_⟩
    rw [quickFncRu_hom, Finset.sum_range_one, Polynomial.coeff_C_zero, pow_zero, mul_one,
      Nat.sub_self, mul_zero, pow_zero, mul_one]
    exact (Polynomial.eq_C_of_natDegree_le_zero hT).symm
  | succ M ih =>
    intro T hT hpal
    set c := T.coeff 0 with hc
    set T₁ := T - Polynomial.C c * (1 - Polynomial.X) ^ (2 * (M + 1)) with hT₁
    have hpal₁ : ∀ i ≤ 2 * (M + 1), T₁.coeff (2 * (M + 1) - i) = T₁.coeff i := by
      intro i hi
      rw [hT₁, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, hpal i hi, quickFncRu_coeff_one_sub_X_pow _ _ hi]
    have h0 : T₁.coeff 0 = 0 := by
      rw [hT₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero
        ((1 - Polynomial.X) ^ _)]
      simp [hc]
    have htop : T₁.coeff (2 * (M + 1)) = 0 := by
      have := hpal₁ (2 * (M + 1)) le_rfl
      rwa [Nat.sub_self, h0, eq_comm] at this
    have hdeg₁ : T₁.natDegree ≤ 2 * (M + 1) := by
      rw [hT₁]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hT ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
      have h1 : (1 - Polynomial.X : ℚ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      calc 2 * (M + 1) * (1 - Polynomial.X : ℚ[X]).natDegree ≤ 2 * (M + 1) * 1 :=
            Nat.mul_le_mul_left _ h1
        _ = 2 * (M + 1) := mul_one _
    have hdeg₁' : T₁.natDegree ≤ 2 * M + 1 := by
      by_contra hc'
      have he : T₁.natDegree = 2 * (M + 1) := by omega
      have hl : T₁.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, he, htop]
      rw [Polynomial.leadingCoeff_eq_zero] at hl
      rw [hl, Polynomial.natDegree_zero] at he
      omega
    set T₂ := T₁.divX with hT₂
    have hdeg₂ : T₂.natDegree ≤ 2 * M := by
      rw [hT₂, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hpal₂ : ∀ i ≤ 2 * M, T₂.coeff (2 * M - i) = T₂.coeff i := by
      intro i hi
      rw [hT₂, Polynomial.coeff_divX, Polynomial.coeff_divX,
        show 2 * M - i + 1 = 2 * (M + 1) - (i + 1) by omega, hpal₁ (i + 1) (by omega)]
    obtain ⟨A₂, hA₂, hA₂T⟩ := ih T₂ hdeg₂ hpal₂
    refine ⟨Polynomial.C c + Polynomial.X * A₂, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      omega
    · have hsplit : T = Polynomial.C c * (1 - Polynomial.X) ^ (2 * (M + 1)) +
          Polynomial.X * T₂ := by
        have h := Polynomial.X_mul_divX_add T₁
        rw [h0, Polynomial.C_0, add_zero] at h
        rw [← hT₂] at h
        rw [h, hT₁]
        ring
      rw [hsplit, ← hA₂T, quickFncRu_hom, Finset.sum_range_succ', quickFncRu_hom,
        Finset.mul_sum, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Polynomial.coeff_add, Polynomial.coeff_C]
        simp only [Nat.succ_ne_zero k, ↓reduceIte, zero_add]
        rw [Polynomial.coeff_X_mul, show M + 1 - (k + 1) = M - k by omega, pow_succ]
        ring

/-! ### The inversion `q ↦ 1/q` on polynomials -/

/-- On polynomials the inversion is evaluation at `1/q`. -/
theorem quickFncRu_inversionRat_algebraMap (p : ℚ[X]) :
    inversionRat (algebraMap ℚ[X] (RatFunc ℚ) p) =
      Polynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X)⁻¹ p := by
  have h : inversionRat.comp (algebraMap ℚ[X] (RatFunc ℚ)) =
      Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X)⁻¹ := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_C,
        map_ratCast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        eq_ratCast]
    · simp only [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_X, inversionRat_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact congrArg (fun φ : ℚ[X] →+* RatFunc ℚ ↦ φ p) h

/-- For `deg p ≤ N`: `p(1/q) q^N = (reflect N p)(q)`. -/
theorem quickFncRu_inversionRat_mul_X_pow {p : ℚ[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    inversionRat (algebraMap ℚ[X] (RatFunc ℚ) p) * RatFunc.X ^ N =
      algebraMap ℚ[X] (RatFunc ℚ) (p.reflect N) := by
  have hX : (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  let _ : Invertible ((RatFunc.X : RatFunc ℚ)⁻¹) := invertibleOfNonzero hX
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X)⁻¹ N p hp
  rw [invOf_eq_inv, inv_inv] at h
  have hev : ∀ q : ℚ[X], Polynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) RatFunc.X q =
      algebraMap ℚ[X] (RatFunc ℚ) q := by
    intro q
    have hh : Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) RatFunc.X =
        algebraMap ℚ[X] (RatFunc ℚ) := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RatFunc.algebraMap_C,
          eq_ratCast]
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RatFunc.algebraMap_X]
    exact congrArg (fun φ : ℚ[X] →+* RatFunc ℚ ↦ φ q) hh
  rw [quickFncRu_inversionRat_algebraMap, ← h, hev, mul_assoc, ← mul_pow,
    inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]

/-- A polynomial with `reflect N T = T` has `t_{N-i} = t_i` for all `i ≤ N`. -/
theorem quickFncRu_coeff_of_reflect {T : ℚ[X]} {N : ℕ} (h : T.reflect N = T) :
    ∀ i ≤ N, T.coeff (N - i) = T.coeff i := by
  intro i hi
  have := congrArg (fun p : ℚ[X] ↦ p.coeff (N - i)) h
  simp only [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N i),
    Nat.sub_sub_self hi] at this
  exact this.symm

/-- **Palindromy from the inversion.** If `T(1/q) q^N = T(q)` then `deg T ≤ N` and
`reflect N T = T`. -/
theorem quickFncRu_palindromic_of_inversionRat {T : ℚ[X]} {N : ℕ}
    (h : inversionRat (algebraMap ℚ[X] (RatFunc ℚ) T) * RatFunc.X ^ N =
      algebraMap ℚ[X] (RatFunc ℚ) T) :
    T.natDegree ≤ N ∧ T.reflect N = T := by
  set N' := max N T.natDegree with hN'
  have h1 := quickFncRu_inversionRat_mul_X_pow (p := T) (N := N') (le_max_right _ _)
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) (T.reflect N') =
      algebraMap ℚ[X] (RatFunc ℚ) (T * Polynomial.X ^ (N' - N)) := by
    calc algebraMap ℚ[X] (RatFunc ℚ) (T.reflect N')
        = inversionRat (algebraMap ℚ[X] (RatFunc ℚ) T) * RatFunc.X ^ N' := h1.symm
      _ = (inversionRat (algebraMap ℚ[X] (RatFunc ℚ) T) * RatFunc.X ^ N) *
            RatFunc.X ^ (N' - N) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
      _ = algebraMap ℚ[X] (RatFunc ℚ) T * RatFunc.X ^ (N' - N) := by rw [h]
      _ = _ := by rw [map_mul, map_pow, RatFunc.algebraMap_X]
  have h3 := RatFunc.algebraMap_injective ℚ h2
  have hdeg : T.natDegree ≤ N := by
    by_cases hT : T = 0
    · simp [hT]
    have := congrArg Polynomial.natDegree h3
    rw [Polynomial.natDegree_mul hT (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_X_pow] at this
    have h4 : (T.reflect N').natDegree ≤ N' :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl (le_max_right _ _))
    omega
  have hN : N' = N := max_eq_left hdeg
  rw [hN, Nat.sub_self, pow_zero, mul_one] at h3
  exact ⟨hdeg, h3⟩

/-! ### Palindromy of the cyclotomic polynomials -/

/-- For `r ≥ 2` the cyclotomic polynomial is palindromic: `reflect φ(r) Φ_r = Φ_r`. -/
theorem quickFncRu_reflect_cyclotomic {r : ℕ} (hr : 2 ≤ r) :
    (Polynomial.cyclotomic r ℚ).reflect r.totient = Polynomial.cyclotomic r ℚ := by
  set P := Polynomial.cyclotomic r ℚ with hP
  have hdeg : P.natDegree = r.totient := Polynomial.natDegree_cyclotomic r ℚ
  have hμ := Complex.isPrimitiveRoot_exp r (by omega)
  set μ := Complex.exp (2 * Real.pi * Complex.I / r) with hμdef
  have hμ0 : μ ≠ 0 := Complex.exp_ne_zero _
  have hroot : Polynomial.aeval μ⁻¹ (P.reflect r.totient) = 0 := by
    let _ : Invertible μ := invertibleOfNonzero hμ0
    have h := Polynomial.eval₂_reflect_mul_pow (algebraMap ℚ ℂ) μ r.totient P hdeg.le
    have hPμ : Polynomial.eval₂ (algebraMap ℚ ℂ) μ P = 0 := by
      rw [← Polynomial.aeval_def, hP, Polynomial.aeval_def, ← Polynomial.eval_map,
        Polynomial.map_cyclotomic]
      exact (Polynomial.isRoot_cyclotomic_iff_charZero (by omega)).mpr hμ
    rw [hPμ, invOf_eq_inv] at h
    rw [Polynomial.aeval_def]
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hμ0)
  have hdvd : P ∣ P.reflect r.totient := by
    have hmin : P = minpoly ℚ μ⁻¹ := by
      rw [hP]
      exact Polynomial.cyclotomic_eq_minpoly_rat hμ.inv (by omega)
    have h := minpoly.dvd ℚ μ⁻¹ hroot
    rwa [← hmin] at h
  obtain ⟨c, hc⟩ := hdvd
  have htop : (P.reflect r.totient).coeff r.totient = 1 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, hP,
      Polynomial.cyclotomic_coeff_zero ℚ (by omega)]
  have hne : P.reflect r.totient ≠ 0 := fun h ↦ by simp [h] at htop
  have hP0 : P ≠ 0 := Polynomial.cyclotomic_ne_zero r ℚ
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hne hc
  have hcdeg : c.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_mul hP0 hc0, hdeg] at h1
    have h2 : (P.reflect r.totient).natDegree ≤ r.totient :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg.le)
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hcdeg] at hc
  have hmon : P.coeff r.totient = 1 := by
    rw [← hdeg]
    exact (Polynomial.cyclotomic.monic r ℚ).leadingCoeff
  have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff r.totient) hc
  simp only [Polynomial.coeff_mul_C, hmon, htop, one_mul] at h1
  rw [hc, ← h1, Polynomial.C_1, mul_one]


/-! ### The polynomials `Q_r` and `D_n` -/

/-- `Φ_r(1) ≠ 0` for `r ≥ 2`. -/
theorem quickFncRu_eval_one_cyclotomic_ne_zero {r : ℕ} (hr : 2 ≤ r) :
    (Polynomial.cyclotomic r ℚ).eval 1 ≠ 0 := by
  intro h
  have h1 : (Polynomial.cyclotomic r ℚ).IsRoot 1 := h
  rw [Polynomial.isRoot_cyclotomic_iff_charZero (by omega)] at h1
  have := h1.eq_orderOf
  rw [orderOf_one] at this
  omega

/-- For `r ≥ 3`, `Φ_r = hom_{φ(r)/2}(G)` for some `G` of degree `≤ φ(r)/2`. -/
theorem quickFncRu_exists_hom_cyclotomic {r : ℕ} (hr : 3 ≤ r) :
    ∃ G : ℚ[X], G.natDegree ≤ r.totient / 2 ∧
      quickFncRu_hom (r.totient / 2) G = Polynomial.cyclotomic r ℚ := by
  have he : 2 * (r.totient / 2) = r.totient :=
    Nat.two_mul_div_two_of_even (Nat.totient_even (by omega))
  refine quickFncRu_exists_hom _ _ ?_ ?_
  · rw [he, Polynomial.natDegree_cyclotomic]
  · rw [he]
    exact quickFncRu_coeff_of_reflect (quickFncRu_reflect_cyclotomic (by omega))

/-- The `w`-form `G_r` of `Φ_r`: `hom_{φ(r)/2}(G_r) = Φ_r` for `r ≥ 3` (`G_r = 1` otherwise). -/
def quickFncRu_G (r : ℕ) : ℚ[X] :=
  if h : 3 ≤ r then (quickFncRu_exists_hom_cyclotomic h).choose else 1

/-- The defining property of `G_r`. -/
theorem quickFncRu_G_spec {r : ℕ} (hr : 3 ≤ r) :
    (quickFncRu_G r).natDegree ≤ r.totient / 2 ∧
      quickFncRu_hom (r.totient / 2) (quickFncRu_G r) = Polynomial.cyclotomic r ℚ := by
  simp only [quickFncRu_G, hr, ↓reduceDIte]
  exact (quickFncRu_exists_hom_cyclotomic hr).choose_spec

/-- `Q_r = G_r / Φ_r(1)`: for `r ≥ 3` the monic polynomial of degree `φ(r)/2` with
`Q_r(w(q)) (1 - q)^{φ(r)} = Φ_r(q)/Φ_r(1)`; its roots are the values `w(ζ) = ζ/(1 - ζ)²` at the
primitive `r`-th roots of unity `ζ`. -/
def quickFncRu_Q (r : ℕ) : ℚ[X] :=
  Polynomial.C ((Polynomial.cyclotomic r ℚ).eval 1)⁻¹ * quickFncRu_G r

/-- `Q_r` is monic of degree `φ(r)/2` (`r ≥ 3`). -/
theorem quickFncRu_Q_monic {r : ℕ} (hr : 3 ≤ r) :
    (quickFncRu_Q r).Monic ∧ (quickFncRu_Q r).natDegree = r.totient / 2 := by
  obtain ⟨hdeg, hhom⟩ := quickFncRu_G_spec hr
  have hlead : (quickFncRu_G r).coeff (r.totient / 2) =
      (Polynomial.cyclotomic r ℚ).eval 1 := by
    rw [← quickFncRu_eval_one_hom, hhom]
  have hc := quickFncRu_eval_one_cyclotomic_ne_zero (r := r) (by omega)
  have h1 : (quickFncRu_Q r).coeff (r.totient / 2) = 1 := by
    rw [quickFncRu_Q, Polynomial.coeff_C_mul, hlead, inv_mul_cancel₀ hc]
  have h2 : (quickFncRu_Q r).natDegree ≤ r.totient / 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hdeg
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ h2 h1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h2 (by rw [h1]; exact one_ne_zero)⟩

/-- **The defining identity of `Q_r`** (`r ≥ 3`): `Q_r(w(q)) (1 - q)^{φ(r)} = Φ_r(q)/Φ_r(1)`. -/
theorem quickFncRu_aeval_w_Q {r : ℕ} (hr : 3 ≤ r) :
    Polynomial.aeval quickFncRu_w (quickFncRu_Q r) * (1 - RatFunc.X) ^ r.totient =
      algebraMap ℚ (RatFunc ℚ) ((Polynomial.cyclotomic r ℚ).eval 1)⁻¹ *
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ) := by
  obtain ⟨hdeg, hhom⟩ := quickFncRu_G_spec hr
  have he : 2 * (r.totient / 2) = r.totient :=
    Nat.two_mul_div_two_of_even (Nat.totient_even (by omega))
  have h := quickFncRu_aeval_w_mul hdeg
  rw [hhom, he] at h
  rw [quickFncRu_Q, map_mul, Polynomial.aeval_C, mul_assoc, h]

/-- `Q_r(0) = 1/Φ_r(1)` (`r ≥ 3`). -/
theorem quickFncRu_eval_zero_Q {r : ℕ} (hr : 3 ≤ r) :
    (quickFncRu_Q r).eval 0 = ((Polynomial.cyclotomic r ℚ).eval 1)⁻¹ := by
  obtain ⟨_, hhom⟩ := quickFncRu_G_spec hr
  have h0 : (quickFncRu_G r).coeff 0 = 1 := by
    rw [← quickFncRu_eval_zero_hom (r.totient / 2), hhom, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.cyclotomic_coeff_zero ℚ (by omega)]
  rw [quickFncRu_Q, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
    h0, mul_one]

/-- Evaluating `hom_M(A)` at a complex point `z ≠ 1`: `hom_M(A)(z) = (1 - z)^{2M} A(z/(1 - z)²)`
when `deg A ≤ M`. -/
theorem quickFncRu_aeval_hom {A : ℚ[X]} {M : ℕ} (hA : A.natDegree ≤ M) {z : ℂ} (hz : z ≠ 1) :
    Polynomial.aeval z (quickFncRu_hom M A) =
      (1 - z) ^ (2 * M) * Polynomial.aeval (z / (1 - z) ^ 2) A := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.mpr hz.symm
  conv_rhs => rw [A.as_sum_range' (M + 1) (by omega)]
  rw [quickFncRu_hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.aeval_monomial, map_mul, map_mul, map_pow, map_pow, map_sub, map_one,
    Polynomial.aeval_C, Polynomial.aeval_X, div_pow, ← pow_mul,
    show 2 * M = 2 * k + 2 * (M - k) by omega, pow_add]
  field_simp

/-- **The roots of `Q_r`.** For `r ≥ 3` and every primitive `r`-th root of unity `ζ ∈ ℂ`,
`Q_r(ζ/(1 - ζ)²) = 0`. (`Q_r` is monic of degree `φ(r)/2`, and `ζ`, `ζ⁻¹` give the same value,
so `Q_r = ∏ (w - ζ/(1 - ζ)²)` over the reciprocal pairs.) -/
theorem quickFncRu_aeval_Q_primitiveRoot {r : ℕ} (hr : 3 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) : Polynomial.aeval (ζ / (1 - ζ) ^ 2) (quickFncRu_Q r) = 0 := by
  obtain ⟨hdeg, hhom⟩ := quickFncRu_G_spec hr
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have h1 : (1 - ζ) ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have h0 : Polynomial.aeval ζ (Polynomial.cyclotomic r ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff_charZero (by omega)).mpr hζ
  rw [← hhom, quickFncRu_aeval_hom hdeg hζ1] at h0
  have hG := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ h1)
  rw [quickFncRu_Q, map_mul, hG, mul_zero]

/-- `D_n(w) = (w + 1/4)^{max(n-2,0)} ∏_{r=3}^{⌊(n+1)/2⌋} Q_r(w)^{2n-4r+3}`. -/
def quickFncRu_D (n : ℕ) : ℚ[X] :=
  (Polynomial.X + Polynomial.C (1 / 4 : ℚ)) ^ (n - 2) *
    ∏ r ∈ Finset.Icc 3 ((n + 1) / 2), quickFncRu_Q r ^ (2 * n + 3 - 4 * r)

/-- The cyclotomic part `∏_{r=3}^{⌊(n+1)/2⌋} Φ_r^{2n+3-4r}` of the sharp denominator. -/
def quickFncRu_cyc (n : ℕ) : ℚ[X] :=
  ∏ r ∈ Finset.Icc 3 ((n + 1) / 2), Polynomial.cyclotomic r ℚ ^ (2 * n + 3 - 4 * r)

/-- `σ_n = Σ_{r=3}^{⌊(n+1)/2⌋} (2n+3-4r) φ(r)/2`, so that `deg D_n = (n - 2) + σ_n`. -/
def quickFncRu_sigma (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 3 ((n + 1) / 2), (2 * n + 3 - 4 * r) * (r.totient / 2)

/-- The product of the `Q_r` powers in `D_n` is monic. -/
theorem quickFncRu_prodQ_monic (n : ℕ) :
    (∏ r ∈ Finset.Icc 3 ((n + 1) / 2), quickFncRu_Q r ^ (2 * n + 3 - 4 * r)).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ hr ↦
    (quickFncRu_Q_monic (Finset.mem_Icc.mp hr).1).1.pow _

/-- `D_n` is monic. -/
theorem quickFncRu_D_monic (n : ℕ) : (quickFncRu_D n).Monic :=
  ((Polynomial.monic_X_add_C _).pow _).mul (quickFncRu_prodQ_monic n)

/-- `deg D_n = (n - 2) + σ_n`. -/
theorem quickFncRu_natDegree_D (n : ℕ) :
    (quickFncRu_D n).natDegree = n - 2 + quickFncRu_sigma n := by
  rw [quickFncRu_D, ((Polynomial.monic_X_add_C _).pow _).natDegree_mul (quickFncRu_prodQ_monic n),
    (Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
    Polynomial.natDegree_prod_of_monic _ _ fun r hr ↦
      (quickFncRu_Q_monic (Finset.mem_Icc.mp hr).1).1.pow _, quickFncRu_sigma]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [(quickFncRu_Q_monic (Finset.mem_Icc.mp hr).1).1.natDegree_pow,
    (quickFncRu_Q_monic (Finset.mem_Icc.mp hr).1).2]

/-- `D_n(0) ≠ 0`: all roots of `D_n` are negative. -/
theorem quickFncRu_eval_zero_D (n : ℕ) : (quickFncRu_D n).eval 0 ≠ 0 := by
  rw [quickFncRu_D, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
  refine mul_ne_zero (pow_ne_zero _ (by simp)) (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
  have hr3 := (Finset.mem_Icc.mp hr).1
  rw [Polynomial.eval_pow, quickFncRu_eval_zero_Q hr3]
  exact pow_ne_zero _ (inv_ne_zero (quickFncRu_eval_one_cyclotomic_ne_zero (by omega)))

/-- `2 σ_n = Σ_r φ(r) (2n+3-4r)`. -/
theorem quickFncRu_two_mul_sigma (n : ℕ) :
    2 * quickFncRu_sigma n =
      ∑ r ∈ Finset.Icc 3 ((n + 1) / 2), r.totient * (2 * n + 3 - 4 * r) := by
  rw [quickFncRu_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have he : 2 * (r.totient / 2) = r.totient :=
    Nat.two_mul_div_two_of_even (Nat.totient_even (by have := (Finset.mem_Icc.mp hr).1; omega))
  rw [mul_comm (2 * n + 3 - 4 * r), ← mul_assoc, he]

/-- **`D_n` in the variable `q`.** `D_n(w(q)) (1 - q)^{2 deg D_n} = κ (1 + q)^{2(n-2)}
∏_{r=3}^{⌊(n+1)/2⌋} Φ_r(q)^{2n+3-4r}` for a nonzero rational constant `κ`. -/
theorem quickFncRu_aeval_w_D (n : ℕ) : ∃ κ : ℚ, κ ≠ 0 ∧
    Polynomial.aeval quickFncRu_w (quickFncRu_D n) *
        (1 - RatFunc.X) ^ (2 * (n - 2 + quickFncRu_sigma n)) =
      algebraMap ℚ (RatFunc ℚ) κ * (1 + RatFunc.X) ^ (2 * (n - 2)) *
        algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_cyc n) := by
  set I := Finset.Icc 3 ((n + 1) / 2) with hI
  refine ⟨(1 / 4 : ℚ) ^ (n - 2) *
    ∏ r ∈ I, (((Polynomial.cyclotomic r ℚ).eval 1)⁻¹) ^ (2 * n + 3 - 4 * r), ?_, ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
    have hr3 := (Finset.mem_Icc.mp hr).1
    exact pow_ne_zero _ (inv_ne_zero (quickFncRu_eval_one_cyclotomic_ne_zero (by omega)))
  have h1 := quickFncRu_one_sub_X_ne_zero
  have hw : Polynomial.aeval quickFncRu_w (Polynomial.X + Polynomial.C (1 / 4 : ℚ)) *
      (1 - RatFunc.X) ^ 2 = algebraMap ℚ (RatFunc ℚ) (1 / 4) * (1 + RatFunc.X) ^ 2 := by
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, quickFncRu_w, add_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 h1)]
    simp only [one_div, map_inv₀, eq_ratCast, Rat.cast_ofNat]
    ring
  have hsplit : (1 - RatFunc.X : RatFunc ℚ) ^ (2 * (n - 2 + quickFncRu_sigma n)) =
      ((1 - RatFunc.X) ^ 2) ^ (n - 2) *
        ∏ r ∈ I, ((1 - RatFunc.X) ^ r.totient) ^ (2 * n + 3 - 4 * r) := by
    rw [mul_add, pow_add, ← pow_mul, quickFncRu_two_mul_sigma, ← hI]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun r _ ↦ pow_mul _ _ _
  have hQ : ∀ r ∈ I, (Polynomial.aeval quickFncRu_w (quickFncRu_Q r ^ (2 * n + 3 - 4 * r))) *
      ((1 - RatFunc.X) ^ r.totient) ^ (2 * n + 3 - 4 * r) =
      algebraMap ℚ (RatFunc ℚ) ((((Polynomial.cyclotomic r ℚ).eval 1)⁻¹) ^ (2 * n + 3 - 4 * r)) *
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ ^ (2 * n + 3 - 4 * r)) := by
    intro r hr
    rw [map_pow, ← mul_pow, quickFncRu_aeval_w_Q (Finset.mem_Icc.mp hr).1, mul_pow, map_pow,
      map_pow]
  rw [quickFncRu_D, map_mul, map_pow, map_prod, ← hI, hsplit, mul_mul_mul_comm, ← mul_pow, hw,
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl hQ, Finset.prod_mul_distrib, quickFncRu_cyc,
    map_prod, ← hI, map_mul, map_pow, map_prod, mul_pow, ← pow_mul]
  ring

/-! ### The sharp denominator and its inversion -/

/-- The sharp denominator of `QuickCycloDenom.lean` for `n ≥ 1`:
`∏_{d=1}^{⌊(n+1)/2⌋} Φ_d^{2n+3-4d} = (q - 1)^{2n-1} (q + 1)^{2n-5} ∏_{r=3}^{⌊(n+1)/2⌋}
Φ_r^{2n+3-4r}` (natural-number subtraction; the middle factor is `1` for `n ≤ 2`). -/
theorem quickFncRu_denomSharp_eq {n : ℕ} (hn : 1 ≤ n) :
    quickCyclo_denomSharp n = (Polynomial.X - 1) ^ (2 * n - 1) *
      (Polynomial.X + 1) ^ (2 * n - 5) * quickFncRu_cyc n := by
  rw [quickCyclo_denomSharp, quickFncRu_cyc]
  rcases Nat.lt_or_ge n 3 with h | h
  · have h1 : (n + 1) / 2 = 1 := by omega
    have h2 : 2 * n - 5 = 0 := by omega
    rw [h1, h2, Finset.Icc_self, Finset.prod_singleton, Polynomial.cyclotomic_one, pow_zero,
      mul_one, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one,
      show 2 * n + 3 - 4 * 1 = 2 * n - 1 by omega, mul_one]
  · have hm : 2 ≤ (n + 1) / 2 := by omega
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ (n + 1) / 2),
      Finset.prod_insert (by simp), show (1 : ℕ) + 1 = 2 by rfl,
      ← Finset.insert_Icc_add_one_left_eq_Icc hm, Finset.prod_insert (by simp),
      show (2 : ℕ) + 1 = 3 by rfl, Polynomial.cyclotomic_one, Polynomial.cyclotomic_two,
      show 2 * n + 3 - 4 * 1 = 2 * n - 1 by omega, show 2 * n + 3 - 4 * 2 = 2 * n - 5 by omega]
    ring

/-- `(q - 1)(1/q) · q = -(q - 1)`. -/
theorem quickFncRu_inversionRat_X_sub_one :
    inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1)) * RatFunc.X =
      -algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1) := by
  rw [map_sub, map_one, map_sub, map_one, RatFunc.algebraMap_X, inversionRat_X, sub_mul,
    inv_mul_cancel₀ RatFunc.X_ne_zero, one_mul]
  ring

/-- `(q + 1)(1/q) · q = q + 1`. -/
theorem quickFncRu_inversionRat_X_add_one :
    inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1)) * RatFunc.X =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) := by
  rw [map_add, map_one, map_add, map_one, RatFunc.algebraMap_X, inversionRat_X, add_mul,
    inv_mul_cancel₀ RatFunc.X_ne_zero, one_mul]
  ring

/-- **Inversion of the sharp denominator.** For `n ≥ 1` and
`δ_n = (2n - 1) + (2n - 5) + 2σ_n`: `D♯_n(1/q) q^{δ_n} = -D♯_n(q)`. -/
theorem quickFncRu_inversionRat_denomSharp {n : ℕ} (hn : 1 ≤ n) :
    inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp n)) *
        RatFunc.X ^ (2 * n - 1 + (2 * n - 5) + 2 * quickFncRu_sigma n) =
      -algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp n) := by
  set I := Finset.Icc 3 ((n + 1) / 2) with hI
  have h3 : ∀ r ∈ I, (inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ)) ^
      (2 * n + 3 - 4 * r)) * RatFunc.X ^ (r.totient * (2 * n + 3 - 4 * r)) =
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ)) ^ (2 * n + 3 - 4 * r) := by
    intro r hr
    have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [pow_mul, ← mul_pow, quickFncRu_inversionRat_mul_X_pow
      (Polynomial.natDegree_cyclotomic r ℚ).le, quickFncRu_reflect_cyclotomic hr2]
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [quickFncRu_denomSharp_eq hn, quickFncRu_two_mul_sigma, ← hI, quickFncRu_cyc, ← hI,
    map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_prod, map_prod,
    pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum]
  calc inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1)) ^ (2 * n - 1) *
        inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1)) ^ (2 * n - 5) *
        (∏ r ∈ I, inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ ^
          (2 * n + 3 - 4 * r)))) *
        (RatFunc.X ^ (2 * n - 1) * RatFunc.X ^ (2 * n - 5) *
          ∏ r ∈ I, RatFunc.X ^ (r.totient * (2 * n + 3 - 4 * r)))
      = (inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1)) * RatFunc.X) ^
          (2 * n - 1) *
        (inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1)) * RatFunc.X) ^
          (2 * n - 5) *
        ∏ r ∈ I, (inversionRat (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ)) ^
          (2 * n + 3 - 4 * r)) * RatFunc.X ^ (r.totient * (2 * n + 3 - 4 * r)) := by
        rw [Finset.prod_mul_distrib, mul_pow, mul_pow]
        simp only [map_pow]
        ring
    _ = _ := by
        rw [quickFncRu_inversionRat_X_sub_one, quickFncRu_inversionRat_X_add_one,
          Finset.prod_congr rfl h3, hodd.neg_pow]
        simp only [map_pow]
        ring

/-! ### The core reduction -/

/-- A polynomial with `reflect (2N+1) T = T` vanishes at `-1` and is `(q + 1) T₀` with
`reflect (2N) T₀ = T₀`. -/
theorem quickFncRu_odd_palindromic {T : ℚ[X]} {N : ℕ} (hT : T.natDegree ≤ 2 * N + 1)
    (hpal : T.reflect (2 * N + 1) = T) :
    ∃ T₀ : ℚ[X], T = (Polynomial.X + 1) * T₀ ∧ T₀.natDegree ≤ 2 * N ∧
      T₀.reflect (2 * N) = T₀ := by
  have hroot : T.IsRoot (-1) := by
    let _ : Invertible (-1 : ℚ) := invertibleOfNonzero (by norm_num)
    have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℚ) (-1 : ℚ) (2 * N + 1) T hT
    rw [hpal, invOf_eq_inv, inv_neg, inv_one, (odd_two_mul_add_one N).neg_one_pow] at h
    rw [Polynomial.IsRoot.def, Polynomial.eval]
    linarith
  have hX1 : Polynomial.X - Polynomial.C (-1 : ℚ) = Polynomial.X + 1 := by
    rw [Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add]
  set T₀ := T /ₘ (Polynomial.X - Polynomial.C (-1)) with hT₀def
  have hT₀ : (Polynomial.X + 1) * T₀ = T := by
    rw [← hX1]
    exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hne : (Polynomial.X + 1 : ℚ[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_add_C_ne_zero 1
  have hdeg0 : T₀.natDegree ≤ 2 * N := by
    by_cases h0 : T₀ = 0
    · simp [h0]
    have := congrArg Polynomial.natDegree hT₀
    rw [Polynomial.natDegree_mul hne h0, ← Polynomial.C_1, Polynomial.natDegree_X_add_C] at this
    omega
  refine ⟨T₀, hT₀.symm, hdeg0, ?_⟩
  have h1 : (Polynomial.X + 1 : ℚ[X]).reflect 1 = Polynomial.X + 1 := by
    have h := quickFncRu_inversionRat_mul_X_pow (p := Polynomial.X + 1) (N := 1)
      (by rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C])
    rw [pow_one, quickFncRu_inversionRat_X_add_one] at h
    exact (RatFunc.algebraMap_injective ℚ h).symm
  have h2 := Polynomial.reflect_mul (Polynomial.X + 1) T₀ (F := 1) (G := 2 * N)
    (by rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]) hdeg0
  rw [show 1 + 2 * N = 2 * N + 1 by ring, hT₀, hpal, h1] at h2
  exact (mul_left_cancel₀ hne (hT₀.trans h2)).symm

/-- **Core reduction.** Let `n ≥ 1` and let `g = N(q)/D♯_n(q)` be reciprocal-odd,
`g(1/q) = -g(q)`. Then `g = s(q) A(w(q))/D_n(w(q))` for a polynomial `A` of degree at most
`n - 1 + deg D_n`. -/
theorem quickFncRu_core {n : ℕ} (hn : 1 ≤ n) {g : RatFunc ℚ} {Nq : ℚ[X]}
    (hg : g = algebraMap ℚ[X] (RatFunc ℚ) Nq /
      algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp n))
    (hinv : inversionRat g = -g) :
    ∃ A : ℚ[X], A.natDegree ≤ n - 1 + (quickFncRu_D n).natDegree ∧
      g = quickFncRu_s * (Polynomial.aeval quickFncRu_w A /
        Polynomial.aeval quickFncRu_w (quickFncRu_D n)) := by
  set D := quickCyclo_denomSharp n with hDdef
  set σ := quickFncRu_sigma n with hσ
  set M := n - 1 + (quickFncRu_D n).natDegree with hM
  have hMσ : M = n - 1 + (n - 2 + σ) := by rw [hM, quickFncRu_natDegree_D]
  have hD0 : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 :=
    RatFunc.algebraMap_ne_zero (quickCyclo_denomSharp_ne_zero n)
  have hDi0 : inversionRat (algebraMap ℚ[X] (RatFunc ℚ) D) ≠ 0 :=
    (map_ne_zero inversionRat).mpr hD0
  set δ := 2 * n - 1 + (2 * n - 5) + 2 * σ with hδ
  have hDinv := quickFncRu_inversionRat_denomSharp hn
  rw [← hDdef, ← hσ, ← hδ] at hDinv
  -- palindromy of the numerator
  have hNpal : inversionRat (algebraMap ℚ[X] (RatFunc ℚ) Nq) * RatFunc.X ^ δ =
      algebraMap ℚ[X] (RatFunc ℚ) Nq := by
    have h := hinv
    rw [hg, map_div₀, div_eq_iff hDi0] at h
    rw [h, mul_assoc, hDinv]
    field_simp
  obtain ⟨hNdeg, hNref⟩ := quickFncRu_palindromic_of_inversionRat hNpal
  -- the reduced numerator `T₀`
  obtain ⟨T₀, hT₀deg, hT₀pal, hT₀rel⟩ : ∃ T₀ : ℚ[X], T₀.natDegree ≤ 2 * M ∧
      (∀ i ≤ 2 * M, T₀.coeff (2 * M - i) = T₀.coeff i) ∧
      (1 + RatFunc.X : RatFunc ℚ) ^ (2 * (n - 2)) * algebraMap ℚ[X] (RatFunc ℚ) Nq =
        (1 + RatFunc.X) ^ (1 + (2 * n - 5)) * algebraMap ℚ[X] (RatFunc ℚ) T₀ := by
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · have hσ0 : σ = 0 := by
        rw [hσ, quickFncRu_sigma, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hδ' : δ = 2 * M + 1 := by rw [hδ, hMσ, hσ0]; omega
      rw [hδ'] at hNdeg hNref
      obtain ⟨T₀, hT, hdeg, href⟩ := quickFncRu_odd_palindromic hNdeg hNref
      refine ⟨T₀, hdeg, quickFncRu_coeff_of_reflect href, ?_⟩
      rw [show 2 * (n - 2) = 0 by omega, show 1 + (2 * n - 5) = 1 by omega, pow_zero, one_mul,
        pow_one, hT, map_mul, map_add, map_one, RatFunc.algebraMap_X, add_comm RatFunc.X]
    · have hδ' : δ = 2 * M := by rw [hδ, hMσ]; omega
      rw [hδ'] at hNdeg hNref
      exact ⟨Nq, hNdeg, quickFncRu_coeff_of_reflect hNref, by
        rw [show 1 + (2 * n - 5) = 2 * (n - 2) by omega]⟩
  obtain ⟨A₀, hA₀deg, hA₀⟩ := quickFncRu_exists_hom M T₀ hT₀deg hT₀pal
  obtain ⟨κ, hκ, hDw⟩ := quickFncRu_aeval_w_D n
  refine ⟨Polynomial.C (-κ) * A₀, (Polynomial.natDegree_C_mul_le _ _).trans hA₀deg, ?_⟩
  -- the identity
  have h1 := quickFncRu_one_sub_X_ne_zero
  have h2 := quickFncRu_one_add_X_ne_zero
  have hcyc : algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_cyc n) ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    exact pow_ne_zero _ (Polynomial.cyclotomic_ne_zero r ℚ)
  have hκ' : algebraMap ℚ (RatFunc ℚ) κ ≠ 0 := (map_ne_zero _).mpr hκ
  have hAw : Polynomial.aeval quickFncRu_w A₀ * (1 - RatFunc.X) ^ (2 * M) =
      algebraMap ℚ[X] (RatFunc ℚ) T₀ := by
    rw [quickFncRu_aeval_w_mul hA₀deg, hA₀]
  have hdD : (quickFncRu_D n).natDegree = n - 2 + σ := quickFncRu_natDegree_D n
  have hMd : 2 * M = 2 * (n - 2 + σ) + (2 * n - 1) - 1 := by rw [hMσ]; omega
  have hDecomp := quickFncRu_denomSharp_eq hn
  rw [← hDdef] at hDecomp
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hsign : (RatFunc.X - 1 : RatFunc ℚ) ^ (2 * n - 1) = -(1 - RatFunc.X) ^ (2 * n - 1) := by
    rw [← neg_sub, hodd.neg_pow]
  have hAD : Polynomial.aeval quickFncRu_w (quickFncRu_D n) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, eq_comm] at hDw
    exact mul_ne_zero (mul_ne_zero hκ' (pow_ne_zero _ h2)) hcyc hDw
  rw [← hσ] at hDw
  -- assemble
  have haD : algebraMap ℚ[X] (RatFunc ℚ) D = (RatFunc.X - 1) ^ (2 * n - 1) *
      (RatFunc.X + 1) ^ (2 * n - 5) * algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_cyc n) := by
    rw [hDecomp, map_mul, map_mul, map_pow, map_pow, map_sub, map_add, map_one,
      RatFunc.algebraMap_X]
  have e1 : g * (-(1 - RatFunc.X) ^ (2 * n - 1) * (1 + RatFunc.X) ^ (2 * n - 5) *
      algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_cyc n)) = algebraMap ℚ[X] (RatFunc ℚ) Nq := by
    rw [← hsign, add_comm (1 : RatFunc ℚ), ← haD, hg, div_mul_cancel₀ _ hD0]
  have key : g * ((1 - RatFunc.X) ^ (2 * n - 1) * (1 + RatFunc.X) ^ (2 * (n - 2)) *
      algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_cyc n)) =
        -((1 + RatFunc.X) * algebraMap ℚ[X] (RatFunc ℚ) T₀) := by
    refine mul_right_cancel₀ (pow_ne_zero (2 * n - 5) h2) ?_
    linear_combination (-(1 + RatFunc.X) ^ (2 * (n - 2))) * e1 - hT₀rel
  have hexp : (1 - RatFunc.X : RatFunc ℚ) * (1 - RatFunc.X) ^ (2 * M) =
      (1 - RatFunc.X) ^ (2 * (n - 2 + σ)) * (1 - RatFunc.X) ^ (2 * n - 1) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hmain : g * (Polynomial.aeval quickFncRu_w (quickFncRu_D n) * (1 - RatFunc.X)) =
      (1 + RatFunc.X) * (algebraMap ℚ (RatFunc ℚ) (-κ) * Polynomial.aeval quickFncRu_w A₀) := by
    refine mul_right_cancel₀ (pow_ne_zero (2 * M) h1) ?_
    calc g * (Polynomial.aeval quickFncRu_w (quickFncRu_D n) * (1 - RatFunc.X)) *
          (1 - RatFunc.X) ^ (2 * M)
        = g * (Polynomial.aeval quickFncRu_w (quickFncRu_D n) *
            (1 - RatFunc.X) ^ (2 * (n - 2 + σ))) * (1 - RatFunc.X) ^ (2 * n - 1) := by
          rw [mul_assoc, mul_assoc, hexp]
          ring
      _ = algebraMap ℚ (RatFunc ℚ) κ * (g * ((1 - RatFunc.X) ^ (2 * n - 1) *
            (1 + RatFunc.X) ^ (2 * (n - 2)) * algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_cyc n))) := by
          rw [hDw]
          ring
      _ = algebraMap ℚ (RatFunc ℚ) κ * -((1 + RatFunc.X) * algebraMap ℚ[X] (RatFunc ℚ) T₀) := by
          rw [key]
      _ = _ := by
          rw [mul_assoc, mul_assoc, hAw, map_neg]
          ring
  rw [map_mul, Polynomial.aeval_C, quickFncRu_s]
  field_simp
  linear_combination hmain


/-! ### The slices: RU1 and RU2 -/

/-- `w(1/q) = w(q)`. -/
theorem quickFncRu_inversionRat_w : inversionRat quickFncRu_w = quickFncRu_w := by
  have h1 := quickFncRu_one_sub_X_ne_zero
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1' : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  rw [quickFncRu_w, map_div₀, map_pow, map_sub, map_one, inversionRat_X]
  field_simp
  ring

/-- `s(1/q) = -s(q)`. -/
theorem quickFncRu_inversionRat_s : inversionRat quickFncRu_s = -quickFncRu_s := by
  have h1 := quickFncRu_one_sub_X_ne_zero
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1' : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  rw [quickFncRu_s, map_div₀, map_add, map_sub, map_one, inversionRat_X]
  field_simp
  ring

/-- `H(w(1/q)) = H(w(q))`: the inversion fixes the image of the substitution. -/
theorem quickFncRu_inversionRat_wSub (H : RatFunc ℚ) :
    inversionRat (quickFncRu_wSub H) = quickFncRu_wSub H := by
  have hpoly : ∀ p : ℚ[X], inversionRat (quickFncRu_wSub (algebraMap ℚ[X] (RatFunc ℚ) p)) =
      quickFncRu_wSub (algebraMap ℚ[X] (RatFunc ℚ) p) := by
    intro p
    rw [quickFncRu_wSub_algebraMap, Polynomial.aeval_def, Polynomial.hom_eval₂,
      quickFncRu_inversionRat_w, Subsingleton.elim (inversionRat.comp (algebraMap ℚ (RatFunc ℚ)))
        (algebraMap ℚ (RatFunc ℚ))]
  rw [← RatFunc.num_div_denom H, map_div₀, map_div₀, hpoly, hpoly]

/-- **RU1, converse (the one-axis identity).** For every `H`, `s(q) H(w(q))` is
reciprocal-odd. -/
theorem quickFncRu_reciprocal_s_mul_wSub (H : RatFunc ℚ) :
    reciprocal (quickFncRu_s * quickFncRu_wSub H) = -(quickFncRu_s * quickFncRu_wSub H) := by
  rw [← inversionRat_apply, map_mul, quickFncRu_inversionRat_s, quickFncRu_inversionRat_wSub,
    neg_mul]

/-- Every rational function with expansion `R_{j,k}` is `N(q)/D♯_{j+k}(q)` with `N ∈ ℚ[q]`. -/
theorem quickFncRu_slice_eq_div (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ Nq : ℚ[X], R = algebraMap ℚ[X] (RatFunc ℚ) Nq /
      algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp (j + k)) := by
  obtain ⟨c, hc⟩ := quickCyclo_slice_denomSharp_dvd j k R hR
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact quickCyclo_denomSharp_ne_zero _ hc
  refine ⟨R.num * c, ?_⟩
  rw [hc, map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hc0),
    RatFunc.num_div_denom]

/-- The rational function `A/D_n` of `w` is regular at `w = 0`. -/
theorem quickFncRu_div_D_mem_regAt (A : ℚ[X]) (n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n) ∈ regAt 0 := by
  refine div_mem_regAt A _ ?_
  rw [← map_zero (algebraMap ℚ ℂ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact (map_ne_zero _).mpr (quickFncRu_eval_zero_D n)

/-- The quotient `H` in `g = s · H(w)` is unique. -/
theorem quickFncRu_H_unique {g H H' : RatFunc ℚ} (h : g = quickFncRu_s * quickFncRu_wSub H)
    (h' : g = quickFncRu_s * quickFncRu_wSub H') : H' = H := by
  have hs : quickFncRu_s ≠ 0 :=
    div_ne_zero quickFncRu_one_add_X_ne_zero quickFncRu_one_sub_X_ne_zero
  exact quickFncRu_wSub_injective (mul_left_cancel₀ hs (h'.symm.trans h))

/-- From the core reduction: a reciprocal-odd `g = N/D♯_n` (`n ≥ 1`) is `s · H(w)` with
`H = A/D_n`, `deg A ≤ n - 1 + deg D_n`. -/
theorem quickFncRu_exists_H {n : ℕ} (hn : 1 ≤ n) {g : RatFunc ℚ} {Nq : ℚ[X]}
    (hg : g = algebraMap ℚ[X] (RatFunc ℚ) Nq /
      algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp n))
    (hinv : inversionRat g = -g) :
    ∃ A : ℚ[X], A.natDegree ≤ n - 1 + (quickFncRu_D n).natDegree ∧
      g = quickFncRu_s * quickFncRu_wSub
        (algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n)) := by
  obtain ⟨A, hA, h⟩ := quickFncRu_core hn hg hinv
  refine ⟨A, hA, ?_⟩
  rw [map_div₀, quickFncRu_wSub_algebraMap, quickFncRu_wSub_algebraMap]
  exact h

/-- Division by the monic `D_n`: `A/D_n = P + N/D_n` with `P = A /ₘ D_n`, `N = A %ₘ D_n`,
`deg N < deg D_n`; and this decomposition is unique. -/
theorem quickFncRu_partialFraction (A : ℚ[X]) (n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n) =
        algebraMap ℚ[X] (RatFunc ℚ) (A /ₘ quickFncRu_D n) +
          algebraMap ℚ[X] (RatFunc ℚ) (A %ₘ quickFncRu_D n) /
            algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n) ∧
      (A /ₘ quickFncRu_D n).natDegree = A.natDegree - (quickFncRu_D n).natDegree ∧
      (A %ₘ quickFncRu_D n).degree < (quickFncRu_D n).degree ∧
      ∀ P' N' : ℚ[X], N'.degree < (quickFncRu_D n).degree →
        algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n) =
          algebraMap ℚ[X] (RatFunc ℚ) P' + algebraMap ℚ[X] (RatFunc ℚ) N' /
            algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n) →
        P' = A /ₘ quickFncRu_D n ∧ N' = A %ₘ quickFncRu_D n := by
  have hmon := quickFncRu_D_monic n
  have hD0 : algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hmon.ne_zero
  have hA := Polynomial.modByMonic_add_div A (quickFncRu_D n)
  refine ⟨?_, Polynomial.natDegree_divByMonic A hmon, Polynomial.degree_modByMonic_lt A hmon,
    fun P' N' hN' h ↦ ?_⟩
  · conv_lhs => rw [← hA]
    rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hD0, add_comm]
  · rw [div_eq_iff hD0, add_mul, div_mul_cancel₀ _ hD0] at h
    have h' : N' + quickFncRu_D n * P' = A := by
      apply RatFunc.algebraMap_injective ℚ
      rw [h, map_add, map_mul]
      ring
    obtain ⟨h1, h2⟩ := Polynomial.div_modByMonic_unique P' N' hmon ⟨h', hN'⟩
    exact ⟨h1.symm, h2.symm⟩

/-- **RU1 for the slices `R_{j,k}`, `j, k ≥ 1` (unconditional).** Every rational function `R`
whose expansion at `q = 0` is the slice `R_{j,k}` of the free energy is `R = s(q) H(w(q))` for a
unique `H ∈ ℚ(w)`, and `H` is regular at `w = 0`. -/
theorem quickFncRu_slice_RU1 {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ H : RatFunc ℚ, R = quickFncRu_s * quickFncRu_wSub H ∧ H ∈ regAt 0 ∧
      ∀ H' : RatFunc ℚ, R = quickFncRu_s * quickFncRu_wSub H' → H' = H := by
  obtain ⟨Nq, hNq⟩ := quickFncRu_slice_eq_div j k R hR
  have hinv : inversionRat R = -R := by
    rw [inversionRat_apply]
    exact slice_htFreeEnergy_reciprocal hj hk R hR
  obtain ⟨A, -, hA⟩ := quickFncRu_exists_H (by omega) hNq hinv
  exact ⟨_, hA, quickFncRu_div_D_mem_regAt A _, fun H' h' ↦ quickFncRu_H_unique hA h'⟩

/-- The planar slices are `N(q)/D♯_m(q)` and their shift by `1/(2m)` is reciprocal-odd. -/
theorem quickFncRu_planar_aux {m : ℕ} (hm : 1 ≤ m) (R : RatFunc ℚ) (Nq : ℚ[X])
    (hNq : R = algebraMap ℚ[X] (RatFunc ℚ) Nq /
      algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp m))
    (hrec : reciprocal R = -R - RatFunc.C (1 / (m : ℚ))) :
    ∃ H : RatFunc ℚ, R + RatFunc.C (1 / (2 * m : ℚ)) = quickFncRu_s * quickFncRu_wSub H ∧
      H ∈ regAt 0 := by
  have hD0 : algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp m) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (quickCyclo_denomSharp_ne_zero m)
  have hg : R + RatFunc.C (1 / (2 * m : ℚ)) =
      algebraMap ℚ[X] (RatFunc ℚ) (Nq + Polynomial.C (1 / (2 * m : ℚ)) *
        quickCyclo_denomSharp m) / algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp m) := by
    rw [hNq, map_add, map_mul, RatFunc.algebraMap_C, add_div, mul_div_cancel_right₀ _ hD0]
  have hinv : inversionRat (R + RatFunc.C (1 / (2 * m : ℚ))) =
      -(R + RatFunc.C (1 / (2 * m : ℚ))) := by
    rw [map_add, inversionRat_apply, hrec, ratFunc_C_eq_ratCast, ratFunc_C_eq_ratCast,
      map_ratCast]
    have hm0 : (m : RatFunc ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast
    field_simp
    ring
  obtain ⟨A, -, hA⟩ := quickFncRu_exists_H hm hg hinv
  exact ⟨_, hA, quickFncRu_div_D_mem_regAt A _⟩

/-- **RU1 for the planar slices `R_{m,0}`, `m ≥ 1`.** Here `[u^m] L/2 = -1/(2m)`, and
`R_{m,0} + 1/(2m) = s(q) H(w(q))` for a unique `H ∈ ℚ(w)`, regular at `w = 0`. -/
theorem quickFncRu_slice_RU1_left {m : ℕ} (hm : 1 ≤ m) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy m 0 : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ H : RatFunc ℚ, R + RatFunc.C (1 / (2 * m : ℚ)) = quickFncRu_s * quickFncRu_wSub H ∧
      H ∈ regAt 0 ∧ ∀ H' : RatFunc ℚ,
        R + RatFunc.C (1 / (2 * m : ℚ)) = quickFncRu_s * quickFncRu_wSub H' → H' = H := by
  obtain ⟨Nq, hNq⟩ := quickFncRu_slice_eq_div m 0 R hR
  rw [Nat.add_zero] at hNq
  obtain ⟨H, hH, hreg⟩ :=
    quickFncRu_planar_aux hm R Nq hNq (slice_htFreeEnergy_reciprocal_left hm R hR)
  exact ⟨H, hH, hreg, fun H' h' ↦ quickFncRu_H_unique hH h'⟩

/-- **RU1 for the planar slices `R_{0,m}`, `m ≥ 1`**: `R_{0,m} + 1/(2m) = s(q) H(w(q))` for a
unique `H ∈ ℚ(w)`, regular at `w = 0`. -/
theorem quickFncRu_slice_RU1_right {m : ℕ} (hm : 1 ≤ m) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy 0 m : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ H : RatFunc ℚ, R + RatFunc.C (1 / (2 * m : ℚ)) = quickFncRu_s * quickFncRu_wSub H ∧
      H ∈ regAt 0 ∧ ∀ H' : RatFunc ℚ,
        R + RatFunc.C (1 / (2 * m : ℚ)) = quickFncRu_s * quickFncRu_wSub H' → H' = H := by
  obtain ⟨Nq, hNq⟩ := quickFncRu_slice_eq_div 0 m R hR
  rw [Nat.zero_add] at hNq
  obtain ⟨H, hH, hreg⟩ :=
    quickFncRu_planar_aux hm R Nq hNq (slice_htFreeEnergy_reciprocal_right hm R hR)
  exact ⟨H, hH, hreg, fun H' h' ↦ quickFncRu_H_unique hH h'⟩

/-- **RU2 for the slices (unconditional).** For `j, k ≥ 1` and `n = j + k`, the quotient
`H_{jk}(w) = R_{j,k}(q)/s(q)` has the partial-fraction form `H_{jk} = P(w) + N(w)/D_n(w)` with
`deg P ≤ n - 1` and `deg N < deg D_n` (so `N = 0` when `D_n = 1`), and `P`, `N` are unique. -/
theorem quickFncRu_slice_RU2 {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ P N : ℚ[X], P.natDegree ≤ j + k - 1 ∧ N.degree < (quickFncRu_D (j + k)).degree ∧
      R = quickFncRu_s * quickFncRu_wSub (algebraMap ℚ[X] (RatFunc ℚ) P +
        algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D (j + k))) ∧
      ∀ P' N' : ℚ[X], N'.degree < (quickFncRu_D (j + k)).degree →
        R = quickFncRu_s * quickFncRu_wSub (algebraMap ℚ[X] (RatFunc ℚ) P' +
          algebraMap ℚ[X] (RatFunc ℚ) N' / algebraMap ℚ[X] (RatFunc ℚ) (quickFncRu_D (j + k))) →
        P' = P ∧ N' = N := by
  obtain ⟨Nq, hNq⟩ := quickFncRu_slice_eq_div j k R hR
  have hinv : inversionRat R = -R := by
    rw [inversionRat_apply]
    exact slice_htFreeEnergy_reciprocal hj hk R hR
  obtain ⟨A, hAdeg, hA⟩ := quickFncRu_exists_H (by omega) hNq hinv
  obtain ⟨hpf, hPdeg, hNdeg, huniq⟩ := quickFncRu_partialFraction A (j + k)
  refine ⟨A /ₘ quickFncRu_D (j + k), A %ₘ quickFncRu_D (j + k), ?_, hNdeg, ?_, ?_⟩
  · rw [hPdeg]
    omega
  · rw [← hpf]
    exact hA
  · intro P' N' hN' h'
    exact huniq P' N' hN' (quickFncRu_H_unique h' hA)

end

end Ising3D
