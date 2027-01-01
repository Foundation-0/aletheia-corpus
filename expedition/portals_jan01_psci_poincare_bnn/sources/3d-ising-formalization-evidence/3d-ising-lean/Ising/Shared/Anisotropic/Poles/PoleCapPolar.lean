import Ising.Shared.Analysis.PowerSeries.RegAt

/-!
# Pole orders at a root of unity: the filtration `polarAt`

For a primitive `r`-th root of unity `ζ`, the function `1 - q^r` has a simple zero at `ζ`, so
"`f` has a pole of order at most `k` at `ζ`" is expressed as `(1 - q^r)^k * f ∈ regAt ζ`.

* `polarAt ζ r k` is the additive subgroup of these functions: an increasing filtration of
  `ℚ(q)` with `polarAt ζ r 0 = regAt ζ` and `polarAt k * polarAt l ⊆ polarAt (k + l)`. Dividing
  by `1 - q^m` does not change the order when `r ∤ m` and raises it by one when `m = r j`,
  `j > 0`; multiplying by `1 - q^m`, `r ∣ m`, lowers it by one.
* `polarAt_rootMultiplicity_le`: for `f ∈ polarAt ζ r k` the multiplicity of `ζ` as a root of
  the reduced denominator of `f` is at most `k`.
* `poleCapBd ζ r φ f`: the coefficient of every monomial of degree `n` of the series `f` lies in
  `polarAt ζ r (φ n)`. Products add the bounds (`poleCapBd_mul`), a series can be divided by a
  series with constant coefficient `1` (`coeff_mem_polarAt_of_mul_eq`), and the bounds
  `n ↦ n - t` are stable under the formal logarithm (`poleCapBd_log`).
-/

open scoped Polynomial

namespace Ising3D

/-- The rational functions `f` in `q` with `(1 - q^r)^k * f` regular at `z`: for a primitive
`r`-th root of unity `z` these are the functions with a pole of order at most `k` at `z`. -/
noncomputable def polarAt (z : ℂ) (r k : ℕ) : AddSubgroup (RatFunc ℚ) where
  carrier := {f | (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * f ∈ regAt z}
  add_mem' := by
    intro f g hf hg
    change (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * (f + g) ∈ regAt z
    rw [mul_add]
    exact Subring.add_mem _ hf hg
  zero_mem' := by
    change (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * 0 ∈ regAt z
    rw [mul_zero]
    exact Subring.zero_mem _
  neg_mem' := by
    intro f hf
    change (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * (-f) ∈ regAt z
    rw [mul_neg]
    exact Subring.neg_mem _ hf

section Polar

variable {z : ℂ} {r k l : ℕ} {f g : RatFunc ℚ}

/-- Membership in `polarAt z r k`. -/
theorem mem_polarAt_iff :
    f ∈ polarAt z r k ↔ (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * f ∈ regAt z :=
  Iff.rfl

/-- Order `0` is regularity. -/
theorem mem_polarAt_zero_iff : f ∈ polarAt z r 0 ↔ f ∈ regAt z := by
  rw [mem_polarAt_iff, pow_zero, one_mul]

/-- The filtration is increasing. -/
theorem polarAt_mono (hkl : k ≤ l) (hf : f ∈ polarAt z r k) : f ∈ polarAt z r l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [mem_polarAt_iff, pow_add, mul_right_comm]
  exact Subring.mul_mem _ hf (Subring.pow_mem _ (one_sub_X_pow_mem_regAt z r) m)

/-- Regular functions have pole order at most `k` for every `k`. -/
theorem mem_polarAt_of_mem_regAt (hf : f ∈ regAt z) (k : ℕ) : f ∈ polarAt z r k :=
  polarAt_mono (Nat.zero_le k) (mem_polarAt_zero_iff.mpr hf)

/-- Pole orders add under multiplication. -/
theorem mul_mem_polarAt (hf : f ∈ polarAt z r k) (hg : g ∈ polarAt z r l) :
    f * g ∈ polarAt z r (k + l) := by
  rw [mem_polarAt_iff, pow_add, mul_mul_mul_comm]
  exact Subring.mul_mem _ hf hg

/-- Pole orders add under multiplication (with a bound for the sum). -/
theorem mul_mem_polarAt_of_le {m : ℕ} (hf : f ∈ polarAt z r k) (hg : g ∈ polarAt z r l)
    (h : k + l ≤ m) : f * g ∈ polarAt z r m :=
  polarAt_mono h (mul_mem_polarAt hf hg)

/-- Multiplying by a regular function does not raise the pole order. -/
theorem regAt_mul_mem_polarAt {c : RatFunc ℚ} (hc : c ∈ regAt z) (hf : f ∈ polarAt z r k) :
    c * f ∈ polarAt z r k := by
  rw [mem_polarAt_iff, mul_left_comm]
  exact Subring.mul_mem _ hc hf

/-- Integer multiples do not raise the pole order. -/
theorem intCast_mul_mem_polarAt (c : ℤ) (hf : f ∈ polarAt z r k) :
    (c : RatFunc ℚ) * f ∈ polarAt z r k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hf c

/-- At a primitive `r`-th root of unity, dividing by the unit `1 - q^m`, `r ∤ m`, does not
change the pole order. -/
theorem mem_polarAt_of_one_sub_X_pow_mul (hz : IsPrimitiveRoot z r) {m : ℕ} (hm : ¬ r ∣ m)
    (h : (1 - (RatFunc.X : RatFunc ℚ) ^ m) * f ∈ polarAt z r k) : f ∈ polarAt z r k := by
  rw [mem_polarAt_iff, mul_left_comm] at h
  exact mem_regAt_of_one_sub_X_pow_mul_mem hz hm h

/-- At a primitive `r`-th root of unity, dividing by `1 - q^(r j)`, `j > 0`, raises the pole
order by at most one. -/
theorem mem_polarAt_succ_of_one_sub_X_pow_mul (hz : IsPrimitiveRoot z r) {j : ℕ} (hj : 0 < j)
    (h : (1 - (RatFunc.X : RatFunc ℚ) ^ (r * j)) * f ∈ polarAt z r k) :
    f ∈ polarAt z r (k + 1) := by
  rw [mem_polarAt_iff, mul_left_comm] at h
  have h' := one_sub_X_pow_mul_mem_regAt_of_mul hz hj h
  rwa [mem_polarAt_iff, pow_succ', mul_assoc]

/-- Multiplying by `1 - q^m`, `r ∣ m`, lowers the pole order by one. -/
theorem one_sub_X_pow_mul_mem_polarAt {m : ℕ} (hm : r ∣ m) (hf : f ∈ polarAt z r (k + 1)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ m) * f ∈ polarAt z r k := by
  obtain ⟨j, rfl⟩ := hm
  have hgeom : (1 - (RatFunc.X : RatFunc ℚ) ^ (r * j)) =
      (1 - RatFunc.X ^ r) * ∑ i ∈ Finset.range j, ((RatFunc.X : RatFunc ℚ) ^ r) ^ i := by
    rw [mul_neg_geom_sum, ← pow_mul]
  have he : (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * ((1 - RatFunc.X ^ (r * j)) * f) =
      (∑ i ∈ Finset.range j, ((RatFunc.X : RatFunc ℚ) ^ r) ^ i) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (k + 1) * f) := by
    rw [hgeom, pow_succ]
    ring
  rw [mem_polarAt_iff, he]
  exact Subring.mul_mem _ (Subring.sum_mem _ fun i _ ↦
    Subring.pow_mem _ (Subring.pow_mem _ (X_mem_regAt z) r) i) hf

/-- Finite sums of functions with pole order at most `k` (the "combination" lemma, in the
explicit form `(1 - q^r)^k * Σ_i f_i ∈ regAt z`). -/
theorem one_sub_X_pow_pow_mul_sum_mem_regAt {ι : Type*} (s : Finset ι) (F : ι → RatFunc ℚ)
    (h : ∀ i ∈ s, (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * F i ∈ regAt z) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * ∑ i ∈ s, F i ∈ regAt z :=
  mem_polarAt_iff.mp (sum_mem fun i hi ↦ mem_polarAt_iff.mpr (h i hi))

/-- Finite integer combinations of functions with pole order at most `k`. -/
theorem one_sub_X_pow_pow_mul_int_sum_mem_regAt {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (F : ι → RatFunc ℚ) (h : ∀ i ∈ s, (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * F i ∈ regAt z) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * ∑ i ∈ s, (c i : RatFunc ℚ) * F i ∈ regAt z :=
  mem_polarAt_iff.mp (sum_mem fun i hi ↦
    intCast_mul_mem_polarAt (c i) (mem_polarAt_iff.mpr (h i hi)))

end Polar

/-! ### From regularity after multiplication to the multiplicity of the pole -/

/-- `ζ` is a simple root of `1 - X^r` (`0 < r`). -/
theorem rootMultiplicity_one_sub_X_pow_le_one {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) : (1 - Polynomial.X ^ r : ℂ[X]).rootMultiplicity ζ ≤ 1 := by
  have hP0 : (1 - Polynomial.X ^ r : ℂ[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp [hr.ne'] at h0
  by_contra hc
  have h2 := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).mp (not_le.mp hc)).2
  simp only [Polynomial.IsRoot.def, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X_pow, zero_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, neg_eq_zero, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hr.ne' (by exact_mod_cast h2)
  · exact hζ.ne_zero hr.ne' (pow_eq_zero_iff (n := r - 1) (by
      rintro h0
      exact absurd h2 (by rw [h0, pow_zero]; exact one_ne_zero)) |>.mp h2)

/-- **Pole order from regularity after multiplication by a power of `1 - q^r`.** If `ζ` is a
primitive `r`-th root of unity (`0 < r`) and `(1 - q^r)^k * R` is regular at `ζ`, then `ζ` is a
root of multiplicity at most `k` of the reduced denominator of `R`. -/
theorem polarAt_rootMultiplicity_le {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    {k : ℕ} {R : RatFunc ℚ} (h : (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * R ∈ regAt ζ) :
    (R.denom.map (algebraMap ℚ ℂ)).rootMultiplicity ζ ≤ k := by
  classical
  by_cases hD : (R.denom.map (algebraMap ℚ ℂ)).IsRoot ζ
  swap
  · rw [Polynomial.rootMultiplicity_eq_zero hD]
    exact Nat.zero_le k
  have hDζ : Polynomial.aeval ζ R.denom = 0 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hD
  -- the numerator does not vanish at `ζ`
  have hNζ : Polynomial.aeval ζ R.num ≠ 0 := by
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom R
    intro hN
    have h1 := congrArg (Polynomial.aeval ζ) hab
    rw [map_add, map_mul, map_mul, hN, hDζ, mul_zero, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  set g : RatFunc ℚ := (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * R with hg
  have hgd : Polynomial.aeval ζ g.denom ≠ 0 := mem_regAt_iff.mp h
  -- the polynomial identity `(1 - X^r)^k * num R * denom g = num g * denom R`
  have hid : (1 - Polynomial.X ^ r : ℚ[X]) ^ k * R.num * g.denom = g.num * R.denom := by
    apply RatFunc.algebraMap_injective ℚ
    have hD0 : algebraMap ℚ[X] (RatFunc ℚ) R.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero R.denom_ne_zero
    have hgD0 : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero g.denom_ne_zero
    have key : (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k *
        (algebraMap ℚ[X] (RatFunc ℚ) R.num / algebraMap ℚ[X] (RatFunc ℚ) R.denom) =
        algebraMap ℚ[X] (RatFunc ℚ) g.num / algebraMap ℚ[X] (RatFunc ℚ) g.denom := by
      rw [RatFunc.num_div_denom, RatFunc.num_div_denom]
    rw [mul_div_assoc', div_eq_div_iff hD0 hgD0] at key
    simpa only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X] using key
  have hid' := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hid
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X] at hid'
  have hN0 : R.num.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h0
    apply hNζ
    rw [← Polynomial.eval_map_algebraMap, h0, Polynomial.eval_zero]
  have hgd0 : g.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h0
    apply hgd
    rw [← Polynomial.eval_map_algebraMap, h0, Polynomial.eval_zero]
  have hP0 : (1 - Polynomial.X ^ r : ℂ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp [hr.ne'] at h1
  have hL0 : (1 - Polynomial.X ^ r : ℂ[X]) ^ k * R.num.map (algebraMap ℚ ℂ) *
      g.denom.map (algebraMap ℚ ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k hP0) hN0) hgd0
  have hR0 : g.num.map (algebraMap ℚ ℂ) * R.denom.map (algebraMap ℚ ℂ) ≠ 0 := hid' ▸ hL0
  have hmult := congrArg (Polynomial.rootMultiplicity ζ) hid'
  rw [Polynomial.rootMultiplicity_mul hL0,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hP0) hN0),
    Polynomial.rootMultiplicity_mul hR0,
    Polynomial.rootMultiplicity_eq_zero (p := R.num.map (algebraMap ℚ ℂ))
      (by rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]),
    Polynomial.rootMultiplicity_eq_zero (p := g.denom.map (algebraMap ℚ ℂ))
      (by rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]),
    ← Polynomial.count_roots, Polynomial.roots_pow, Multiset.count_nsmul,
    Polynomial.count_roots] at hmult
  have h1 := rootMultiplicity_one_sub_X_pow_le_one hζ hr
  have h2 : k * (1 - Polynomial.X ^ r : ℂ[X]).rootMultiplicity ζ ≤ k * 1 :=
    Nat.mul_le_mul_left k h1
  omega

/-! ### Series whose coefficients have pole orders bounded in terms of the degree -/

section Series

variable {σ : Type*} {z : ℂ} {r : ℕ}

/-- The coefficient of every monomial of degree `n` of the series `f` has pole order at most
`φ n` at `z`, in the sense of `polarAt`. -/
def poleCapBd (z : ℂ) (r : ℕ) (φ : ℕ → ℕ) (f : MvPowerSeries σ (RatFunc ℚ)) : Prop :=
  ∀ μ : σ →₀ ℕ, MvPowerSeries.coeff μ f ∈ polarAt z r (φ μ.degree)

/-- A larger bound function gives a weaker statement. -/
theorem poleCapBd_mono {φ ψ : ℕ → ℕ} {f : MvPowerSeries σ (RatFunc ℚ)} (h : ∀ n, φ n ≤ ψ n)
    (hf : poleCapBd z r φ f) : poleCapBd z r ψ f :=
  fun μ ↦ polarAt_mono (h _) (hf μ)

/-- Sums of series with pole orders bounded by `φ`. -/
theorem poleCapBd_add {φ : ℕ → ℕ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf : poleCapBd z r φ f) (hg : poleCapBd z r φ g) : poleCapBd z r φ (f + g) := by
  intro μ
  rw [map_add]
  exact add_mem (hf μ) (hg μ)

/-- Differences of series with pole orders bounded by `φ`. -/
theorem poleCapBd_sub {φ : ℕ → ℕ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf : poleCapBd z r φ f) (hg : poleCapBd z r φ g) : poleCapBd z r φ (f - g) := by
  intro μ
  rw [map_sub]
  exact sub_mem (hf μ) (hg μ)

/-- Finite sums of series with pole orders bounded by `φ`. -/
theorem poleCapBd_sum {φ : ℕ → ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries σ (RatFunc ℚ)) (hF : ∀ i ∈ s, poleCapBd z r φ (F i)) :
    poleCapBd z r φ (∑ i ∈ s, F i) := by
  intro μ
  rw [map_sum]
  exact sum_mem fun i hi ↦ hF i hi μ

/-- A series with coefficients regular at `z` satisfies every bound. -/
theorem poleCapBd_of_seriesRegAt {f : MvPowerSeries σ (RatFunc ℚ)} (hf : seriesRegAt z f)
    (φ : ℕ → ℕ) : poleCapBd z r φ f :=
  fun μ ↦ mem_polarAt_of_mem_regAt (hf μ) _

/-- The constant series of a regular function satisfies every bound. -/
theorem poleCapBd_C {c : RatFunc ℚ} (hc : c ∈ regAt z) (φ : ℕ → ℕ) :
    poleCapBd z r φ (MvPowerSeries.C c : MvPowerSeries σ (RatFunc ℚ)) :=
  poleCapBd_of_seriesRegAt (fun μ ↦ seriesRegBelow_C (μ.degree + 1) hc μ (Nat.lt_succ_self _)) φ

/-- The series `1` satisfies every bound. -/
theorem poleCapBd_one (φ : ℕ → ℕ) :
    poleCapBd z r φ (1 : MvPowerSeries σ (RatFunc ℚ)) :=
  poleCapBd_C (Subring.one_mem _) φ

/-- Products: if the coefficients of `f` and `g` of degree `x`, `y` have pole orders at most
`φ x`, `ψ y`, and `φ x + ψ y ≤ χ (x + y)`, the coefficients of `f * g` of degree `n` have pole
order at most `χ n`. -/
theorem poleCapBd_mul {φ ψ χ : ℕ → ℕ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf : poleCapBd z r φ f) (hg : poleCapBd z r ψ g) (h : ∀ x y, φ x + ψ y ≤ χ (x + y)) :
    poleCapBd z r χ (f * g) := by
  classical
  intro μ
  rw [MvPowerSeries.coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  exact mul_mem_polarAt_of_le (hf p.1) (hg p.2) (hdeg ▸ h _ _)

/-- Dividing by a series with constant coefficient `1`: if `g * f = h`, `f(0) = 1`, the
coefficients of `g` of degree `x < |μ|` have pole order at most `φ x`, those of `f` of degree
`y` at most `ψ y`, the coefficient `[w^μ] h` at most `k`, and `φ x + ψ y ≤ k` whenever
`x + y = |μ|`, `x < |μ|`, then `[w^μ] g` has pole order at most `k`. -/
theorem coeff_mem_polarAt_of_mul_eq {g f h : MvPowerSeries σ (RatFunc ℚ)} (hgf : g * f = h)
    (hf0 : MvPowerSeries.constantCoeff f = 1) (μ : σ →₀ ℕ) {k : ℕ} {φ ψ : ℕ → ℕ}
    (hg : ∀ α : σ →₀ ℕ, α.degree < μ.degree →
      MvPowerSeries.coeff α g ∈ polarAt z r (φ α.degree))
    (hf : poleCapBd z r ψ f) (hh : MvPowerSeries.coeff μ h ∈ polarAt z r k)
    (hk : ∀ x y, x + y = μ.degree → x < μ.degree → φ x + ψ y ≤ k) :
    MvPowerSeries.coeff μ g ∈ polarAt z r k := by
  classical
  have hmem : (μ, 0) ∈ Finset.HasAntidiagonal.antidiagonal μ := by simp
  have hc := congrArg (MvPowerSeries.coeff μ) hgf
  rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem] at hc
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_one] at hc
  rw [eq_sub_of_add_eq hc]
  refine sub_mem hh (sum_mem fun p hp ↦ ?_)
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  have h2 : p.2.degree ≠ 0 := fun h0 ↦ by
    have h2 : p.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp h0
    exact hne (Prod.ext (by rw [← hp, h2, add_zero]) h2)
  exact mul_mem_polarAt_of_le (hg p.1 (by omega)) (hf p.2) (hk _ _ hdeg (by omega))

/-- The bounds `n ↦ n - t` are stable under powers. -/
theorem poleCapBd_pow {t : ℕ} {f : MvPowerSeries σ (RatFunc ℚ)}
    (hf : poleCapBd z r (fun n ↦ n - t) f) (n : ℕ) : poleCapBd z r (fun n ↦ n - t) (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact poleCapBd_one _
  | succ n ih =>
    rw [pow_succ]
    exact poleCapBd_mul ih hf fun x y ↦ by omega

/-- The bounds `n ↦ n - t` are stable under the formal logarithm: if `f = 1 + O(w)` and the
coefficients of `f` of degree `n` have pole order at most `n - t`, the same holds for
`log f`. -/
theorem poleCapBd_log {t : ℕ} {f : MvPowerSeries σ (RatFunc ℚ)}
    (hf0 : MvPowerSeries.constantCoeff f = 1) (hf : poleCapBd z r (fun n ↦ n - t) f) :
    poleCapBd z r (fun n ↦ n - t) ((PowerSeries.log ℚ).subst (f - 1)) := by
  have hY0 : MvPowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, hf0, map_one, sub_self]
  have hY : poleCapBd z r (fun n ↦ n - t) (f - 1) := poleCapBd_sub hf (poleCapBd_one _)
  intro μ
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY0),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (μ.degree + 1)) ?_]
  · simp only [Algebra.smul_def]
    exact sum_mem fun n _ ↦
      regAt_mul_mem_polarAt (algebraMap_rat_mem_regAt z _) (poleCapBd_pow hY n μ)
  · intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hd'
    apply hd
    dsimp only
    rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : μ.degree < d))
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hY0)

end Series

end Ising3D
