import Ising.Shared.LowTemperature.DifferentialEquations.Bound

/-!
# The linear degree bound: the degree count with lengths

Let `φ : ℕ → ℕ`. A two-variable series `F(q, u)` is `(φ, N, k, R)`-bounded
(`genDeg_Bd φ N k R F`) if every monomial `q^a u^m` of `F` has `a ≤ R + Σ_j φ(l_j)` for some list
`l` of length at most `k` with entries `l_j < N` and `Σ_j l_j ≤ m`. This class contains the
polynomials in `q, u` of `q`-degree at most `R` (with `l = []`, `k = 0`) and the jets `δ^i H_N` of
the truncation `H_N = Σ_{n < N} b_n uⁿ` of a series with `deg_q b_n ≤ φ(n)` for `n < N` (with
`k = 1`, `R = 0`, `l = [n]`), and it is closed under sums and products (add the lengths and the
constants, concatenate the lists). Hence `P(δ⁰ H_N, δ¹ H_N, …)` is `(φ, N, T, B)`-bounded when
`P` has total degree `T` in the jet variables and coefficients of `q`-degree at most `B`
(`genDeg_Bd_aeval`).

This is `isoFldD_Bd` of `IsoFldDiffBound` with natural values and a record of the list length;
the lengths are needed because the layer `b_0` may be a non-constant polynomial in `q`.

Arithmetic (`genDeg_sum_sub_le`): if the entries of `l` are `< N` and `Σ_j l_j ≤ N + h`, then
`Σ_j (l_j - (h + 1)) ≤ N - 1 - (h + 1)` (truncated subtraction): at most one entry exceeds
`h + 1`, or two do and then the sum is at most `Σ_j l_j - 2(h + 1)`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- `F(q, u)` is `(φ, N, k, R)`-bounded: for every monomial `q^a u^m` of `F` there is a list `l`
of length at most `k` with entries `l_j < N`, `Σ_j l_j ≤ m` and `a ≤ R + Σ_j φ(l_j)`. -/
def genDeg_Bd (φ : ℕ → ℕ) (N k R : ℕ) (F : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ a m : ℕ, PowerSeries.coeff a (uLayer m F) ≠ 0 →
    ∃ l : List ℕ, (∀ x ∈ l, x < N) ∧ l.sum ≤ m ∧ l.length ≤ k ∧ a ≤ R + (l.map φ).sum

/-- The zero series is bounded. -/
theorem genDeg_Bd_zero (φ : ℕ → ℕ) (N k R : ℕ) : genDeg_Bd φ N k R 0 := by
  intro a m h
  simp at h

/-- Boundedness is monotone in the length bound `k` and the constant `R`. -/
theorem genDeg_Bd_mono {φ : ℕ → ℕ} {N k k' R R' : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hk : k ≤ k') (hR : R ≤ R') (hF : genDeg_Bd φ N k R F) : genDeg_Bd φ N k' R' F := by
  intro a m h
  obtain ⟨l, hl, hs, hlen, ha⟩ := hF a m h
  exact ⟨l, hl, hs, by omega, by omega⟩

/-- Bounded series are closed under addition. -/
theorem genDeg_Bd_add {φ : ℕ → ℕ} {N k R : ℕ} {F F' : MvPowerSeries (Fin 2) ℂ}
    (hF : genDeg_Bd φ N k R F) (hF' : genDeg_Bd φ N k R F') : genDeg_Bd φ N k R (F + F') := by
  intro a m h
  rw [map_add, map_add] at h
  by_cases h1 : PowerSeries.coeff a (uLayer m F) = 0
  · rw [h1, zero_add] at h
    exact hF' a m h
  · exact hF a m h1

/-- Bounded series are closed under finite sums. -/
theorem genDeg_Bd_sum {ι : Type*} (s : Finset ι) {φ : ℕ → ℕ} {N k R : ℕ}
    (F : ι → MvPowerSeries (Fin 2) ℂ) (hF : ∀ i ∈ s, genDeg_Bd φ N k R (F i)) :
    genDeg_Bd φ N k R (∑ i ∈ s, F i) :=
  Finset.sum_induction F (genDeg_Bd φ N k R) (fun _ _ ↦ genDeg_Bd_add) (genDeg_Bd_zero φ N k R)
    hF

/-- Products of bounded series are bounded, with the lengths and the constants added:
concatenate the lists. -/
theorem genDeg_Bd_mul {φ : ℕ → ℕ} {N k k' R R' : ℕ} {F F' : MvPowerSeries (Fin 2) ℂ}
    (hF : genDeg_Bd φ N k R F) (hF' : genDeg_Bd φ N k' R' F') :
    genDeg_Bd φ N (k + k') (R + R') (F * F') := by
  intro a m h
  rw [uLayer_mul, map_sum] at h
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [PowerSeries.coeff_mul] at hp0
  obtain ⟨e, he, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp he
  obtain ⟨l₁, hl₁, hs₁, hk₁, ha₁⟩ := hF e.1 p.1 (left_ne_zero_of_mul he0)
  obtain ⟨l₂, hl₂, hs₂, hk₂, ha₂⟩ := hF' e.2 p.2 (right_ne_zero_of_mul he0)
  refine ⟨l₁ ++ l₂, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hl₁ x hx
    · exact hl₂ x hx
  · rw [List.sum_append]
    omega
  · rw [List.length_append]
    omega
  · rw [List.map_append, List.sum_append]
    omega

/-- The constant series `1` is `(φ, N, 0, 0)`-bounded. -/
theorem genDeg_Bd_one (φ : ℕ → ℕ) (N : ℕ) : genDeg_Bd φ N 0 0 1 := by
  intro a m h
  refine ⟨[], by simp, by simp, by simp, ?_⟩
  rw [lowTD_coeff_uLayer, MvPowerSeries.coeff_one] at h
  split_ifs at h with h0
  · have := DFunLike.congr_fun h0 0
    simp [lowT_mono] at this
    simp [this]
  · exact absurd rfl h

/-- Powers: if `F` is `(φ, N, k, 0)`-bounded, then `F^j` is `(φ, N, j k, 0)`-bounded. -/
theorem genDeg_Bd_pow {φ : ℕ → ℕ} {N k : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hF : genDeg_Bd φ N k 0 F) (j : ℕ) : genDeg_Bd φ N (j * k) 0 (F ^ j) := by
  induction j with
  | zero => simpa using genDeg_Bd_one φ N
  | succ j ih =>
    have h := genDeg_Bd_mul ih hF
    rw [← pow_succ, add_zero, ← Nat.succ_mul] at h
    exact h

/-- Finite products: if each `F_i` is `(φ, N, k_i, 0)`-bounded, then `∏_{i ∈ s} F_i` is
`(φ, N, Σ_{i ∈ s} k_i, 0)`-bounded. -/
theorem genDeg_Bd_prod {ι : Type*} (s : Finset ι) {φ : ℕ → ℕ} {N : ℕ} (k : ι → ℕ)
    (F : ι → MvPowerSeries (Fin 2) ℂ) (hF : ∀ i ∈ s, genDeg_Bd φ N (k i) 0 (F i)) :
    genDeg_Bd φ N (∑ i ∈ s, k i) 0 (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using genDeg_Bd_one φ N
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := genDeg_Bd_mul (hF j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at h
    exact h

/-- A polynomial in `q, u` of `q`-degree at most `B` is `(φ, N, 0, B)`-bounded. -/
theorem genDeg_Bd_algebraMap (φ : ℕ → ℕ) (N B : ℕ) (c : MvPolynomial (Fin 2) ℂ)
    (hc : ∀ e ∈ c.support, e 0 ≤ B) :
    genDeg_Bd φ N 0 B (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ) c) := by
  intro a m h
  refine ⟨[], by simp, by simp, by simp, ?_⟩
  rw [lowTD_coeff_uLayer, MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
    MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coeff_coe] at h
  have := hc _ (MvPolynomial.mem_support_iff.mpr h)
  simp only [lowT_mono, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
  simp only [List.map_nil, List.sum_nil, add_zero]
  have h10 : (Finsupp.single (1 : Fin 2) m) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  omega

/-- Evaluating a polynomial of total degree `T` with coefficients of `q`-degree at most `B` at
`(φ, N, 1, 0)`-bounded series gives a `(φ, N, T, B)`-bounded series. -/
theorem genDeg_Bd_aeval {φ : ℕ → ℕ} {N B : ℕ} (x : ℕ → MvPowerSeries (Fin 2) ℂ)
    (hx : ∀ i, genDeg_Bd φ N 1 0 (x i)) (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ))
    (hQ : lowTD_CoeffBd B Q) : genDeg_Bd φ N Q.totalDegree B (MvPolynomial.aeval x Q) := by
  have hQs : MvPolynomial.aeval x Q =
      ∑ v ∈ Q.support, MvPolynomial.aeval x (MvPolynomial.monomial v (Q.coeff v)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
  rw [hQs]
  refine genDeg_Bd_sum _ _ fun v hv ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  have h := genDeg_Bd_mul (genDeg_Bd_algebraMap φ N B (Q.coeff v) (hQ v))
    (genDeg_Bd_prod v.support (fun i ↦ v i * 1) (fun i ↦ x i ^ v i)
      fun i _ ↦ genDeg_Bd_pow (hx i) (v i))
  refine genDeg_Bd_mono ?_ le_rfl h
  have hdeg := MvPolynomial.le_totalDegree hv
  simp only [mul_one, zero_add]
  exact hdeg

/-- The jets `δ^i H_N` of the truncation `H_N = Σ_{n < N} b_n uⁿ` of a series with
`deg_q b_n ≤ φ(n)` for `n < N` are `(φ, N, 1, 0)`-bounded. -/
theorem genDeg_Bd_trunc_jet (G : MvPowerSeries (Fin 2) ℂ) (φ : ℕ → ℕ) (N : ℕ)
    (hφ : ∀ a n : ℕ, n < N → MvPowerSeries.coeff (lowT_mono a n) G ≠ 0 → a ≤ φ n)
    (i : ℕ) : genDeg_Bd φ N 1 0 (mixedJet (uTrunc N G) i 0) := by
  intro a m h
  rw [uLayer_mixedJet, uLayer_uTrunc, lowTD_coeff_natCast_pow_mul] at h
  have h' := right_ne_zero_of_mul h
  by_cases hm : m < N
  · simp only [hm, ↓reduceIte] at h'
    rw [iterDeriv, Function.iterate_zero, id, lowTD_coeff_uLayer] at h'
    have ha := hφ a m hm h'
    exact ⟨[m], by simpa using hm, by simp, by simp, by simpa using ha⟩
  · simp only [hm, ↓reduceIte] at h'
    rw [iterDeriv, Function.iterate_zero, id, map_zero] at h'
    exact absurd rfl h'

/-- A sum of values bounded by `M` over a list is at most the length times `M`. -/
theorem genDeg_sum_map_le (f : ℕ → ℕ) (M : ℕ) (l : List ℕ) (h : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

/-- Sums of an affine function: `Σ_j (A (l_j - μ) + A₀) = A Σ_j (l_j - μ) + |l| A₀`. -/
theorem genDeg_sum_map_affine (A A₀ μ : ℕ) (l : List ℕ) :
    (l.map fun x ↦ A * (x - μ) + A₀).sum = A * (l.map fun x ↦ x - μ).sum + l.length * A₀ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    ring

/-- The three-case invariant behind `genDeg_sum_sub_le`: `S = Σ_j (l_j - μ)` vanishes, or
`S ≤ N - 1 - μ` and `S + μ ≤ Σ_j l_j`, or `S + 2μ ≤ Σ_j l_j`. -/
theorem genDeg_sum_sub_cases (N μ : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < N) :
    (l.map fun x ↦ x - μ).sum = 0 ∨
      ((l.map fun x ↦ x - μ).sum ≤ N - 1 - μ ∧ (l.map fun x ↦ x - μ).sum + μ ≤ l.sum) ∨
      (l.map fun x ↦ x - μ).sum + 2 * μ ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    have ih' := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    omega

/-- **Capped sum.** If the entries of `l` are `< N` and `Σ_j l_j ≤ N + h`, then
`Σ_j (l_j - (h + 1)) ≤ N - 1 - (h + 1)`. -/
theorem genDeg_sum_sub_le (N h : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < N) (hs : l.sum ≤ N + h) :
    (l.map fun x ↦ x - (h + 1)).sum ≤ N - 1 - (h + 1) := by
  have := genDeg_sum_sub_cases N (h + 1) l hl
  omega

end Ising3D
