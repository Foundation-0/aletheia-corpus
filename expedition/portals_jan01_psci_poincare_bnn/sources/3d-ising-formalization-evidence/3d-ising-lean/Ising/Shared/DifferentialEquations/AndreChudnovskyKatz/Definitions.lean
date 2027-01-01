import Ising.Shared.Arithmetic.Integrality.DescentRat

/-!
# Interface definitions for the André–Chudnovsky–Katz theorem over `ℚ`

Shared vocabulary for the proof that the minimal differential operator of a G-series over `ℚ`
has only regular singular points with rational exponents:

* `ackAnnihilates`, `ackOrd`, `AckMinimalAnnihilator` — annihilators of a power series in the
  library's format `ℕ →₀ ℚ[X]` (as produced by `exists_rat_annihilator`);
* `AckGSeries` — geometric bounds on the coefficients and on their common denominators;
* `ackRemU`, `AckGalochkin` — the integer remainder polynomials `u_{m,i}` of `∂^m` modulo the
  operator, and Galochkin's denominator condition on `u_{m,i} / m!` (the interface between
  Chudnovsky's theorem and the arithmetic of the reductions modulo primes);
* `ackOrdAt`, `AckRegularSingularAt`, `ackIndicialPoly` — Fuchs' criterion and the indicial
  polynomial at a complex point.
-/

open Polynomial

namespace Ising3D

/-- The operator `q = Σ q_i ∂^i` (library format) annihilates the power series `P`. -/
def ackAnnihilates (q : ℕ →₀ ℚ[X]) (P : PowerSeries ℚ) : Prop :=
  (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0

/-- The order of an operator in library format (`0` for the zero operator). -/
def ackOrd (q : ℕ →₀ ℚ[X]) : ℕ := q.support.sup id

/-- `q` is a nonzero annihilator of `P` of minimal order. -/
def AckMinimalAnnihilator (q : ℕ →₀ ℚ[X]) (P : PowerSeries ℚ) : Prop :=
  q ≠ 0 ∧ ackAnnihilates q P ∧
    ∀ q' : ℕ →₀ ℚ[X], q' ≠ 0 → ackAnnihilates q' P → ackOrd q ≤ ackOrd q'

/-- A G-series over `ℚ`: the coefficients are bounded by `C ^ (n + 1)`, and the first `n + 1`
coefficients have a common denominator at most `C ^ (n + 1)`. -/
def AckGSeries (P : PowerSeries ℚ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, |((PowerSeries.coeff n P : ℚ) : ℝ)| ≤ C ^ (n + 1) ∧
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ C ^ (n + 1) ∧
      ∀ k ≤ n, ∃ z : ℤ, (D : ℚ) * PowerSeries.coeff k P = z

/-- `ackRemU c n m i = T ^ m * r_{m,i}` with `T = c n`, where
`∂ ^ m ≡ Σ_{i < n} r_{m,i} ∂ ^ i` modulo `L = Σ_{i ≤ n} c i ∂ ^ i`; defined over any commutative
ring by the polynomial recursion
`u_{m+1,i} = T u_{m,i}' - m T' u_{m,i} + T u_{m,i-1} - c_i u_{m,n-1}`. -/
noncomputable def ackRemU {R : Type*} [CommRing R] (c : ℕ → R[X]) (n : ℕ) : ℕ → ℕ → R[X]
  | 0, i => if i = 0 then 1 else 0
  | m + 1, i =>
      c n * derivative (ackRemU c n m i) - (m : R[X]) * derivative (c n) * ackRemU c n m i
        + (if i = 0 then 0 else c n * ackRemU c n m (i - 1)) - c i * ackRemU c n m (n - 1)

/-- Galochkin's condition for the operator `Σ_{i ≤ n} c i ∂ ^ i` over `ℤ[X]`: for every `s`
there is a positive integer `D ≤ C ^ (s + 1)` such that `D * u_{m,i} / m!` has integer
coefficients for all `m ≤ s` and `i < n`. -/
def AckGalochkin (c : ℕ → ℤ[X]) (n : ℕ) : Prop :=
  ∃ C : ℝ, ∀ s : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ C ^ (s + 1) ∧
    ∀ m ≤ s, ∀ i < n, ∀ j : ℕ, ((m.factorial : ℕ) : ℤ) ∣ (D : ℤ) * (ackRemU c n m i).coeff j

/-- The order of vanishing of a rational polynomial at a complex point. -/
noncomputable def ackOrdAt (c : ℚ[X]) (a : ℂ) : ℕ :=
  (c.map (algebraMap ℚ ℂ)).rootMultiplicity a

/-- Fuchs' criterion at `a` for an operator in library format:
`ord_a c_i - i ≥ ord_a c_n - n` for every nonzero coefficient `c_i` (`n` the order). -/
def AckRegularSingularAt (q : ℕ →₀ ℚ[X]) (a : ℂ) : Prop :=
  ∀ i ∈ q.support, (ackOrdAt (q (ackOrd q)) a : ℤ) - ackOrd q ≤ (ackOrdAt (q i) a : ℤ) - i

/-- The indicial polynomial at `a` of an operator in library format: with `n` the order and
`e = ord_a c_n`, it is `Σ_i c_i^{[e - n + i]}(a) · x (x - 1) ⋯ (x - i + 1)`, where `c^{[j]}` is
the `j`-th Hasse derivative and the terms with `e + i < n` are dropped. -/
noncomputable def ackIndicialPoly (q : ℕ →₀ ℚ[X]) (a : ℂ) : ℂ[X] :=
  ∑ i ∈ q.support,
    if ackOrd q ≤ ackOrdAt (q (ackOrd q)) a + i then
      C (((hasseDeriv (ackOrdAt (q (ackOrd q)) a + i - ackOrd q) (q i)).map
          (algebraMap ℚ ℂ)).eval a) * descPochhammer ℂ i
    else 0

end Ising3D
