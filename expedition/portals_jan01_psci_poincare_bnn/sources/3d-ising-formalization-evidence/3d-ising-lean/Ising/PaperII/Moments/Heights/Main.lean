import Ising.PaperII.Moments.Heights.Moment
import Ising.PaperII.Moments.Heights.Product

/-!
# Stage ExAE: entry points (moment polynomials `q_m`, `C_n`, `B_n`, `A_n`)

Leaf of stage ExAE of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"). One entry point per inventory entry of the stage; every
statement is universally quantified and nothing is evaluated.

* J30 (tex 519-524), the variables `y = e^{-4K}`, `d = (1 - y)/4` of (ons:temperature):
  `exAE_main_J30`;
* J33 (tex 534-538), the integer polynomials `q_m`, `deg q_m ≤ 3m`, as the cosine moments of the
  Lee–Yang measure: `exAE_main_J33` (the stabilisation on tori is stage ExAH);
* J35 (tex 551-561), (ons:fold), (ons:moment-power), (ons:moment-poly) for the thermodynamic
  measure, evenness of the central binomial coefficient, `deg C_n ≤ 3n`: `exAE_main_J35`;
* J36 (a), (b) (tex 563-568), Theorem ons:height: `(1 - y)^n ∣ C_n` in `ℤ[y]`,
  `C_n = (1 - y)^n B_n`, `deg B_n ≤ 2n`: `exAE_main_J36`;
* J52 (tex 690-702), the triangular relation (field:product-recursion): `exAE_main_J52`;
* J53 (c), (e) (tex 714-719), Theorem field:global: `A_n ∈ ℤ[y]`, `deg A_n ≤ 2n`,
  `M_n = 2 d^n B_n` and `B_n = Σ_{m ∣ n} m A_m^{n/m}`: `exAE_main_J53`;
* J108 (tex 3948-3953), the integral unit `exp(-Σ B_n s^n / n)` and the successive extraction of
  the factors `1 - A_n s^n`: `exAE_main_J108`.
-/

open Polynomial MeasureTheory

set_option autoImplicit false

namespace Ising3D

/-- **J30** (tex 519-524, (ons:temperature)). The variables of section 3.3: `y = e^{-4K}` and
`d(K) = (1 - y)/4`; for `K ≥ 0`, `0 < y ≤ 1` and `0 ≤ d < 1/4`. (The pressure `ψ₃(K)` is the
library's `isoPressure K`; the agreement of the two constructions of the moment polynomials is
entry J75, stage ExAI.) -/
theorem exAE_main_J30 (K : ℝ) :
    exAE_y K = Real.exp (-4 * K) ∧ exAE_d K = (1 - exAE_y K) / 4 ∧
      (0 ≤ K → 0 < exAE_y K ∧ exAE_y K ≤ 1 ∧ 0 ≤ exAE_d K ∧ exAE_d K < 1 / 4) :=
  ⟨rfl, rfl, fun hK ↦ ⟨exAE_y_pos K, exAE_y_le_one K hK, exAE_d_nonneg K hK, exAE_d_lt K⟩⟩

/-- **J33** (tex 534-538, (ons:power-sums)). For every `m`: `q_m` is an integer polynomial with
`q_m = -m B̃_m` (the coefficient of `μ^m` of the reduced pressure in a field), `deg q_m ≤ 3m`,
`q_m(e^{-4K}) = -m b_m(K)` for every real `K`, and for `m ≥ 1` it is the `m`-th power sum of
the Lee–Yang zeros in the thermodynamic limit: `∫ Re z^m dμ = q_m(y)` for every measure `μ` with
the property of `exists_leeYang_measure`. -/
theorem exAE_main_J33 (m : ℕ) :
    (exAE_q m).map (Int.castRingHom ℚ) = -(m : ℚ) • isoFld_fieldCoeff m ∧
      (exAE_q m).natDegree ≤ 3 * m ∧
      (∀ K : ℝ, aeval (Real.exp (-4 * K)) (exAE_q m) = -(m : ℝ) * mayerCoeff m K) ∧
      ∀ (K : ℝ) (μ : Measure Circle),
        (IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
          ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K) →
        1 ≤ m → ∫ z : Circle, ((z : ℂ) ^ m).re ∂μ = aeval (exAE_y K) (exAE_q m) :=
  ⟨exAE_q_map m, exAE_q_natDegree_le m, exAE_q_eval m,
    fun K μ hμ hm ↦ exAE_q_moment K μ hμ m hm⟩

/-- **J35** (tex 551-561, (ons:fold), (ons:moment-power), (ons:moment-poly)), bulk form. With
the fold `λ = cos²(θ/2) = (1 + Re z)/2` and every measure `μ` with the property of
`exists_leeYang_measure`:
`4^n ∫ λ^n dμ = binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) q_m(y)`; for `n ≥ 1` the central
binomial coefficient is even, the right side is `2 C_n(y)` with `C_n ∈ ℤ[y]`, and
`deg C_n ≤ 3n`. -/
theorem exAE_main_J35 (n : ℕ) :
    (∀ (K : ℝ) (μ : Measure Circle),
      (IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
        ∀ k : ℕ, 1 ≤ k → ∫ z : Circle, ((z : ℂ) ^ k).re ∂μ = -(k : ℝ) * mayerCoeff k K) →
      (4 : ℝ) ^ n * ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ =
        (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
          (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m)) ∧
      (1 ≤ n → 2 ∣ Nat.centralBinom n) ∧
      (1 ≤ n → 2 * exAE_C n = Polynomial.C ((Nat.centralBinom n : ℕ) : ℤ) +
        2 * ∑ m ∈ Finset.Icc 1 n,
          Polynomial.C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) * exAE_q m) ∧
      (exAE_C n).natDegree ≤ 3 * n :=
  ⟨fun K μ hμ ↦ exAE_moment_power K μ hμ n, exAE_centralBinom_even n, exAE_two_mul_C n,
    exAE_C_natDegree_le n⟩

/-- **J36 (a), (b): Theorem ons:height** (tex 563-568). For every `n ≥ 1`, `(1 - y)^n` divides
`C_n(y)` in `ℤ[y]`; consequently `B_n = C_n / (1 - y)^n ∈ ℤ[y]`, that is `C_n = (1 - y)^n B_n`,
and `deg B_n ≤ 2n`. (Clauses (c)-(e), the heights and the recovery, are stage ExAF.) -/
theorem exAE_main_J36 (n : ℕ) (hn : 1 ≤ n) :
    (1 - X : ℤ[X]) ^ n ∣ exAE_C n ∧ exAE_C n = (1 - X) ^ n * exAE_B n ∧
      (exAE_B n).natDegree ≤ 2 * n :=
  ⟨exAE_C_dvd n hn, exAE_height_divisibility n hn⟩

/-- **J52** (tex 690-702, (field:product-recursion)). For `n ≥ 1` the product polynomial `A_n`
is given by the triangular relation `A_n = (1/n)(B_n - Σ_{m ∣ n, m < n} m A_m^{n/m})` over `ℚ`;
it is the image of the integer polynomial `exAE_A n`, and the relation holds in `ℤ[y]` in the
form `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` ("the exact divisibility in this definition is
part of the theorem"). -/
theorem exAE_main_J52 (n : ℕ) (hn : 1 ≤ n) :
    exAE_AQ n = ((n : ℚ))⁻¹ • ((exAE_B n).map (Int.castRingHom ℚ) -
        ∑ m ∈ n.properDivisors, (m : ℚ) • exAE_AQ m ^ (n / m)) ∧
      (exAE_A n).map (Int.castRingHom ℚ) = exAE_AQ n ∧
      (n : ℤ[X]) * exAE_A n =
        exAE_B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAE_A m ^ (n / m) := by
  refine ⟨?_, exAE_A_map n, exAE_A_recursion n hn⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [exAE_AQ_succ]
  push_cast
  rfl

/-- **J53 (c), (e): Theorem field:global** (tex 714-719). (c) The polynomials `A_n` of
(field:product-recursion) belong to `ℤ[y]` (the integer polynomial `exAE_A n` has image
`exAE_AQ n`) and have degree at most `2n`. (e) (field:moments): `M_n(K) = 2 d^n B_n(y)` are the
moments `∫ λ^n dμ` of the folded Lee–Yang measure, `λ = (1 + Re z)/2`, and
`B_n = Σ_{m ∣ n} m A_m^{n/m}`, for `n ≥ 1`. -/
theorem exAE_main_J53 :
    (∀ n : ℕ, (exAE_A n).map (Int.castRingHom ℚ) = exAE_AQ n ∧ (exAE_A n).natDegree ≤ 2 * n) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ K : ℝ,
        exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)) ∧
      (∀ (K : ℝ) (μ : Measure Circle),
        (IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
          ∀ k : ℕ, 1 ≤ k → ∫ z : Circle, ((z : ℂ) ^ k).re ∂μ = -(k : ℝ) * mayerCoeff k K) →
        ∀ n : ℕ, ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ = exAE_M n K) ∧
      (∀ n : ℕ, 1 ≤ n → exAE_B n = ∑ m ∈ n.divisors, (m : ℤ[X]) * exAE_A m ^ (n / m)) := by
  refine ⟨fun n ↦ ⟨exAE_A_map n, exAE_A_natDegree_le n⟩, fun n hn K ↦ ?_,
    fun K μ hμ n ↦ exAE_moment_M K μ hμ n, exAE_divisor⟩
  have hn0 : n ≠ 0 := by omega
  rw [exAE_M]
  simp only [hn0, ↓reduceIte]

/-- **J108** (tex 3948-3953). The unit `exp(-Σ_{n ≥ 1} B_n(y) s^n / n)` is integral to all
orders: it is the image of a power series over `ℤ[y]` with constant coefficient `1`. Successive
extraction of the factors `1 - A_n s^n` yields integer polynomials: the `A_n` of
(field:product-recursion) are images of integer polynomials of degree at most `2n`, and the
partial products `∏_{m ≤ n} (1 - A_m s^m)` agree with the unit up to order `n`. -/
theorem exAE_main_J108 :
    (∃ U : PowerSeries ℤ[X], PowerSeries.constantCoeff U = 1 ∧
      U.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        exAA_expNeg (fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ))) ∧
      (∀ n : ℕ, ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = exAE_AQ n ∧ P.natDegree ≤ 2 * n) ∧
      ∀ n k : ℕ, k ≤ n → PowerSeries.coeff k (∏ m ∈ Finset.Icc 1 n,
        (1 - PowerSeries.C ((exAE_A m).map (Int.castRingHom ℚ)) * PowerSeries.X ^ m)) =
        PowerSeries.coeff k (exAA_expNeg fun j : ℕ ↦ (exAE_B j).map (Int.castRingHom ℚ)) :=
  ⟨exAE_exp_integral, exAE_A_integral, exAE_A_product⟩

end Ising3D
