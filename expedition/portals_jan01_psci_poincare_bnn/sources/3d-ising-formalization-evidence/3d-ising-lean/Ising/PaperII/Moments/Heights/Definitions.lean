import Ising.Shared.MagneticField.Isotropic.Physical
import Ising.Shared.HighField.LatticeGas.MayerIntegrality

/-!
# Stage ExAE: the moment polynomials `q_m`, `C_n`, `B_n`, `A_n` (frozen definitions)

Definitions of section 3.3 and section 4 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), convention E4 of the stage plan. All polynomials are
integer polynomials in the variable `y = e^{-4K}`.

* `exAE_y K = e^{-4K}` and `exAE_d K = (1 - y)/4` (ons:temperature, tex 519-524);
* `exAE_q m`, the paper's `q_m ∈ ℤ[y]` (ons:power-sums / ons:local-moment, tex 534-549). It is
  the integer polynomial with `q_m = -m · B̃_m`, where `B̃_m = isoFld_fieldCoeff m` is the
  coefficient of `μ^m` of the formal reduced pressure of the model in a field
  (`exAE_q_exists`, `exAE_q_map`); hence `q_m(e^{-4K}) = -m b_m(K)`, the `m`-th cosine moment of
  the Lee–Yang measure. The paper defines `q_m` by stabilisation on tori and by the rooted ball
  formula; the equality with those constructions is a bridge theorem of stage ExAH;
* `exAE_C n = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) q_m` (ons:moment-poly, tex 555-560);
* `exAE_B n = C_n / (1 - y)^n` (ons:Bn-def, tex 566-568), written as `(-1)^n` times the quotient
  of the division by the monic polynomial `(X - 1)^n`; the divisibility is the polynomial-height
  theorem ons:height (file `ExAEHeight.lean`);
* `exAE_M n K`, the moments `M_0 = 1`, `M_n(K) = 2 d^n B_n(y)` (field:moments, tex 716-719);
* `exAE_AQ n`, the product polynomials defined over `ℚ` by the triangular relation
  (field:product-recursion, tex 697-700), and `exAE_A n`, the integer polynomial with image
  `exAE_AQ n`. That such a polynomial exists ("the exact divisibility in this definition is part
  of the theorem", tex 702) is proved in `ExAEProduct.lean` (`exAE_A_map`).

Nothing is evaluated at numerals: every later statement about these objects is universally
quantified.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The temperature variable `y = e^{-4K}` of (ons:temperature). -/
def exAE_y (K : ℝ) : ℝ := Real.exp (-4 * K)

/-- The thermal factor `d(K) = (1 - y)/4`, `y = e^{-4K}`, of (ons:temperature). -/
def exAE_d (K : ℝ) : ℝ := (1 - exAE_y K) / 4

/-- For every `m` there is an integer polynomial `Q` with `Q = -m · B̃_m` in `ℚ[y]`, where
`B̃_m = isoFld_fieldCoeff m` is the coefficient of `μ^m` in the formal reduced pressure in a
field: the integer polynomial of `quickLc_mayerCoeff_int_neg` and the rational polynomial
`m · B̃_m` both take the value `m b_m(K)` at `e^{-4K}` for every real `K`, so they are equal. -/
theorem exAE_q_exists (m : ℕ) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = -(m : ℚ) • isoFld_fieldCoeff m := by
  obtain ⟨Q, -, hQ⟩ := quickLc_mayerCoeff_int_neg m
  refine ⟨-Q, ?_⟩
  have hinj : Function.Injective (Polynomial.map (algebraMap ℚ ℝ)) :=
    Polynomial.map_injective _ (algebraMap ℚ ℝ).injective
  apply hinj
  have hS : (Set.range fun K : ℝ ↦ Real.exp (-4 * K)).Infinite := by
    refine Set.infinite_range_of_injective fun a b h ↦ ?_
    have h1 : -4 * a = -4 * b := Real.exp_injective h
    linarith
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono ?_)
  rintro _ ⟨K, rfl⟩
  have h1 := hQ K
  have h2 := isoFld_mayerCoeff_eq m K
  have h3 : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
    RingHom.ext_int _ _
  change Polynomial.eval (Real.exp (-4 * K)) _ = Polynomial.eval (Real.exp (-4 * K)) _
  rw [Polynomial.map_map, h3, Polynomial.map_neg, Polynomial.eval_neg, ← h1,
    Polynomial.eval_map, ← Polynomial.aeval_def, map_smul, ← h2, Rat.smul_def]
  push_cast
  ring

/-- The paper's moment polynomial `q_m ∈ ℤ[y]` (ons:power-sums, ons:local-moment): the integer
polynomial with `q_m = -m · B̃_m`, so that `q_m(e^{-4K}) = -m b_m(K)` is the `m`-th cosine moment
of the Lee–Yang measure. -/
def exAE_q (m : ℕ) : ℤ[X] := Classical.choose (exAE_q_exists m)

/-- The characterising property of `q_m`: its image in `ℚ[y]` is `-m · B̃_m`, with
`B̃_m = isoFld_fieldCoeff m`. -/
theorem exAE_q_map (m : ℕ) :
    (exAE_q m).map (Int.castRingHom ℚ) = -(m : ℚ) • isoFld_fieldCoeff m :=
  Classical.choose_spec (exAE_q_exists m)

/-- The moment polynomial `C_n = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) q_m ∈ ℤ[y]` of
(ons:moment-poly). The paper uses it for `n ≥ 1`, where the central binomial coefficient is
even. -/
def exAE_C (n : ℕ) : ℤ[X] :=
  Polynomial.C ((Nat.centralBinom n / 2 : ℕ) : ℤ) +
    ∑ m ∈ Finset.Icc 1 n, Polynomial.C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) * exAE_q m

/-- The moment polynomial `B_n = C_n / (1 - y)^n ∈ ℤ[y]` of (ons:Bn-def), as `(-1)^n` times the
quotient of `C_n` by the monic polynomial `(X - 1)^n`. That the division is exact is the
polynomial-height theorem (ons:height). -/
def exAE_B (n : ℕ) : ℤ[X] := (-1) ^ n * (exAE_C n /ₘ (X - 1) ^ n)

/-- The moments `M_0 = 1`, `M_n(K) = 2 d^n B_n(y)` of (field:moments), `y = e^{-4K}`,
`d = (1 - y)/4`. -/
def exAE_M (n : ℕ) (K : ℝ) : ℝ :=
  if n = 0 then 1 else 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)

/-- The product polynomials `A_n` over `ℚ`, by the triangular relation (field:product-recursion):
`A_n = (1/n) (B_n - Σ_{m ∣ n, m < n} m A_m^{n/m})`, with `A_0 = 0`. -/
def exAE_AQ : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 => ((n : ℚ) + 1)⁻¹ • ((exAE_B (n + 1)).map (Int.castRingHom ℚ) -
      ∑ m ∈ (Nat.properDivisors (n + 1)).attach,
        (m.1 : ℚ) • exAE_AQ m.1 ^ ((n + 1) / m.1))
  decreasing_by
    have := Nat.mem_properDivisors.1 m.2
    omega

/-- `A_0 = 0` (convention; the paper uses `n ≥ 1`). -/
theorem exAE_AQ_zero : exAE_AQ 0 = 0 := by
  rw [exAE_AQ]

/-- The triangular relation (field:product-recursion) defining `A_n` over `ℚ`, for `n ≥ 1`
written as `n + 1`. -/
theorem exAE_AQ_succ (n : ℕ) :
    exAE_AQ (n + 1) = ((n : ℚ) + 1)⁻¹ • ((exAE_B (n + 1)).map (Int.castRingHom ℚ) -
      ∑ m ∈ Nat.properDivisors (n + 1), (m : ℚ) • exAE_AQ m ^ ((n + 1) / m)) := by
  rw [exAE_AQ, Finset.sum_attach (Nat.properDivisors (n + 1))
    fun m ↦ (m : ℚ) • exAE_AQ m ^ ((n + 1) / m)]

open Classical in
/-- The integer product polynomials `A_n ∈ ℤ[y]` of (field:product-recursion): the integer
polynomial whose image in `ℚ[y]` is `exAE_AQ n`. It is unique; that it exists is part of Theorem
field:global and is proved as `exAE_A_map` in `ExAEProduct.lean` (the value `0` is used if there
were none). -/
def exAE_A (n : ℕ) : ℤ[X] :=
  if h : ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = exAE_AQ n then Classical.choose h else 0

end

end Ising3D
