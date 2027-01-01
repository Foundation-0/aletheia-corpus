import Ising.PaperII.ClosedForms.ZeroField.AlgLog
import Ising.PaperII.ClosedForms.Parameters.Order

/-!
# The three-pole representation of the pressure: what is excluded

The integral representation studied in the compact-`B` campaign writes the isotropic zero-field
pressure of the simple-cubic Ising model as
`p(K) = log 2 + 3 log cosh K + ∫_0^K tanh u · sech² u · B(u) du`, equivalently, with
`q = tanh² K` and `B̃(q) = B(K)`,
`p = log 2 - (3/2) log(1 - q) + ½ ∫_0^q B̃(s) ds`.
Deleting the central spin gives the cavity polynomial `P(z) = 1 + a z + b z² + c z³`, whose
coefficients are the sums of the two-, four- and six-spin correlations of the six neighbours,
and `B̃ = (a + 2 b q + 3 c q²)/(1 + a q + b q² + c q³) = Σ_j λ_j/(1 + λ_j q)` (three poles).

In the library the reduced pressure series is `isotropicSeries` (the series `p(q)` with
`pressure = log 2 - (3/2) log(1 - q) + p(q)`), so the function `B̃` of the representation is the
series `2 p'(q)` (`compactB_B`; `compactB_reconstruction`). This file records what the
proved theorems say about it.

* `compactB_not_isAlgebraic`: `B̃` is not algebraic over `ℂ(q)`.
* `compactB_ne_quotient`: `B̃` is not a quotient of algebraic series.
* `compactB_no_threePole`: no three-pole form with algebraic parameters: for algebraic series
  `a, b, c`, `(1 + a q + b q² + c q³) B̃ ≠ a + 2 b q + 3 c q²`.
* `compactB_no_constant_poles`: no form `Σ_j λ_j/(1 + λ_j q)` with constants `λ_j`, for any
  number of poles (the case in which the integral would be a sum of logarithms).
* `compactB_no_order_one`: `B̃` satisfies no linear differential equation of order at most one
  with polynomial coefficients, homogeneous or inhomogeneous.
* `compactB_integral`: `B̃` has even integer coefficients.
* The same in the variable `z = tanh K`: `compactB_Bz` is `B̃(z²)`, `z · B(z) = H(z)` with
  `H = F'` the derivative of the reduced free energy (`compactB_X_mul_Bz`), it is not algebraic
  over `ℂ(z)` (`compactB_Bz_not_isAlgebraic`), and it has no three-pole form with parameters
  algebraic in `z` (`compactB_no_threePole_z`).

Not decided: whether `B̃` is D-finite (equivalent to the open question for `p`).
The finite-volume identity for the cavity polynomial is not formalised here; the statements
above are about the series `B̃` and hold for every choice of the parameters.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The series `B̃(q) = 2 p'(q)`, `q = tanh² K`: the function `B` of the integral representation
`p = log 2 - (3/2) log(1 - q) + ½ ∫_0^q B̃`, where `p(q)` is the reduced pressure series
`isotropicSeries`. -/
def compactB_B : ℂ⟦X⟧ :=
  (2 : ℂ) • d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)

/-- **The integral reconstruction, formally:** the reduced pressure series `p` is the series
with `p(0) = 0` and `p' = ½ B̃`, that is `p = ½ ∫_0^q B̃`. -/
theorem compactB_reconstruction :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) = 0 ∧
      d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) = (1 / 2 : ℂ) • compactB_B := by
  refine ⟨?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries, map_zero]
  · rw [compactB_B, smul_smul]
    norm_num

/-- **`B̃` is not algebraic** over `ℂ(q)`: otherwise `p'` would be algebraic and `e^p` D-finite. -/
theorem compactB_not_isAlgebraic : ¬ IsAlgebraic ℂ[X] compactB_B := fun h ↦
  noGoB_derivative_p_not_isAlgebraic (by
    have h1 := noGoB_isAlgebraic_smul h (1 / 2 : ℂ)
    rwa [compactB_B, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h1)

/-- **`B̃` is not a quotient of algebraic series:** if `N` and `D ≠ 0` are algebraic, then
`D · B̃ ≠ N`. -/
theorem compactB_ne_quotient (N D : ℂ⟦X⟧) (hN : IsAlgebraic ℂ[X] N) (hD : IsAlgebraic ℂ[X] D)
    (hD0 : D ≠ 0) : D * compactB_B ≠ N := fun h ↦
  compactB_not_isAlgebraic
    (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hD0) hD (h ▸ hN))

/-- The variable `q` is algebraic over `ℂ[q]`. -/
theorem compactB_isAlgebraic_X : IsAlgebraic ℂ[X] (PowerSeries.X : ℂ⟦X⟧) := by
  have h : (PowerSeries.X : ℂ⟦X⟧) = algebraMap ℂ[X] ℂ⟦X⟧ Polynomial.X := by
    rw [artMer_algebraMap_eq_coe, Polynomial.coe_X]
  rw [h]
  exact isAlgebraic_algebraMap _

/-- A natural number is algebraic over `ℂ[q]`. -/
theorem compactB_isAlgebraic_natCast (n : ℕ) : IsAlgebraic ℂ[X] ((n : ℂ⟦X⟧)) := by
  have h : ((n : ℂ⟦X⟧)) = PowerSeries.C (n : ℂ) := by simp
  rw [h]
  exact noGoB_isAlgebraic_C _

/-- **No three-pole form with algebraic parameters.** For series `a, b, c` algebraic over
`ℂ(q)`, the cavity form `B̃ = (a + 2 b q + 3 c q²)/(1 + a q + b q² + c q³)` is impossible. In
particular the three parameters `λ_j` of `B̃ = Σ_j λ_j/(1 + λ_j q)` cannot have algebraic
elementary symmetric functions. -/
theorem compactB_no_threePole (a b c : ℂ⟦X⟧) (ha : IsAlgebraic ℂ[X] a)
    (hb : IsAlgebraic ℂ[X] b) (hc : IsAlgebraic ℂ[X] c) :
    (1 + a * PowerSeries.X + b * PowerSeries.X ^ 2 + c * PowerSeries.X ^ 3) * compactB_B ≠
      a + 2 * b * PowerSeries.X + 3 * c * PowerSeries.X ^ 2 := by
  have hX := compactB_isAlgebraic_X
  have h2 : IsAlgebraic ℂ[X] (2 : ℂ⟦X⟧) := by exact_mod_cast compactB_isAlgebraic_natCast 2
  have h3 : IsAlgebraic ℂ[X] (3 : ℂ⟦X⟧) := by exact_mod_cast compactB_isAlgebraic_natCast 3
  refine compactB_ne_quotient _ _ ((ha.add ((h2.mul hb).mul hX)).add ((h3.mul hc).mul (hX.pow 2)))
    (((isAlgebraic_one.add (ha.mul hX)).add (hb.mul (hX.pow 2))).add (hc.mul (hX.pow 3))) ?_
  intro h0
  have := congrArg (PowerSeries.constantCoeff (R := ℂ)) h0
  simp at this

/-- **No poles with constant parameters.** For complex numbers `λ_1, …, λ_k` (any `k`), `B̃` is
not `Σ_j λ_j/(1 + λ_j q) = P'/P` with `P = Π_j (1 + λ_j q)`. This is the case in which the
integral of the representation would be a sum of logarithms. -/
theorem compactB_no_constant_poles {k : ℕ} (lam : Fin k → ℂ) :
    (∏ j, (1 + PowerSeries.C (lam j) * PowerSeries.X)) * compactB_B ≠
      d⁄dX (∏ j, (1 + PowerSeries.C (lam j) * (PowerSeries.X : ℂ⟦X⟧))) := by
  have hP : IsAlgebraic ℂ[X] (∏ j, (1 + PowerSeries.C (lam j) * (PowerSeries.X : ℂ⟦X⟧))) :=
    Finset.prod_induction _ (IsAlgebraic ℂ[X]) (fun _ _ hx hy ↦ hx.mul hy) isAlgebraic_one
      fun j _ ↦ isAlgebraic_one.add ((noGoB_isAlgebraic_C (lam j)).mul compactB_isAlgebraic_X)
  refine compactB_ne_quotient _ _ (artMer_isAlgebraic_derivative _ hP) hP ?_
  intro h0
  have := congrArg (PowerSeries.constantCoeff (R := ℂ)) h0
  simp [map_prod] at this

/-- **No differential equation of order at most one.** If `c₀ B̃ + c₁ B̃' = d` with polynomials
`c₀, c₁, d`, then all three vanish. In particular `B̃` is not rational and is not the product of
a rational function and the exponential of the integral of a rational function. -/
theorem compactB_no_order_one (c₀ c₁ d : ℂ[X])
    (h : (c₀ : ℂ⟦X⟧) * compactB_B + (c₁ : ℂ⟦X⟧) * d⁄dX compactB_B = (d : ℂ⟦X⟧)) :
    c₀ = 0 ∧ c₁ = 0 ∧ d = 0 := by
  have hp := noGoA_iso_order_bound.2.2.2.1 0 (Polynomial.C 2 * c₀) (Polynomial.C 2 * c₁) d (by
    rw [← h, compactB_B, Polynomial.coe_zero, zero_mul, zero_add, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_C, Derivation.map_smul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul]
    ring)
  obtain ⟨-, h1, h2, h3⟩ := hp
  have hC : (Polynomial.C 2 : ℂ[X]) ≠ 0 := by simp
  exact ⟨(mul_eq_zero.mp h1).resolve_left hC, (mul_eq_zero.mp h2).resolve_left hC, h3⟩

/-- **`B̃` has even integer coefficients:** `B̃ = 2 E'/E` with `E = e^p ∈ 1 + q ℤ⟦q⟧`. -/
theorem compactB_integral :
    ∃ W : ℤ⟦X⟧, compactB_B = PowerSeries.map (Int.castRingHom ℂ) (2 * W) := by
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  have hs : PowerSeries.HasSubst isotropicSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries
  have hd : d⁄dX (PowerSeries.map (Int.castRingHom ℚ) E) =
      d⁄dX isotropicSeries * PowerSeries.map (Int.castRingHom ℚ) E := by
    rw [← hE, PowerSeries.derivative_subst hs, PowerSeries.derivative_exp, mul_comm]
  have hinv : E * PowerSeries.invOfUnit E 1 = 1 :=
    PowerSeries.mul_invOfUnit E 1 (by simp [hE1])
  refine ⟨d⁄dX E * PowerSeries.invOfUnit E 1, ?_⟩
  have key : d⁄dX isotropicSeries =
      PowerSeries.map (Int.castRingHom ℚ) (d⁄dX E * PowerSeries.invOfUnit E 1) := by
    have h1 : d⁄dX isotropicSeries * PowerSeries.map (Int.castRingHom ℚ) E *
        PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit E 1) =
        d⁄dX isotropicSeries := by
      rw [mul_assoc, ← map_mul, hinv, map_one, mul_one]
    rw [map_mul, ← h1, ← hd]
    congr 1
    ext n
    simp [PowerSeries.coeff_derivative]
  have hW : d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) =
      PowerSeries.map (Int.castRingHom ℂ) (d⁄dX E * PowerSeries.invOfUnit E 1) := by
    ext n
    have hk := congrArg (fun s ↦ algebraMap ℚ ℂ (PowerSeries.coeff n s)) key
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map] at hk ⊢
    rw [map_mul] at hk
    simpa using hk
  have h2 : (PowerSeries.C (2 : ℂ) : ℂ⟦X⟧) =
      PowerSeries.map (Int.castRingHom ℂ) (2 : ℤ⟦X⟧) := by
    rw [map_ofNat (PowerSeries.C (R := ℂ)) 2, map_ofNat (PowerSeries.map (Int.castRingHom ℂ)) 2]
  rw [compactB_B, hW, PowerSeries.smul_eq_C_mul, h2, ← map_mul]

/-! ## The variable `z = tanh K` -/

/-- The function `B` in the variable `z = tanh K`: the series `B̃(z²)`. -/
def compactB_Bz : ℂ⟦X⟧ := PowerSeries.expand 2 two_ne_zero compactB_B

/-- **`z · B(z) = H(z)`**, where `H = F'` is the derivative of the reduced free energy
`F(z) = p(z²)`. Hence the derivative of the pressure in `z = tanh K` is
`3z/(1 - z²) + z · B(z)` (`artMer_derivative_P`), which is the representation
`dp/dK = 3 tanh K + tanh K · sech² K · B(K)`. -/
theorem compactB_X_mul_Bz : PowerSeries.X * compactB_Bz = artMerH := by
  have h1 : artMerF = PowerSeries.expand 2 two_ne_zero
      (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
    rw [artMerF, PowerSeries.map_expand]
  have h2 := X_mul_derivative_expand (R := ℂ) 2 two_ne_zero
    (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ))
  rw [artMerH, h1, h2, map_mul, PowerSeries.expand_X, compactB_Bz, compactB_B,
    PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.expand_C,
    map_ofNat (PowerSeries.C (R := ℂ)) 2]
  push_cast
  ring

/-- **`B` is not algebraic over `ℂ(z)`**, `z = tanh K`: otherwise `H = z B` would be. -/
theorem compactB_Bz_not_isAlgebraic : ¬ IsAlgebraic ℂ[X] compactB_Bz := fun h ↦
  artMer_not_algebraic.2.1 (compactB_X_mul_Bz ▸ compactB_isAlgebraic_X.mul h)

/-- `B(z)` is not a quotient of series algebraic over `ℂ(z)`. -/
theorem compactB_ne_quotient_z (N D : ℂ⟦X⟧) (hN : IsAlgebraic ℂ[X] N)
    (hD : IsAlgebraic ℂ[X] D) (hD0 : D ≠ 0) : D * compactB_Bz ≠ N := fun h ↦
  compactB_Bz_not_isAlgebraic
    (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hD0) hD (h ▸ hN))

/-- **No three-pole form with parameters algebraic in `z = tanh K`.** For series `a, b, c`
algebraic over `ℂ(z)` (not necessarily even), the cavity form
`B = (a + 2 b z² + 3 c z⁴)/(1 + a z² + b z⁴ + c z⁶)` is impossible. -/
theorem compactB_no_threePole_z (a b c : ℂ⟦X⟧) (ha : IsAlgebraic ℂ[X] a)
    (hb : IsAlgebraic ℂ[X] b) (hc : IsAlgebraic ℂ[X] c) :
    (1 + a * PowerSeries.X ^ 2 + b * PowerSeries.X ^ 4 + c * PowerSeries.X ^ 6) * compactB_Bz ≠
      a + 2 * b * PowerSeries.X ^ 2 + 3 * c * PowerSeries.X ^ 4 := by
  have hX := compactB_isAlgebraic_X
  have h2 : IsAlgebraic ℂ[X] (2 : ℂ⟦X⟧) := by exact_mod_cast compactB_isAlgebraic_natCast 2
  have h3 : IsAlgebraic ℂ[X] (3 : ℂ⟦X⟧) := by exact_mod_cast compactB_isAlgebraic_natCast 3
  refine compactB_ne_quotient_z _ _
    ((ha.add ((h2.mul hb).mul (hX.pow 2))).add ((h3.mul hc).mul (hX.pow 4)))
    (((isAlgebraic_one.add (ha.mul (hX.pow 2))).add (hb.mul (hX.pow 4))).add
      (hc.mul (hX.pow 6))) ?_
  intro h0
  have := congrArg (PowerSeries.constantCoeff (R := ℂ)) h0
  simp at this

/-! ## Summary -/

/-- **The three-pole representation: what the proved theorems exclude.** With `B̃ = 2 p'` the
function of the representation `p = log 2 - (3/2) log(1 - q) + ½ ∫_0^q B̃`, `q = tanh² K`:
(1) `p(0) = 0` and `p' = ½ B̃`; (2) `B̃` is not algebraic over `ℂ(q)`; (3) `B̃` is not of the
cavity form `(a + 2bq + 3cq²)/(1 + aq + bq² + cq³)` with algebraic `a, b, c`; (4) `B̃` is not
`Σ_j λ_j/(1 + λ_j q)` with constants `λ_j`, for any number of poles; (5) `B̃` satisfies no
linear differential equation of order at most one with polynomial coefficients; (6) `B̃` has
even integer coefficients; (7) in the variable `z = tanh K`, `z B = H`, `B` is not algebraic
over `ℂ(z)` and has no cavity form with `a, b, c` algebraic over `ℂ(z)`. -/
theorem compactB_nogo :
    (PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) = 0 ∧
      d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) = (1 / 2 : ℂ) • compactB_B) ∧
    ¬ IsAlgebraic ℂ[X] compactB_B ∧
    (∀ a b c : ℂ⟦X⟧, IsAlgebraic ℂ[X] a → IsAlgebraic ℂ[X] b → IsAlgebraic ℂ[X] c →
      (1 + a * PowerSeries.X + b * PowerSeries.X ^ 2 + c * PowerSeries.X ^ 3) * compactB_B ≠
        a + 2 * b * PowerSeries.X + 3 * c * PowerSeries.X ^ 2) ∧
    (∀ (k : ℕ) (lam : Fin k → ℂ),
      (∏ j, (1 + PowerSeries.C (lam j) * PowerSeries.X)) * compactB_B ≠
        d⁄dX (∏ j, (1 + PowerSeries.C (lam j) * (PowerSeries.X : ℂ⟦X⟧)))) ∧
    (∀ c₀ c₁ d : ℂ[X],
      (c₀ : ℂ⟦X⟧) * compactB_B + (c₁ : ℂ⟦X⟧) * d⁄dX compactB_B = (d : ℂ⟦X⟧) →
        c₀ = 0 ∧ c₁ = 0 ∧ d = 0) ∧
    (∃ W : ℤ⟦X⟧, compactB_B = PowerSeries.map (Int.castRingHom ℂ) (2 * W)) ∧
    (PowerSeries.X * compactB_Bz = artMerH ∧ ¬ IsAlgebraic ℂ[X] compactB_Bz ∧
      ∀ a b c : ℂ⟦X⟧, IsAlgebraic ℂ[X] a → IsAlgebraic ℂ[X] b → IsAlgebraic ℂ[X] c →
        (1 + a * PowerSeries.X ^ 2 + b * PowerSeries.X ^ 4 + c * PowerSeries.X ^ 6) *
            compactB_Bz ≠
          a + 2 * b * PowerSeries.X ^ 2 + 3 * c * PowerSeries.X ^ 4) :=
  ⟨compactB_reconstruction, compactB_not_isAlgebraic, compactB_no_threePole,
    fun _ lam ↦ compactB_no_constant_poles lam, compactB_no_order_one, compactB_integral,
    compactB_X_mul_Bz, compactB_Bz_not_isAlgebraic, compactB_no_threePole_z⟩

end

end Ising3D
