import Ising.Shared.Foundations.Prelude

/-!
# Hasse derivatives of power series and normalised jets

For a power series `f = Σ f_n zⁿ` over a commutative semiring the `j`-th Hasse derivative is
`∂^{[j]} f = Σ_n binom(n + j, j) f_{n+j} zⁿ`, so that `f(z + t) = Σ_j ∂^{[j]} f(z) t^j` and
`j! ∂^{[j]} f = f^{(j)}`.

* `hasseObsDeriv j f` is the `j`-th Hasse derivative (Mathlib has `Polynomial.hasseDeriv` and
  `LaurentSeries.hasseDeriv`, the latter only as a linear map; the power series version with its
  Leibniz rule is developed here).
* `hasseObsDeriv_mul` is the Leibniz rule `∂^{[n]}(f g) = Σ_{i + j = n} ∂^{[i]} f ∂^{[j]} g`.
* `hasseObsTaylor` is the Taylor shift `f(z) ↦ f(z + t)` as a ring homomorphism
  `R⟦z⟧ →+* R⟦z⟧⟦t⟧`; it sends `z` to `z + t` (`hasseObsTaylor_X`).
* `hasseObs_iterate_derivative`: the `j`-th derivative is `j!` times the `j`-th Hasse
  derivative.
* `hasseObsJet G j = ∂^{[j]} G / G ∈ ℤ⟦z⟧` are the normalised jets of an integral series with
  constant coefficient `1` (the inverse is `PowerSeries.invOfUnit G 1`), and
  `hasseObsJetBar p G j` is the reduction modulo `p`, as an element of the field of Laurent series
  `(ZMod p)⸨z⸩`, an algebra over `RatFunc (ZMod p)` through the instance
  `hasseObsLaurentAlgebra` (Mathlib's scoped `RatFunc.liftAlgebra`, specialised).
* `hasseObsJet_taylor`: `(Σ_j a_j t^j) · G(z) = G(z + t)`; `hasseObsJet_mul`: the jets of a
  product; `hasseObsJetBar_eq_div`: `ā_j = ∂^{[j]} Ḡ / Ḡ` in `(ZMod p)⸨z⸩`, where `Ḡ` is the
  reduction of `G`.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

section HasseDeriv

variable {R : Type*} [CommSemiring R]

/-- The `j`-th Hasse derivative `∂^{[j]} f = Σ_n binom(n + j, j) f_{n+j} zⁿ` of a power series
`f = Σ_n f_n zⁿ`. -/
def hasseObsDeriv (j : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.choose (n + j) j : R) * PowerSeries.coeff (n + j) f

/-- The `n`-th coefficient of the `j`-th Hasse derivative is `binom(n + j, j) f_{n+j}`. -/
theorem hasseObs_coeff_deriv (j n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (hasseObsDeriv j f) =
      (Nat.choose (n + j) j : R) * PowerSeries.coeff (n + j) f := by
  rw [hasseObsDeriv, PowerSeries.coeff_mk]

/-- The zeroth Hasse derivative is the identity. -/
theorem hasseObsDeriv_zero (f : PowerSeries R) : hasseObsDeriv 0 f = f := by
  ext n
  simp [hasseObs_coeff_deriv]

/-- Hasse derivatives are additive. -/
theorem hasseObsDeriv_add (j : ℕ) (f g : PowerSeries R) :
    hasseObsDeriv j (f + g) = hasseObsDeriv j f + hasseObsDeriv j g := by
  ext n
  simp [hasseObs_coeff_deriv, mul_add]

/-- Hasse derivatives commute with a change of coefficients. -/
theorem hasseObsDeriv_map {S : Type*} [CommSemiring S] (φ : R →+* S) (j : ℕ)
    (f : PowerSeries R) :
    hasseObsDeriv j (PowerSeries.map φ f) = PowerSeries.map φ (hasseObsDeriv j f) := by
  ext n
  simp [hasseObs_coeff_deriv]

/-- The Hasse derivatives of the constant series `1`: `∂^{[0]} 1 = 1` and `∂^{[j]} 1 = 0` for
`j > 0`. -/
theorem hasseObsDeriv_one (j : ℕ) :
    hasseObsDeriv j (1 : PowerSeries R) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hasseObsDeriv_zero]
  · ext n
    have h2 : j ≠ 0 := by omega
    simp [hasseObs_coeff_deriv, PowerSeries.coeff_one, h2]

/-- The `j`-th formal derivative is `j!` times the `j`-th Hasse derivative. -/
theorem hasseObs_iterate_derivative (j : ℕ) (f : PowerSeries R) :
    (fun H : PowerSeries R ↦ PowerSeries.derivative H)^[j] f =
      j.factorial • hasseObsDeriv j f := by
  ext n
  have h := PowerSeries.coeff_iterate_derivative f j n
  rw [show (fun H : PowerSeries R ↦ PowerSeries.derivative H)^[j] f =
    (PowerSeries.derivative (R := R))^[j] f from rfl, h, map_nsmul, hasseObs_coeff_deriv,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, nsmul_eq_mul, mul_assoc]

/-- **Leibniz rule for Hasse derivatives**:
`∂^{[n]}(f g) = Σ_{i + j = n} ∂^{[i]} f · ∂^{[j]} g`. -/
theorem hasseObsDeriv_mul (n : ℕ) (f g : PowerSeries R) :
    hasseObsDeriv n (f * g) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        hasseObsDeriv ij.1 f * hasseObsDeriv ij.2 g := by
  ext m
  have key : ∀ (i c : ℕ) (h : PowerSeries R), c + i < m + n + 1 →
      PowerSeries.coeff c (hasseObsDeriv i h) =
        (Polynomial.hasseDeriv i (PowerSeries.trunc (m + n + 1) h)).coeff c := by
    intro i c h hc
    rw [hasseObs_coeff_deriv, Polynomial.hasseDeriv_coeff, PowerSeries.coeff_trunc]
    simp only [hc, ↓reduceIte]
  rw [hasseObs_coeff_deriv,
    PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (n := m + n + 1) f g (by omega),
    ← Polynomial.coe_mul, Polynomial.coeff_coe, ← Polynomial.hasseDeriv_coeff,
    Polynomial.hasseDeriv_mul, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun cd hcd ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij hcd
  rw [key _ _ _ (by omega), key _ _ _ (by omega)]

/-- The Taylor shift `f(z) ↦ f(z + t) = Σ_j ∂^{[j]} f(z) t^j`, a ring homomorphism from
`R⟦z⟧` to `R⟦z⟧⟦t⟧`: the coefficient of `t^j` is the `j`-th Hasse derivative. That it is
multiplicative is the Leibniz rule `hasseObsDeriv_mul`. -/
def hasseObsTaylor : PowerSeries R →+* PowerSeries (PowerSeries R) where
  toFun f := PowerSeries.mk fun j ↦ hasseObsDeriv j f
  map_one' := by
    ext j : 1
    rw [PowerSeries.coeff_mk, hasseObsDeriv_one, PowerSeries.coeff_one]
  map_mul' f g := by
    ext j : 1
    rw [PowerSeries.coeff_mk, hasseObsDeriv_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by
    ext j : 1
    rw [PowerSeries.coeff_mk, map_zero]
    ext n
    simp [hasseObs_coeff_deriv]
  map_add' f g := by
    ext j : 1
    rw [PowerSeries.coeff_mk, hasseObsDeriv_add, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]

/-- The coefficient of `t^j` in the Taylor shift `f(z + t)` is the `j`-th Hasse derivative. -/
theorem hasseObs_coeff_taylor (j : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff j (hasseObsTaylor f) = hasseObsDeriv j f := by
  simp [hasseObsTaylor]

/-- The Taylor shift sends the variable `z` to `z + t`. -/
theorem hasseObsTaylor_X :
    hasseObsTaylor (PowerSeries.X : PowerSeries R) =
      PowerSeries.C (PowerSeries.X : PowerSeries R) + PowerSeries.X := by
  ext j n
  rw [hasseObs_coeff_taylor, hasseObs_coeff_deriv, PowerSeries.coeff_X, map_add, map_add,
    PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases j with _ | _ | j
  · simp [PowerSeries.coeff_X]
  · rcases n with _ | n <;> simp [PowerSeries.coeff_one]
  · have h1 : n + (j + 1 + 1) ≠ 1 := by omega
    simp [h1]

/-- The Taylor shift fixes constants. -/
theorem hasseObsTaylor_C (a : R) :
    hasseObsTaylor (PowerSeries.C a) = PowerSeries.C (PowerSeries.C a) := by
  ext j n
  rw [hasseObs_coeff_taylor, hasseObs_coeff_deriv, PowerSeries.coeff_C, PowerSeries.coeff_C]
  rcases j with _ | j
  · simp [PowerSeries.coeff_C]
  · simp

/-- The Taylor shift commutes with a change of coefficients. -/
theorem hasseObsTaylor_map {S : Type*} [CommSemiring S] (φ : R →+* S) (f : PowerSeries R) :
    hasseObsTaylor (PowerSeries.map φ f) =
      PowerSeries.map (PowerSeries.map φ) (hasseObsTaylor f) := by
  ext j : 1
  rw [hasseObs_coeff_taylor, PowerSeries.coeff_map, hasseObs_coeff_taylor, hasseObsDeriv_map]

end HasseDeriv

section Jets

/-- The normalised jets `a_j = ∂^{[j]} G / G ∈ ℤ⟦z⟧` of an integral power series `G` with
constant coefficient `1`; the inverse of `G` is `PowerSeries.invOfUnit G 1`. -/
def hasseObsJet (G : PowerSeries ℤ) (j : ℕ) : PowerSeries ℤ :=
  hasseObsDeriv j G * PowerSeries.invOfUnit G 1

/-- The defining relation of the jets: `a_j · G = ∂^{[j]} G`. -/
theorem hasseObsJet_mul_self (G : PowerSeries ℤ) (hG : PowerSeries.constantCoeff G = 1)
    (j : ℕ) : hasseObsJet G j * G = hasseObsDeriv j G := by
  have h : G * PowerSeries.invOfUnit G 1 = 1 := PowerSeries.mul_invOfUnit G 1 (by simpa using hG)
  rw [hasseObsJet, mul_assoc, mul_comm _ G, h, mul_one]

/-- The zeroth jet is `a_0 = 1`. -/
theorem hasseObsJet_zero (G : PowerSeries ℤ) (hG : PowerSeries.constantCoeff G = 1) :
    hasseObsJet G 0 = 1 := by
  rw [hasseObsJet, hasseObsDeriv_zero]
  exact PowerSeries.mul_invOfUnit G 1 (by simpa using hG)

/-- The generating series of the jets: `(Σ_j a_j t^j) · G(z) = G(z + t)` in `ℤ⟦z⟧⟦t⟧`. -/
theorem hasseObsJet_taylor (G : PowerSeries ℤ) (hG : PowerSeries.constantCoeff G = 1) :
    PowerSeries.mk (hasseObsJet G) * PowerSeries.C G = hasseObsTaylor G := by
  ext j : 1
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, hasseObsJet_mul_self G hG,
    hasseObs_coeff_taylor]

/-- The jets of a product are the Cauchy product of the jets of the factors:
`(G H)(z + t) / (G H)(z) = (G(z + t) / G(z)) · (H(z + t) / H(z))`. -/
theorem hasseObsJet_mul (G H : PowerSeries ℤ) (hG : PowerSeries.constantCoeff G = 1)
    (hH : PowerSeries.constantCoeff H = 1) (n : ℕ) :
    hasseObsJet (G * H) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, hasseObsJet G ij.1 * hasseObsJet H ij.2 := by
  have h1 : G * PowerSeries.invOfUnit G 1 = 1 := PowerSeries.mul_invOfUnit G 1 (by simpa using hG)
  have h2 : H * PowerSeries.invOfUnit H 1 = 1 := PowerSeries.mul_invOfUnit H 1 (by simpa using hH)
  have h3 : G * H * PowerSeries.invOfUnit (G * H) 1 = 1 :=
    PowerSeries.mul_invOfUnit (G * H) 1 (by simp [hG, hH])
  have h4 : PowerSeries.invOfUnit (G * H) 1 =
      PowerSeries.invOfUnit G 1 * PowerSeries.invOfUnit H 1 := by
    calc PowerSeries.invOfUnit (G * H) 1
        = PowerSeries.invOfUnit (G * H) 1 * ((G * PowerSeries.invOfUnit G 1) *
            (H * PowerSeries.invOfUnit H 1)) := by rw [h1, h2, mul_one, mul_one]
      _ = (G * H * PowerSeries.invOfUnit (G * H) 1) *
            (PowerSeries.invOfUnit G 1 * PowerSeries.invOfUnit H 1) := by ring
      _ = _ := by rw [h3, one_mul]
  rw [hasseObsJet, hasseObsDeriv_mul, h4, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [hasseObsJet]
  ring

/-- The field `(ZMod p)⸨z⸩` of Laurent series as an algebra over the field `RatFunc (ZMod p)`
of rational functions: Mathlib's scoped instance `RatFunc.liftAlgebra`, specialised and made
available without `open scoped RatFunc` (with the general scoped instance in scope, instance
search for the module structure of intermediate fields exceeds the default limits). -/
instance hasseObsLaurentAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) :=
  RatFunc.liftAlgebra (ZMod p) (LaurentSeries (ZMod p))

/-- The reductions `ā_j ∈ (ZMod p)⸨z⸩` of the normalised jets modulo `p`, as elements of the
field of Laurent series (an algebra over `RatFunc (ZMod p)` through `hasseObsLaurentAlgebra`).
-/
def hasseObsJetBar (p : ℕ) (G : PowerSeries ℤ) (j : ℕ) : LaurentSeries (ZMod p) :=
  HahnSeries.ofPowerSeries ℤ (ZMod p)
    (PowerSeries.map (Int.castRingHom (ZMod p)) (hasseObsJet G j))

/-- The jets after a change of coefficients `φ` are the jets of the image series:
`φ(a_j) · φ(G) = ∂^{[j]} φ(G)`. -/
theorem hasseObsJet_map_mul_self {R : Type*} [CommRing R] (φ : ℤ →+* R) (G : PowerSeries ℤ)
    (hG : PowerSeries.constantCoeff G = 1) (j : ℕ) :
    PowerSeries.map φ (hasseObsJet G j) * PowerSeries.map φ G =
      hasseObsDeriv j (PowerSeries.map φ G) := by
  rw [← map_mul, hasseObsJet_mul_self G hG, hasseObsDeriv_map]

/-- The reduced jets are the jets of the reduced series: `ā_j · Ḡ = ∂^{[j]} Ḡ` in
`(ZMod p)⸨z⸩`, where `Ḡ` is the reduction of `G` modulo `p`. -/
theorem hasseObsJetBar_mul_self (p : ℕ) (G : PowerSeries ℤ)
    (hG : PowerSeries.constantCoeff G = 1) (j : ℕ) :
    hasseObsJetBar p G j *
        HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.map (Int.castRingHom (ZMod p)) G) =
      HahnSeries.ofPowerSeries ℤ (ZMod p)
        (hasseObsDeriv j (PowerSeries.map (Int.castRingHom (ZMod p)) G)) := by
  rw [hasseObsJetBar, ← map_mul, hasseObsJet_map_mul_self _ G hG]

/-- In the field `(ZMod p)⸨z⸩` the reduced jets are `ā_j = ∂^{[j]} Ḡ / Ḡ`, where `Ḡ` is the
reduction of `G` modulo the prime `p`; in particular they depend only on `Ḡ`. -/
theorem hasseObsJetBar_eq_div (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (hG : PowerSeries.constantCoeff G = 1) (j : ℕ) :
    hasseObsJetBar p G j =
      HahnSeries.ofPowerSeries ℤ (ZMod p)
          (hasseObsDeriv j (PowerSeries.map (Int.castRingHom (ZMod p)) G)) /
        HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.map (Int.castRingHom (ZMod p)) G) := by
  rw [eq_div_iff, hasseObsJetBar_mul_self p G hG]
  intro h0
  have h1 : PowerSeries.map (Int.castRingHom (ZMod p)) G = 0 :=
    HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  have h2 := congrArg (PowerSeries.coeff 0) h1
  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_one,
    map_zero] at h2
  exact one_ne_zero h2

end Jets

end Ising3D
