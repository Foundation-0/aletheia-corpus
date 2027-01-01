import Ising.Shared.Anisotropic.Rays.Euler

/-!
# The generic ray series satisfies no algebraic differential equation over `ℚ(c)[q]`

`rayGeneric_no_ADE`: no non-zero polynomial with coefficients in `ℚ(c)[q]` vanishes on the
derivatives of the generic ray series `F(q, c q) ∈ ℚ[c]⟦q⟧ ⊆ ℚ(c)⟦q⟧`. This is the common source
of statements C28 and C36 of `Challenge_full.lean`.

Proof. `spread_reduce` gives a non-zero polynomial `P₁` with coefficients in `ℚ[c][q]` vanishing
on the Euler jets `θ^k Γ`. The ray substitution maps `ℚ[q, u]` into `ℚ[c][q]` by `u ↦ c q`
(`ray_coeffHom`); its image contains `q^D s` for every `s` and all large `D`
(`ray_exists_pow_mul_mem_range`), so `q^D P₁` is the image of a polynomial `Q` with coefficients
in `ℚ[q, u]`. Since the ray substitution is injective and intertwines `Θ = q ∂_q + u ∂_u` with
`θ`, `Q` vanishes on the jets `Θ^k F` (`spread_transfer`), hence `Q = 0` by
`ray_no_relation_euler`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- For a ring homomorphism `φ` and `x` in its range, the elements `s` such that `x^D s` lies in
the range of `φ` for some `D` form a subring. -/
def ray_satSubring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : S)
    (hx : x ∈ φ.range) : Subring S where
  carrier := {s | ∃ D : ℕ, x ^ D * s ∈ φ.range}
  mul_mem' := by
    rintro s t ⟨D, hD⟩ ⟨E, hE⟩
    refine ⟨D + E, ?_⟩
    have h : x ^ (D + E) * (s * t) = x ^ D * s * (x ^ E * t) := by
      rw [pow_add]
      ring
    rw [h]
    exact mul_mem hD hE
  one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one_mem _⟩
  add_mem' := by
    rintro s t ⟨D, hD⟩ ⟨E, hE⟩
    refine ⟨D + E, ?_⟩
    have h : x ^ (D + E) * (s + t) = x ^ E * (x ^ D * s) + x ^ D * (x ^ E * t) := by
      rw [pow_add]
      ring
    rw [h]
    exact add_mem (mul_mem (pow_mem hx _) hD) (mul_mem (pow_mem hx _) hE)
  zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro s ⟨D, hD⟩
    exact ⟨D, by rw [mul_neg]; exact neg_mem hD⟩

/-- Membership in `ray_satSubring`. -/
theorem ray_mem_satSubring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : S)
    (hx : x ∈ φ.range) (s : S) :
    s ∈ ray_satSubring φ x hx ↔ ∃ D : ℕ, x ^ D * s ∈ φ.range :=
  Iff.rfl

/-- The ray substitution on coefficient polynomials, `ℚ[q, u] → ℚ[c][q]`: `q ↦ q`, `u ↦ c q`
(the inner variable is `c`, the outer one `q`). -/
def ray_coeffHom : MvPolynomial (Fin 2) ℚ →+* ℚ[X][X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X]

/-- `q` lies in the range of `ray_coeffHom`. -/
theorem ray_X_mem_range_coeffHom : (Polynomial.X : ℚ[X][X]) ∈ ray_coeffHom.range :=
  ⟨MvPolynomial.X 0, by simp [ray_coeffHom]⟩

/-- Every polynomial in `c, q` becomes a polynomial in `q, u = c q` after multiplication by a
power of `q`. -/
theorem ray_exists_pow_mul_mem_range (s : ℚ[X][X]) :
    ∃ D : ℕ, Polynomial.X ^ D * s ∈ ray_coeffHom.range := by
  rw [← ray_mem_satSubring ray_coeffHom Polynomial.X ray_X_mem_range_coeffHom]
  have hCC : ∀ r : ℚ, (Polynomial.C (Polynomial.C r) : ℚ[X][X]) ∈
      ray_satSubring ray_coeffHom Polynomial.X ray_X_mem_range_coeffHom := fun r ↦
    ⟨0, by rw [pow_zero, one_mul]; exact ⟨MvPolynomial.C r, by simp [ray_coeffHom]⟩⟩
  have hCX : (Polynomial.C Polynomial.X : ℚ[X][X]) ∈
      ray_satSubring ray_coeffHom Polynomial.X ray_X_mem_range_coeffHom :=
    ⟨1, ⟨MvPolynomial.X 1, by rw [pow_one, mul_comm]; simp [ray_coeffHom]⟩⟩
  have hX : (Polynomial.X : ℚ[X][X]) ∈
      ray_satSubring ray_coeffHom Polynomial.X ray_X_mem_range_coeffHom :=
    ⟨0, by rw [pow_zero, one_mul]; exact ray_X_mem_range_coeffHom⟩
  have hC : ∀ a : ℚ[X], (Polynomial.C a : ℚ[X][X]) ∈
      ray_satSubring ray_coeffHom Polynomial.X ray_X_mem_range_coeffHom := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact hCC r
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial n r h =>
      have hmul : (Polynomial.C (Polynomial.C r * Polynomial.X ^ (n + 1)) : ℚ[X][X]) =
          Polynomial.C (Polynomial.C r * Polynomial.X ^ n) * Polynomial.C Polynomial.X := by
        rw [← map_mul, pow_succ, mul_assoc]
      rw [hmul]
      exact mul_mem h hCX
  induction s using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    exact mul_mem h hX

/-- Every polynomial in the jet variables with coefficients in `ℚ[c][q]` becomes, after
multiplication by a power of `q`, the image of one with coefficients in `ℚ[q, u]`. -/
theorem ray_exists_pow_mul_eq_map (P : MvPolynomial ℕ ℚ[X][X]) :
    ∃ (D : ℕ) (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℚ)),
      MvPolynomial.map ray_coeffHom Q = MvPolynomial.C (Polynomial.X ^ D) * P := by
  have hX0 : ∀ E : ℕ, ray_coeffHom (MvPolynomial.X 0 ^ E) = Polynomial.X ^ E := fun E ↦ by
    simp [ray_coeffHom]
  induction P using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨D, hD⟩ := ray_exists_pow_mul_mem_range s
    obtain ⟨t, ht⟩ := RingHom.mem_range.mp hD
    exact ⟨D, MvPolynomial.C t, by rw [MvPolynomial.map_C, ht, map_mul]⟩
  | add p q hp hq =>
    obtain ⟨D, Q, hQ⟩ := hp
    obtain ⟨E, Q', hQ'⟩ := hq
    refine ⟨D + E, MvPolynomial.C (MvPolynomial.X 0 ^ E) * Q +
      MvPolynomial.C (MvPolynomial.X 0 ^ D) * Q', ?_⟩
    rw [map_add, map_mul, map_mul, hQ, hQ', MvPolynomial.map_C, MvPolynomial.map_C, hX0, hX0,
      pow_add, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨D, Q, hQ⟩ := hp
    exact ⟨D, Q * MvPolynomial.X i, by rw [map_mul, hQ, MvPolynomial.map_X, mul_assoc]⟩

/-- The square of coefficient rings behind C28: a polynomial in `q, u`, restricted to the generic
ray as a polynomial and then read in `ℚ(c)⟦q⟧`, is its generic ray restriction as a series. -/
theorem ray_coeffHom_square :
    (RingHom.id (RatFunc ℚ)⟦X⟧).comp
      (((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
        (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ)))).comp ray_coeffHom) =
      ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ))).comp rayGenericHom).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_rat
      (((RingHom.id (RatFunc ℚ)⟦X⟧).comp
        (((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
          (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ)))).comp ray_coeffHom)).comp
            MvPolynomial.C)
      ((((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ))).comp rayGenericHom).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))).comp
          MvPolynomial.C)) r
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, RingHom.coe_comp, Function.comp_apply, ray_coeffHom,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Polynomial.coe_mapRingHom,
        Polynomial.map_X, spread_algebraMap_coe, Polynomial.coe_X, RingHom.id_apply,
        spread_algebraMap_mvCoe, MvPolynomial.coe_X, rayGenericHom_X_zero, PowerSeries.map_X]
    · simp only [Fin.mk_one, RingHom.coe_comp, Function.comp_apply, ray_coeffHom,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
        Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        spread_algebraMap_coe, Polynomial.coe_C, Polynomial.coe_X,
        RingHom.id_apply, spread_algebraMap_mvCoe, MvPolynomial.coe_X, rayGenericHom_X_one,
        map_mul, PowerSeries.map_C, PowerSeries.map_X]

/-- **The generic form of C28.** The generic ray series `F(q, c q)`, as a power series over
`ℚ(c)`, satisfies no algebraic differential equation over `ℚ(c)[q]`. -/
theorem rayGeneric_no_ADE (P₀ : MvPolynomial ℕ (RatFunc ℚ)[X])
    (h : MvPolynomial.aeval (fun k ↦ spread_iterDeriv k
      (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) rayGeneric)) P₀ = 0) : P₀ = 0 := by
  by_contra hP₀
  obtain ⟨P₁, hP₁, h₁⟩ := spread_reduce (R := ℚ[X])
    (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) rayGeneric) P₀ hP₀ h
  obtain ⟨D, Q, hQ⟩ := ray_exists_pow_mul_eq_map P₁
  have hinj : Function.Injective
      ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ))).comp rayGenericHom) := by
    rw [RingHom.coe_comp]
    exact (PowerSeries.map_injective _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).comp
      rayGenericHom_injective
  have hQ0 : Q = 0 := by
    apply ray_no_relation_euler
    refine spread_transfer _ _ ray_coeffHom (RingHom.id _)
      ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ))).comp rayGenericHom) hinj
      ray_coeffHom_square (fun k ↦ spread_iterTheta k
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) rayGeneric)) _ ?_ Q ?_
    · intro k
      rw [RingHom.id_apply, RingHom.comp_apply, rayGenericHom_iterEuler, ← spread_iterTheta_map,
        rayGeneric]
    · rw [hQ, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, h₁, mul_zero]
  rw [hQ0, map_zero] at hQ
  have hC : (MvPolynomial.C (Polynomial.X ^ D) : MvPolynomial ℕ ℚ[X][X]) ≠ 0 := by
    intro hz
    exact pow_ne_zero D Polynomial.X_ne_zero (MvPolynomial.C_eq_zero.mp hz)
  exact mul_ne_zero hC hP₁ hQ.symm

end

end Ising3D
