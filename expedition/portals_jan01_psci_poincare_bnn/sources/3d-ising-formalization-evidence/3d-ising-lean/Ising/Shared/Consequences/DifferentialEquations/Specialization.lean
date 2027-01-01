import Ising.Shared.Anisotropic.Reduction.LayerHom

/-!
# No algebraic differential equation for `F(q₀, u)`: statement C27 of `Challenge_full.lean`

For transcendental `q₀` the specialisation `F(q₀, u) = Σ_n T_n(q₀) uⁿ` of the equal-transverse
germ satisfies no algebraic differential equation over `ℂ(u)`.

The proof is a reduction to C23 (`equalTransverse_no_ADE`) by spreading out `q₀`. Since `q₀` is
transcendental, `q ↦ q₀` is a field embedding `φ : ℚ(q) → ℂ`, and the specialised series is the
base change along `φ` of `𝒯 = Σ_n T_n uⁿ ∈ ℚ(q)⟦u⟧`. By lemma A (`spread_descent_complex`) an
equation over `ℂ[u]` descends to one over `ℚ(q)[u]`; `spread_reduce` turns it into a non-zero
polynomial with coefficients in `ℚ[q][u]` vanishing on the Euler jets `θ^k 𝒯`, `θ = u d/du`.
Inside `ℚ⸨q⸩⟦u⟧` the series `𝒯` is the image of `F` under the injective ring homomorphism
`spread_layerHom`, which intertwines `θ` with `δ = u ∂_u`: the polynomial vanishes on the jets
`δ^k F` (`spread_transfer`), contradicting `spread_no_relation_delta`.
-/

open scoped Polynomial PowerSeries LaurentSeries RatFunc

namespace Ising3D

noncomputable section

/-- The identification `ℚ[q, u] → ℚ[q][u]`: the inner variable is `q`, the outer one `u`. -/
def spread_specCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ[X][X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]

/-- `spread_specCoeff` is surjective. -/
theorem spread_specCoeff_surjective : Function.Surjective spread_specCoeff := by
  have hC : ∀ a : ℚ[X], Polynomial.C a ∈ spread_specCoeff.range := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact ⟨MvPolynomial.C r, by simp [spread_specCoeff]⟩
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial n r h =>
      have hmul : (Polynomial.C (Polynomial.C r * Polynomial.X ^ (n + 1)) : ℚ[X][X]) =
          Polynomial.C (Polynomial.C r * Polynomial.X ^ n) * Polynomial.C Polynomial.X := by
        rw [← map_mul, pow_succ, mul_assoc]
      rw [hmul]
      exact mul_mem h ⟨MvPolynomial.X 0, by simp [spread_specCoeff]⟩
  intro s
  rw [← RingHom.mem_range]
  induction s using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    exact mul_mem h ⟨MvPolynomial.X 1, by simp [spread_specCoeff]⟩

/-- The square of coefficient rings behind C27: a polynomial in `q, u`, read in `ℚ(q)⟦u⟧` and
then in `ℚ⸨q⸩⟦u⟧`, is its image under `spread_layerHom`. -/
theorem spread_specCoeff_square :
    (PowerSeries.map (algebraMap (RatFunc ℚ) ℚ⸨X⸩)).comp
      (((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
        (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ)))).comp spread_specCoeff) =
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp spread_layerHom).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_rat
      (((PowerSeries.map (algebraMap (RatFunc ℚ) ℚ⸨X⸩)).comp
        (((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
          (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ)))).comp spread_specCoeff)).comp
            MvPolynomial.C)
      ((((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp spread_layerHom).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))).comp
          MvPolynomial.C)) r
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, RingHom.coe_comp, Function.comp_apply, spread_specCoeff,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Polynomial.coe_mapRingHom,
        Polynomial.map_C, spread_algebraMap_coe, Polynomial.coe_C, PowerSeries.map_C,
        spread_algebraMap_mvCoe, MvPolynomial.coe_X, spread_layerHom_X_zero,
        RatFunc.algebraMap_X, RatFunc.coe_X, PowerSeries.coe_X]
    · simp only [Fin.mk_one, RingHom.coe_comp, Function.comp_apply, spread_specCoeff,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
        Polynomial.coe_mapRingHom, Polynomial.map_X, spread_algebraMap_coe, Polynomial.coe_X,
        PowerSeries.map_X, spread_algebraMap_mvCoe, MvPolynomial.coe_X, spread_layerHom_X_one]

/-- **The generic form of C27.** The series `Σ_n T_n uⁿ` over `ℚ(q)` satisfies no algebraic
differential equation over `ℚ(q)[u]`. -/
theorem spread_spec_generic_no_ADE (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (P₀ : MvPolynomial ℕ (RatFunc ℚ)[X])
    (h : MvPolynomial.aeval (fun k ↦ spread_iterDeriv k (PowerSeries.mk T)) P₀ = 0) :
    P₀ = 0 := by
  by_contra hP₀
  obtain ⟨P₁, hP₁, h₁⟩ := spread_reduce (R := ℚ[X]) (PowerSeries.mk T) P₀ hP₀ h
  obtain ⟨Q, hQ⟩ := MvPolynomial.map_surjective _ spread_specCoeff_surjective P₁
  apply hP₁
  have hinj : Function.Injective
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp
        (spread_layerHom (A := ℚ))) := by
    rw [RingHom.coe_comp]
    exact (PowerSeries.map_injective _ HahnSeries.ofPowerSeries_injective).comp
      spread_layerHom_injective
  have hQ0 : Q = 0 := by
    apply spread_no_relation_delta
    refine spread_transfer _ _ spread_specCoeff
      (PowerSeries.map (algebraMap (RatFunc ℚ) ℚ⸨X⸩))
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp spread_layerHom) hinj
      spread_specCoeff_square (fun k ↦ spread_iterTheta k (PowerSeries.mk T)) _ ?_ Q
      (by rw [hQ]; exact h₁)
    intro k
    rw [RingHom.comp_apply, spread_layerHom_mixedJet, ← spread_iterTheta_map,
      ← spread_iterTheta_map, spread_layerHom_equalTransverse]
    congr 1
    ext n : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    exact hT n
  rw [← hQ, hQ0, map_zero]

/-- **C27** (Theorem A45 (N2)): for every transcendental `q₀` the formal specialization
`F(q₀, u) = Σ_n T_n(q₀) uⁿ` satisfies no algebraic ODE over `ℂ(u)`. Here `T n ∈ ℚ(q)` is the
rational function whose expansion is the coefficient of `uⁿ` in `F`. -/
theorem equalTransverse_specialization_no_ADE (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (PowerSeries.mk fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n)) := by
  intro hADE
  obtain ⟨φ, -, hφ⟩ := spread_exists_embedding q₀ hq₀
  have hmk : (PowerSeries.mk fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n)) =
      PowerSeries.map φ (PowerSeries.mk T) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, hφ]
  rw [hmk] at hADE
  obtain ⟨P₀, hP₀, h₀⟩ := spread_descent_complex φ (PowerSeries.mk T) hADE
  exact hP₀ (spread_spec_generic_no_ADE T hT P₀ h₀)

end

end Ising3D
