import Ising.Shared.LowTemperature.Expansion.CorExp
import Ising.Shared.Consequences.DifferentialEquations.Specialization

/-!
# The low-temperature obstruction: transcendental slices (`LT-TRANSCENDENTAL-SLICES`)

Let `G ∈ ℚ⟦q, u⟧` have polynomial `u`-layers, `[q^a uᵐ] G = 0` for `a > D(m)`, and suppose that
its image in `ℂ⟦q, u⟧` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`. Then
for every `q₀ ∈ ℂ` transcendental over `ℚ` the slice `G(q₀, u)` satisfies no algebraic
differential equation over `ℂ(u)`, for the ordinary and for the Euler derivative.

Proof (spreading out `q₀`, as for C27 in `ChallengeSpecNoADE.lean`). Write `a_m(q) ∈ ℚ[q]` for the
layers and `𝒯 = Σ_m a_m uᵐ ∈ ℚ(q)⟦u⟧`. Since `q₀` is transcendental, `q ↦ q₀` extends to a field
embedding `φ : ℚ(q) → ℂ` (`spread_exists_embedding`), and the slice is the base change `φ(𝒯)`.
A relation over `ℂ[u]` descends to a nonzero relation over `ℚ(q)[u]` by a `ℚ(q)`-linear
functional `ℂ → ℚ(q)` (lemma A, `spread_descent`), which becomes, after clearing denominators
(and passing to Euler jets in the ordinary case, `spread_reduce`), a nonzero polynomial with
coefficients in `ℚ[q][u]` vanishing on the Euler jets `θ^k 𝒯`. Inside `ℚ⸨q⸩⟦u⟧` the series `𝒯`
is the image of `G` under the injective homomorphism `spread_layerHom`, which intertwines `θ` and
`δ = u ∂_u` (`spread_transfer`); so a nonzero polynomial with coefficients in `ℚ[q, u]` vanishes on
the `δ^k G`, and its complexification contradicts the hypothesis.

This replaces the finite-minor formulation of the source (`LT-FINITE-MINOR`): the linear
functional of lemma A plays the role of the nonzero minor `Δ(q)`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- **No rational relation.** If the image of `G` in `ℂ⟦q, u⟧` satisfies no algebraic
differential equation in `u`, no nonzero polynomial with coefficients in `ℚ[q, u]` vanishes on the
Euler jets `δ^k G` over `ℚ`. -/
theorem lowTC_no_relation_rat (G : MvPowerSeries (Fin 2) ℚ)
    (hG : ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) G))
    (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℚ))
    (hQ : MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))
      (fun k ↦ spread_mixedJet G k 0) Q = 0) : Q = 0 := by
  by_contra hne
  have hinj : Function.Injective
      (MvPolynomial.map (σ := ℕ) (MvPolynomial.map (σ := Fin 2) (algebraMap ℚ ℂ))) :=
    MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective)
  refine hG ⟨MvPolynomial.map (MvPolynomial.map (algebraMap ℚ ℂ)) Q, fun h0 ↦ hne (hinj ?_), ?_⟩
  · rw [h0, map_zero]
  have hcoef : (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).comp
      (MvPolynomial.map (algebraMap ℚ ℂ)) =
      (MvPowerSeries.map (algebraMap ℚ ℂ)).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat
        (((algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).comp
          (MvPolynomial.map (algebraMap ℚ ℂ))).comp MvPolynomial.C)
        (((MvPowerSeries.map (algebraMap ℚ ℂ)).comp
          (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))).comp
            MvPolynomial.C)) r
    · intro i
      simp [spread_algebraMap_mvCoe]
  have hjet : (fun a : ℕ ↦ mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) G) a 0) =
      ⇑(MvPowerSeries.map (algebraMap ℚ ℂ)) ∘ fun k : ℕ ↦ spread_mixedJet G k 0 := by
    funext a
    rw [Function.comp_apply, ← spread_mixedJet_map, spread_mixedJet_complex]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcoef, hjet,
    ← MvPolynomial.eval₂_comp_left, hQ, map_zero]

/-- The layer polynomial `Σ_{a ≤ D} [q^a uᵐ] G · q^a ∈ ℚ[q]`. -/
def lowTC_layerPoly (G : MvPowerSeries (Fin 2) ℚ) (D m : ℕ) : ℚ[X] :=
  ∑ a ∈ Finset.range (D + 1), Polynomial.monomial a (MvPowerSeries.coeff (lowT_mono a m) G)

/-- If `[q^a uᵐ] G = 0` for `a > D`, the layer polynomial has the coefficients `[q^a uᵐ] G`. -/
theorem lowTC_layerPoly_coeff (G : MvPowerSeries (Fin 2) ℚ) (D m : ℕ)
    (hD : ∀ a, D < a → MvPowerSeries.coeff (lowT_mono a m) G = 0) (a : ℕ) :
    (lowTC_layerPoly G D m).coeff a = MvPowerSeries.coeff (lowT_mono a m) G := by
  classical
  rw [lowTC_layerPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hD a (by rw [Finset.mem_range] at h; omega)]

/-- The layer polynomial is the `u`-layer `[uᵐ] G ∈ ℚ⟦q⟧`. -/
theorem lowTC_layerPoly_coe (G : MvPowerSeries (Fin 2) ℚ) (D m : ℕ)
    (hD : ∀ a, D < a → MvPowerSeries.coeff (lowT_mono a m) G = 0) :
    ((lowTC_layerPoly G D m : ℚ[X]) : ℚ⟦X⟧) = uLayer m G := by
  ext a
  have hmono : lowT_mono a m = Finsupp.equivFunOnFinite.symm ![a, m] := by
    ext i
    fin_cases i <;> simp [lowT_mono]
  rw [Polynomial.coeff_coe, coeff_uLayer, lowTC_layerPoly_coeff G D m hD, hmono]

/-- The generic slice `𝒯 = Σ_m a_m(q) uᵐ ∈ ℚ(q)⟦u⟧`. -/
def lowTC_generic (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ) : (RatFunc ℚ)⟦X⟧ :=
  PowerSeries.mk fun m ↦ algebraMap ℚ[X] (RatFunc ℚ) (lowTC_layerPoly G (D m) m)

open scoped RatFunc in
/-- In `ℚ⸨q⸩⟦u⟧` the generic slice is the image of `G` under `spread_layerHom`. -/
theorem lowTC_generic_laurent (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0) :
    PowerSeries.map (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)) (lowTC_generic G D) =
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (spread_layerHom G) := by
  ext m : 1
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, lowTC_generic, PowerSeries.coeff_mk,
    spread_coeff_layerHom, ← lowTC_layerPoly_coe G (D m) m (hD m)]
  exact (RatFunc.coe_coe _).symm

open scoped RatFunc in
/-- **The generic slice.** No nonzero polynomial with coefficients in `ℚ[q][u]` vanishes on the
Euler jets `θ^k 𝒯` of the generic slice. -/
theorem lowTC_generic_no_relation (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hG : ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) G))
    (P₁ : MvPolynomial ℕ ℚ[X][X])
    (h₁ : MvPolynomial.eval₂ ((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
        (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ))))
      (fun k ↦ spread_iterTheta k (lowTC_generic G D)) P₁ = 0) : P₁ = 0 := by
  obtain ⟨Q, hQ⟩ := MvPolynomial.map_surjective _ spread_specCoeff_surjective P₁
  have hinj : Function.Injective
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp (spread_layerHom (A := ℚ))) := by
    rw [RingHom.coe_comp]
    exact (PowerSeries.map_injective _ HahnSeries.ofPowerSeries_injective).comp
      spread_layerHom_injective
  have hQ0 : Q = 0 := by
    apply lowTC_no_relation_rat G hG
    refine spread_transfer _ _ spread_specCoeff
      (PowerSeries.map (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)))
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp spread_layerHom) hinj
      spread_specCoeff_square (fun k ↦ spread_iterTheta k (lowTC_generic G D)) _ ?_ Q
      (by rw [hQ]; exact h₁)
    intro k
    rw [RingHom.comp_apply, spread_layerHom_mixedJet, ← spread_iterTheta_map,
      ← spread_iterTheta_map, lowTC_generic_laurent G D hD]
  rw [← hQ, hQ0, map_zero]

/-- The coefficients of the slice are finite sums: `[uᵐ] G(q₀, u) = Σ_{a ≤ D(m)} [q^a uᵐ] G q₀^a`.
-/
theorem lowTC_evalSlice_coeff (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0) (q₀ : ℂ) (m : ℕ) :
    PowerSeries.coeff m (lowTC_evalSlice G q₀) = ∑ a ∈ Finset.range (D m + 1),
      ((MvPowerSeries.coeff (lowT_mono a m) G : ℚ) : ℂ) * q₀ ^ a := by
  rw [lowTC_evalSlice, PowerSeries.coeff_mk]
  refine tsum_eq_sum fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  rw [hD m a (by omega), Rat.cast_zero, zero_mul]

/-- The slice at `q₀` is the base change of the generic slice along an embedding `φ : ℚ(q) → ℂ`
extending `q ↦ q₀`. -/
theorem lowTC_evalSlice_eq_map (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0) (q₀ : ℂ)
    (φ : RatFunc ℚ →+* ℂ)
    (hφ : ∀ p : ℚ[X], φ (algebraMap ℚ[X] (RatFunc ℚ) p) = Polynomial.aeval q₀ p) :
    lowTC_evalSlice G q₀ = PowerSeries.map φ (lowTC_generic G D) := by
  ext m
  rw [lowTC_evalSlice_coeff G D hD, PowerSeries.coeff_map, lowTC_generic, PowerSeries.coeff_mk,
    hφ, lowTC_layerPoly, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.aeval_monomial, eq_ratCast]

/-- **Slices, ordinary derivative.** For transcendental `q₀`, `G(q₀, u)` satisfies no algebraic
differential equation over `ℂ(u)`. -/
theorem lowTC_evalSlice_not_ADE (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hG : ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) G)) (q₀ : ℂ)
    (hq₀ : Transcendental ℚ q₀) : ¬ SatisfiesADE (lowTC_evalSlice G q₀) := by
  intro hADE
  obtain ⟨φ, hφ, -⟩ := spread_exists_embedding q₀ hq₀
  rw [lowTC_evalSlice_eq_map G D hD q₀ φ hφ] at hADE
  obtain ⟨P₀, hP₀, h₀⟩ := spread_descent_complex φ _ hADE
  obtain ⟨P₁, hP₁, h₁⟩ := spread_reduce (R := ℚ[X]) _ P₀ hP₀ h₀
  exact hP₁ (lowTC_generic_no_relation G D hD hG P₁ h₁)

/-- **Slices, Euler derivative.** For transcendental `q₀`, `G(q₀, u)` satisfies no algebraic
differential equation in `θ = u d/du` over `ℂ(u)`. -/
theorem lowTC_evalSlice_not_ADEEuler (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hG : ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) G)) (q₀ : ℂ)
    (hq₀ : Transcendental ℚ q₀) : ¬ lowTC_SatisfiesADEEuler (lowTC_evalSlice G q₀) := by
  rintro ⟨P, hP0, hP⟩
  obtain ⟨φ, hφ, -⟩ := spread_exists_embedding q₀ hq₀
  rw [lowTC_evalSlice_eq_map G D hD q₀ φ hφ] at hP
  let _ : Algebra (RatFunc ℚ) ℂ := φ.toAlgebra
  have hJ : (fun k ↦ PowerSeries.map (algebraMap (RatFunc ℚ) ℂ)
      (spread_iterTheta k (lowTC_generic G D))) =
      fun k ↦ spread_iterTheta k (PowerSeries.map φ (lowTC_generic G D)) := by
    funext k
    rw [spread_iterTheta_map]
    rfl
  obtain ⟨P₀, hP₀, h₀⟩ := spread_descent (fun k ↦ spread_iterTheta k (lowTC_generic G D)) P hP0
    (by rw [hJ]; exact hP)
  obtain ⟨d, P₁, hd, hP₁⟩ := spread_clear_denominators (R := ℚ[X]) P₀
  have hne : P₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP₁
    have hd' : algebraMap ℚ[X] (RatFunc ℚ) d ≠ 0 := fun hz ↦
      hd (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (hz.trans (map_zero _).symm))
    have hC : (MvPolynomial.C (Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) d)) :
        MvPolynomial ℕ (RatFunc ℚ)[X]) ≠ 0 := by
      intro hz
      exact hd' (Polynomial.C_eq_zero.mp (MvPolynomial.C_eq_zero.mp hz))
    exact mul_ne_zero hC hP₀ hP₁.symm
  refine hne (lowTC_generic_no_relation G D hD hG P₁ ?_)
  rw [← MvPolynomial.eval₂_map, hP₁, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    ← MvPolynomial.aeval_def, h₀, mul_zero]

/-! ## One-variable conventions -/

/-- An algebraic differential equation over `ℂ(u)` in `d/du` gives one in `θ = u d/du`. -/
theorem lowTC_ADEEuler_of_ADE (S : ℂ⟦X⟧) (h : SatisfiesADE S) : lowTC_SatisfiesADEEuler S := by
  obtain ⟨P, hP0, hP⟩ := h
  exact spread_theta_of_deriv S P hP0 hP

/-- An algebraic differential equation in `θ` for `θ^j S` gives one for `S`. -/
theorem lowTC_ADEEuler_of_iterTheta (S : ℂ⟦X⟧) (j : ℕ)
    (h : lowTC_SatisfiesADEEuler (spread_iterTheta j S)) : lowTC_SatisfiesADEEuler S := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨MvPolynomial.rename (· + j) P, fun h0 ↦ hP0 ?_, ?_⟩
  · exact MvPolynomial.rename_injective _ (add_left_injective j) (by rw [h0, map_zero])
  · rw [MvPolynomial.aeval_rename]
    convert hP using 3
    funext k
    simp only [Function.comp_apply, spread_iterTheta]
    rw [Function.iterate_add_apply]

end

end Ising3D
