import Ising.PaperII.DifferentialAlgebra.Layers.Definitions

set_option autoImplicit false

/-!
# Paper II, Appendix I: the forms of differential algebraicity and changes of constants

For a power series `G ∈ E⟦X⟧` and the derivation `d/dX` (App. I l.73-83):

* `p2Q_DAlgField_iff`: over a field `E`, the paper's field form (a nonzero polynomial over
  `E(X)` vanishing on the jet inside `E((X))`) is the cleared-denominator form `p2Q_DAlg`;
* `p2Q_DAlg_iff_fin`: the cleared form with finitely many jet variables `Y_0, …, Y_r` ("for
  every finite `r`", thm:magnetic-transcendence);
* `p2Q_DAlg_map`, `p2Q_DAlg_of_map`, `p2Q_DAlg_map_iff`: extension and descent of the field of
  constants (the linear-functional form of the minor argument of cor:fieldext, library
  `spread_descent`);
* `p2Q_DAlg_fraction_iff`, `p2Q_DAlgField_fraction_iff`: clearing the denominators of the
  constants: over a domain `R` with fraction field `K`, coefficients in `R[X]` are as general
  as coefficients in `K(X)`. With `R = ℂ⟦y⟧`, `K = ℂ((y))` this is the step "clear
  denominators and negative powers of `y`" of the proof of lem:degreegap;
* `p2Q_DAlg_of_dfinite`: a D-finite series is differentially algebraic (App. I l.77-81).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## Jets -/

/-- The jet of a derivative is the shifted jet. -/
theorem p2Q_iterDeriv_derivative {E : Type*} [CommRing E] (k : ℕ) (G : E⟦X⟧) :
    spread_iterDeriv k (PowerSeries.derivative G) = spread_iterDeriv (k + 1) G := by
  rw [spread_iterDeriv, spread_iterDeriv, Function.iterate_succ_apply]

/-- Derivatives are additive. -/
theorem p2Q_iterDeriv_add {E : Type*} [CommRing E] (k : ℕ) (G H : E⟦X⟧) :
    spread_iterDeriv k (G + H) = spread_iterDeriv k G + spread_iterDeriv k H := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spread_iterDeriv_succ, spread_iterDeriv_succ, spread_iterDeriv_succ, ih,
      map_add]

/-- Derivatives of a difference. -/
theorem p2Q_iterDeriv_sub {E : Type*} [CommRing E] (k : ℕ) (G H : E⟦X⟧) :
    spread_iterDeriv k (G - H) = spread_iterDeriv k G - spread_iterDeriv k H := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spread_iterDeriv_succ, spread_iterDeriv_succ, spread_iterDeriv_succ, ih,
      map_sub]

/-- The structure map `E[X] → E⟦X⟧` commutes with a change of the coefficient ring. -/
theorem p2Q_algebraMap_comp_map {E F : Type*} [CommRing E] [CommRing F] (φ : E →+* F) :
    (algebraMap F[X] F⟦X⟧).comp (Polynomial.mapRingHom φ) =
      (PowerSeries.map φ).comp (algebraMap E[X] E⟦X⟧) := by
  refine RingHom.ext fun p ↦ ?_
  simp only [RingHom.comp_apply, spread_algebraMap_coe, Polynomial.coe_mapRingHom]
  ext n
  simp [Polynomial.coeff_coe]

/-- Evaluating the base change of a jet polynomial on the base change of a series. -/
theorem p2Q_aeval_map {E F : Type*} [CommRing E] [CommRing F] (φ : E →+* F) (G : E⟦X⟧)
    (P : MvPolynomial ℕ E[X]) :
    MvPolynomial.aeval (fun k ↦ spread_iterDeriv k (PowerSeries.map φ G))
        (MvPolynomial.map (Polynomial.mapRingHom φ) P) =
      PowerSeries.map φ (MvPolynomial.aeval (fun k ↦ spread_iterDeriv k G) P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, p2Q_algebraMap_comp_map,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  funext k
  exact spread_iterDeriv_map φ k G

/-! ## Finitely many jet variables -/

/-- **"For every finite `r`".** `G` is differentially algebraic if and only if for some `r` a
nonzero polynomial in `Y_0, …, Y_r` with coefficients in `E[X]` vanishes on
`(G, G', …, G^{(r)})`. -/
theorem p2Q_DAlg_iff_fin {E : Type*} [CommRing E] (G : E⟦X⟧) :
    p2Q_DAlg G ↔ ∃ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) E[X]), P ≠ 0 ∧
      MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i G) P = 0 := by
  classical
  constructor
  · rintro ⟨P, hP0, hP⟩
    obtain ⟨r, hr⟩ : ∃ r, ∀ k ∈ P.vars, k ≤ r := ⟨P.vars.sup id, fun k hk ↦
      Finset.le_sup (f := id) hk⟩
    obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P
      (Fin.val : Fin (r + 1) → ℕ) Fin.val_injective
      (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (hr k hk)⟩, rfl⟩)
    refine ⟨r, Q, fun h0 ↦ hP0 (by rw [h0, map_zero]), ?_⟩
    rw [MvPolynomial.aeval_rename] at hP
    exact hP
  · rintro ⟨r, P, hP0, hP⟩
    refine ⟨MvPolynomial.rename Fin.val P, fun h0 ↦ hP0
      (MvPolynomial.rename_injective _ Fin.val_injective (by rw [h0, map_zero])), ?_⟩
    rw [MvPolynomial.aeval_rename]
    exact hP

/-! ## Changes of the ring of constants -/

/-- **Extension of constants (easy direction).** Along an injective ring homomorphism a
differentially algebraic series stays differentially algebraic. -/
theorem p2Q_DAlg_map {E F : Type*} [CommRing E] [CommRing F] (φ : E →+* F)
    (hφ : Function.Injective φ) {G : E⟦X⟧} (h : p2Q_DAlg G) :
    p2Q_DAlg (PowerSeries.map φ G) := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨MvPolynomial.map (Polynomial.mapRingHom φ) P, fun h0 ↦ hP0 ?_, ?_⟩
  · exact MvPolynomial.map_injective _ (Polynomial.map_injective φ hφ) (by rw [h0, map_zero])
  · rw [p2Q_aeval_map, hP, map_zero]

/-- **Descent of constants** (cor:fieldext, proof; the linear functional `F → E` plays the
role of the nonzero minor). If the base change of `G ∈ E⟦X⟧` to a field `F ⊇ E` is
differentially algebraic over `F[X]`, then `G` is differentially algebraic over `E[X]`. -/
theorem p2Q_DAlg_of_map {E F : Type*} [Field E] [Field F] (φ : E →+* F) {G : E⟦X⟧}
    (h : p2Q_DAlg (PowerSeries.map φ G)) : p2Q_DAlg G := by
  obtain ⟨P, hP0, hP⟩ := h
  let _ : Algebra E F := φ.toAlgebra
  refine spread_descent (fun k ↦ spread_iterDeriv k G) P hP0 ?_
  have hJ : (fun k ↦ PowerSeries.map (algebraMap E F) (spread_iterDeriv k G)) =
      fun k ↦ spread_iterDeriv k (PowerSeries.map φ G) := by
    funext k
    exact (spread_iterDeriv_map φ k G).symm
  rw [hJ]
  exact hP

/-- Differential algebraicity does not depend on the field of constants. -/
theorem p2Q_DAlg_map_iff {E F : Type*} [Field E] [Field F] (φ : E →+* F) (G : E⟦X⟧) :
    p2Q_DAlg (PowerSeries.map φ G) ↔ p2Q_DAlg G :=
  ⟨p2Q_DAlg_of_map φ, p2Q_DAlg_map φ φ.injective⟩

/-- **Clearing the denominators of the constants.** Let `K` be the fraction field of the
domain `R` and `G ∈ R⟦X⟧`. Then `G` is differentially algebraic over `K[X]` if and only if it
is over `R[X]`. -/
theorem p2Q_DAlg_fraction_iff (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (G : R⟦X⟧) :
    p2Q_DAlg (PowerSeries.map (algebraMap R K) G) ↔ p2Q_DAlg G := by
  refine ⟨?_, p2Q_DAlg_map _ (IsFractionRing.injective R K)⟩
  rintro ⟨P₀, hP₀, h⟩
  obtain ⟨d, P₁, hd, hP₁⟩ := spread_clear_denominators (R := R) P₀
  refine ⟨P₁, fun h0 ↦ ?_, ?_⟩
  · rw [h0, map_zero] at hP₁
    rcases mul_eq_zero.mp hP₁.symm with h1 | h1
    · rw [MvPolynomial.C_eq_zero, Polynomial.C_eq_zero] at h1
      exact hd ((IsFractionRing.injective R K) (by rw [h1, map_zero]))
    · exact hP₀ h1
  · apply PowerSeries.map_injective _ (IsFractionRing.injective R K)
    rw [← p2Q_aeval_map, hP₁, map_mul, h, mul_zero, map_zero]

/-! ## The field form -/

/-- A polynomial with coefficients in the fraction field `K` of a domain `R` has a multiple
`d • P`, `0 ≠ d ∈ R`, with coefficients in `R`. -/
theorem p2Q_clear_denominators {σ R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P : MvPolynomial σ K) :
    ∃ (d : R) (Q : MvPolynomial σ R), d ≠ 0 ∧
      MvPolynomial.map (algebraMap R K) Q = MvPolynomial.C (algebraMap R K d) * P := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (P.support.image fun m ↦ P.coeff m)
  have hmem : MvPolynomial.C (algebraMap R K (b : R)) * P ∈
      Set.range (MvPolynomial.map (σ := σ) (algebraMap R K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, MvPolynomial.mem_coeffs_iff] at hc
    obtain ⟨m, hm, rfl⟩ := hc
    rw [MvPolynomial.coeff_C_mul]
    have hm' : m ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      rw [MvPolynomial.coeff_C_mul, h0, mul_zero] at hm
      exact hm rfl
    obtain ⟨r, hr⟩ := hb (P.coeff m) (Finset.mem_image_of_mem _ hm')
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨b, Q, nonZeroDivisors.coe_ne_zero b, hQ⟩

/-- Evaluation in `E((X))` of a jet polynomial with coefficients in `E[X]`. -/
theorem p2Q_eval₂_toLaurent_map {E : Type*} [Field E] (J : ℕ → E⟦X⟧)
    (P : MvPolynomial ℕ E[X]) :
    MvPolynomial.eval₂ (p2Q_toLaurent E) (fun k ↦ HahnSeries.ofPowerSeries ℤ E (J k))
        (MvPolynomial.map (algebraMap E[X] (RatFunc E)) P) =
      HahnSeries.ofPowerSeries ℤ E (MvPolynomial.aeval J P) := by
  rw [MvPolynomial.eval₂_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  simp only [RingHom.comp_apply, p2Q_toLaurent_algebraMap, spread_algebraMap_coe]

/-- **The field form is the cleared form.** Over a field `E`, a series `G ∈ E⟦X⟧` satisfies a
nonzero polynomial relation with coefficients in `E(X)` (read in `E((X))`) if and only if it
satisfies one with coefficients in `E[X]`. -/
theorem p2Q_DAlgField_iff {E : Type*} [Field E] (G : E⟦X⟧) :
    p2Q_DAlgField G ↔ p2Q_DAlg G := by
  constructor
  · rintro ⟨P, hP0, hP⟩
    obtain ⟨d, Q, hd, hQ⟩ := p2Q_clear_denominators (R := E[X]) P
    refine ⟨Q, fun h0 ↦ ?_, ?_⟩
    · rw [h0, map_zero] at hQ
      rcases mul_eq_zero.mp hQ.symm with h1 | h1
      · rw [MvPolynomial.C_eq_zero] at h1
        exact hd ((IsFractionRing.injective E[X] (RatFunc E)) (by rw [h1, map_zero]))
      · exact hP0 h1
    · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E)
      rw [← p2Q_eval₂_toLaurent_map, hQ, MvPolynomial.eval₂_mul, hP, mul_zero, map_zero]
  · rintro ⟨P, hP0, hP⟩
    refine ⟨MvPolynomial.map (algebraMap E[X] (RatFunc E)) P, fun h0 ↦ hP0 ?_, ?_⟩
    · exact MvPolynomial.map_injective _ (IsFractionRing.injective E[X] (RatFunc E))
        (by rw [h0, map_zero])
    · rw [p2Q_eval₂_toLaurent_map, hP, map_zero]

/-- **"For every finite `r`", field form.** `G` is differentially algebraic over `E(X)` if and
only if for some `r` a nonzero polynomial in `Y_0, …, Y_r` with coefficients in `E(X)` vanishes
on `(G, G', …, G^{(r)})`. -/
theorem p2Q_DAlgField_iff_fin {E : Type*} [Field E] (G : E⟦X⟧) :
    p2Q_DAlgField G ↔ ∃ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) (RatFunc E)), P ≠ 0 ∧
      MvPolynomial.eval₂ (p2Q_toLaurent E)
        (fun i : Fin (r + 1) ↦ HahnSeries.ofPowerSeries ℤ E (spread_iterDeriv i G)) P = 0 := by
  classical
  constructor
  · rintro ⟨P, hP0, hP⟩
    obtain ⟨r, hr⟩ : ∃ r, ∀ k ∈ P.vars, k ≤ r := ⟨P.vars.sup id, fun k hk ↦
      Finset.le_sup (f := id) hk⟩
    obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P
      (Fin.val : Fin (r + 1) → ℕ) Fin.val_injective
      (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (hr k hk)⟩, rfl⟩)
    refine ⟨r, Q, fun h0 ↦ hP0 (by rw [h0, map_zero]), ?_⟩
    rw [MvPolynomial.eval₂_rename] at hP
    exact hP
  · rintro ⟨r, P, hP0, hP⟩
    refine ⟨MvPolynomial.rename Fin.val P, fun h0 ↦ hP0
      (MvPolynomial.rename_injective _ Fin.val_injective (by rw [h0, map_zero])), ?_⟩
    rw [MvPolynomial.eval₂_rename]
    exact hP

/-- **Field form over a fraction field.** Let `K` be the fraction field of the domain `R` and
`G ∈ R⟦X⟧`. A nonzero polynomial relation with coefficients in `K(X)` for the jet of `G`
exists if and only if one with coefficients in `R[X]` does. (For `R = ℂ⟦y⟧`: the base field is
`ℂ((y))(X)` and the cleared coefficients lie in `ℂ⟦y⟧[X]`.) -/
theorem p2Q_DAlgField_fraction_iff (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (G : R⟦X⟧) :
    p2Q_DAlgField (PowerSeries.map (algebraMap R K) G) ↔ p2Q_DAlg G :=
  (p2Q_DAlgField_iff _).trans (p2Q_DAlg_fraction_iff R K G)

/-! ## D-finite series -/

/-- **D-finite implies differentially algebraic** (App. I l.77-81). A nontrivial linear
differential equation `Σ_{j ≤ r} p_j G^{(j)} = 0` with polynomial coefficients is an algebraic
differential equation. -/
theorem p2Q_DAlg_of_dfinite {E : Type*} [CommRing E] (G : E⟦X⟧) (r : ℕ)
    (p : Fin (r + 1) → E[X]) (hp : p ≠ 0)
    (h : ∑ j : Fin (r + 1), (p j : E⟦X⟧) * spread_iterDeriv j G = 0) : p2Q_DAlg G := by
  classical
  rw [p2Q_DAlg_iff_fin]
  refine ⟨r, ∑ j : Fin (r + 1), MvPolynomial.C (p j) * MvPolynomial.X j, fun h0 ↦ hp ?_, ?_⟩
  · funext j
    have hc := congrArg (fun q : MvPolynomial (Fin (r + 1)) E[X] ↦
      q.coeff (Finsupp.single j 1)) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] at hc
    simpa using hc
  · rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, spread_algebraMap_coe]

end

end Ising3D
