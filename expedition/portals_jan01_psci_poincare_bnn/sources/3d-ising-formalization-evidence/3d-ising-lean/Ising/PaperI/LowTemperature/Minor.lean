import Ising.PaperI.LowTemperature.Jet

/-!
# The finite-minor argument on the low-temperature free energy (audit entry LSp)

`manuscript/ising_obstructions_combined.tex`, l.1329-1335 (proof of Corollary `lt:cor:slices`).
The general lemmas of `CombQIMinor.lean` (`combQI_exists_minor`,
`combQI_aeval_ne_zero_of_transcendental`) are instantiated here on the objects of the tex.

* `combQ2L_series`: the reduced low-temperature pressure `𝓕_LT = Σ_m A_m(Q) V^m` as a power
  series in `V` with coefficients `A_m ∈ ℚ[Q]` (the `Q`-layers of the formal series
  `lowT_freeEnergy`, polynomials of degree at most `d(m)`; `combQ2L_series_coeff`). Its
  coefficientwise specialisation at `Q = Q₀` is the slice `lowTC_slice Q₀`
  (`combQ2L_series_specialize`).
* The family of the tex is `V^i ∏_j (δ^j 𝓕_LT)^{e_j}`, i.e.
  `combQ2L_jetMonomial combQ2L_series (i, e)` (`CombQ2LJet.lean`), with coefficients in `ℚ[Q]`.
* `combQ2L_generic_linearIndependent`: "before specialization, the corresponding expressions
  are linearly independent over `ℂ(Q)`" - in `ℂ(Q)⟦V⟧`, as the tex states it; equivalently no
  nonzero polynomial with coefficients in `ℂ(Q)[V]` vanishes on the jets
  (`combQ2L_generic_no_relation`). `combQ2L_generic_linearIndependent_rat` is the same over
  `ℚ(Q)`.
* `combQ2L_minor s r = Δ(Q) ∈ ℚ[Q]`: the determinant of the rows `r_1, …, r_n` of the
  coefficient matrix `([V^N] μ_k)_{N ≥ 0, k}` of finitely many expressions `μ_k = s k`.
  `combQ2L_exists_minor`: for distinct expressions some rows give `Δ(Q) ≠ 0`
  (`combQI_exists_minor` applied to the columns of this matrix over `ℚ(Q)`).
* `combQ2L_minor_aeval`, `combQ2L_coeff_specialize`: evaluation at `Q₀` commutes with
  coefficient extraction, so `Δ(Q₀)` is the same minor of the specialised expressions
  `V^i ∏_j (θ^j 𝓕_LT(Q₀, V))^{e_j}`; `combQ2L_minor_ne_zero_at`: `Δ(Q₀) ≠ 0` for transcendental
  `Q₀`.
* `combQ2L_minor_row_zero`: a nonzero minor containing the constant expression uses the row
  `N = 0` ("the row `N = 0` is retained, in particular when the constant monomial occurs").
* `combQ2L_slice_linearIndependent`, `combQ2L_slice_not_ADE`: for transcendental `Q₀` the
  specialised expressions are linearly independent over `ℂ`, so `𝓕_LT(Q₀, V)` satisfies no
  algebraic differential equation over `ℂ(V)` - the conclusion of the paragraph, obtained here
  through the minor (the library's earlier proof `lowTC_slice_not_ADE` is by base change).

Order of the proof. The independence over `ℚ(Q)` comes from the formal theorem
(`lowTC_generic_no_relation`, i.e. `lt:thm:main` transported to `ℚ(Q)⟦V⟧`) through the
dictionary `combQ2L_linearIndependent_iff`; it gives the minor; the minor gives the independence
after every ring homomorphism `ℚ[Q] → K` that does not kill it (`combQ2L_linearIndependent_map`)
- the inclusion into `ℂ(Q)` and the evaluation at a transcendental `Q₀`.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The reduced low-temperature pressure `𝓕_LT = Σ_m A_m(Q) V^m` as a power series in `V` with
coefficients in `ℚ[Q]`: `A_m(Q) = Σ_{a ≤ d(m)} [Q^a V^m] 𝓕_LT · Q^a`. -/
def combQ2L_series : PowerSeries ℚ[X] :=
  PowerSeries.mk fun m ↦ lowTC_layerPoly lowT_freeEnergy (lowT_d m) m

/-- The coefficient of `Q^a` in `A_m(Q) = [V^m] 𝓕_LT` is the coefficient of `Q^a V^m` in the
formal reduced pressure `lowT_freeEnergy` (for every `a`: the latter vanishes for
`a > d(m)`). -/
theorem combQ2L_series_coeff (m a : ℕ) :
    (PowerSeries.coeff m combQ2L_series).coeff a =
      MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy := by
  rw [combQ2L_series, PowerSeries.coeff_mk]
  exact lowTC_layerPoly_coeff _ _ _ (lowTC_freeEnergy_van m) a

/-- Over `ℚ(Q)` the series is the generic slice `lowTC_generic` of `LowTCorSlice.lean`. -/
theorem combQ2L_series_map_ratFunc :
    PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) combQ2L_series =
      lowTC_generic lowT_freeEnergy lowT_d := by
  ext m
  rw [PowerSeries.coeff_map, combQ2L_series, PowerSeries.coeff_mk, lowTC_generic,
    PowerSeries.coeff_mk]

/-- The coefficientwise specialisation of `𝓕_LT ∈ ℚ[Q]⟦V⟧` at `Q = Q₀` is the slice
`𝓕_LT(Q₀, V) = Σ_m A_m(Q₀) V^m` (`lowTC_slice Q₀`). -/
theorem combQ2L_series_specialize (Q₀ : ℂ) :
    PowerSeries.map ((Polynomial.aeval Q₀ : ℚ[X] →ₐ[ℚ] ℂ) : ℚ[X] →+* ℂ) combQ2L_series =
      lowTC_slice Q₀ := by
  ext m
  rw [PowerSeries.coeff_map, lowTC_slice_coeff, combQ2L_series, PowerSeries.coeff_mk,
    lowTC_layerPoly, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RingHom.coe_coe, Polynomial.aeval_monomial, eq_ratCast]

/-- **Evaluation commutes with coefficient extraction** (l.1335): the coefficient of `V^N` in
the specialised expression `V^i ∏_j (θ^j 𝓕_LT(Q₀, V))^{e_j}` is the value at `Q₀` of the
coefficient of `V^N` in `V^i ∏_j (δ^j 𝓕_LT)^{e_j}`, a polynomial in `Q` with rational
coefficients. -/
theorem combQ2L_coeff_specialize (Q₀ : ℂ) (m : ℕ × (ℕ →₀ ℕ)) (N : ℕ) :
    PowerSeries.coeff N (combQ2L_jetMonomial (lowTC_slice Q₀) m) =
      Polynomial.aeval Q₀ (PowerSeries.coeff N (combQ2L_jetMonomial combQ2L_series m)) := by
  rw [← combQ2L_series_specialize, ← combQ2L_jetMonomial_map, PowerSeries.coeff_map]
  rfl

/-- The inclusion `ℚ[Q] → ℂ(Q)`. -/
def combQ2L_toRatFunc : ℚ[X] →+* RatFunc ℂ :=
  (algebraMap ℂ[X] (RatFunc ℂ)).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ))

/-- The inclusion `ℚ[Q] → ℂ(Q)` is injective. -/
theorem combQ2L_toRatFunc_injective : Function.Injective combQ2L_toRatFunc := by
  rw [combQ2L_toRatFunc, RingHom.coe_comp]
  exact (IsFractionRing.injective ℂ[X] (RatFunc ℂ)).comp
    (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)

/-- **Independence over `ℚ(Q)`.** The expressions `V^i ∏_j (δ^j 𝓕_LT)^{e_j}` are linearly
independent over `ℚ(Q)` in `ℚ(Q)⟦V⟧`: a dependence would be, after clearing the denominators,
a nonzero polynomial with coefficients in `ℚ[Q][V]` vanishing on the jets, which the formal
result `lowTC_generic_no_relation` excludes. -/
theorem combQ2L_generic_linearIndependent_rat :
    LinearIndependent (RatFunc ℚ)
      (combQ2L_jetMonomial (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) combQ2L_series)) := by
  rw [combQ2L_series_map_ratFunc, combQ2L_linearIndependent_iff]
  intro P₀ h₀
  by_contra hP₀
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
  refine hne (lowTC_generic_no_relation _ lowT_d lowTC_freeEnergy_van
    lowTC_freeEnergy_not_ADEu P₁ ?_)
  rw [← MvPolynomial.eval₂_map, hP₁, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    ← MvPolynomial.aeval_def, h₀, mul_zero]

/-- The minor `Δ(Q) ∈ ℚ[Q]`: the determinant of the rows `r_1, …, r_n` of the coefficient
matrix `([V^N] μ_k)_{N ≥ 0, 1 ≤ k ≤ n}` of the expressions `μ_k = V^i ∏_j (δ^j 𝓕_LT)^{e_j}`,
`(i, e) = s k`. -/
def combQ2L_minor {n : ℕ} (s : Fin n → ℕ × (ℕ →₀ ℕ)) (r : Fin n → ℕ) : ℚ[X] :=
  (Matrix.of fun a k ↦
    PowerSeries.coeff (r a) (combQ2L_jetMonomial combQ2L_series (s k))).det

/-- **A nonzero minor `Δ(Q) ∈ ℚ[Q]`** (l.1335). For every finite family of distinct expressions
`V^i ∏_j (δ^j 𝓕_LT)^{e_j}` (an injective `s`), the coefficient matrix with rows indexed by
`N ≥ 0` and entries in `ℚ[Q]` has a square minor of full column size, on distinct rows
`r_1, …, r_n`, with nonzero determinant: its columns are independent over `ℚ(Q)`, and
`combQI_exists_minor` applies. -/
theorem combQ2L_exists_minor {n : ℕ} (s : Fin n → ℕ × (ℕ →₀ ℕ)) (hs : Function.Injective s) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ combQ2L_minor s r ≠ 0 := by
  classical
  set g : Fin n → PowerSeries ℚ[X] := fun k ↦ combQ2L_jetMonomial combQ2L_series (s k) with hg
  have hli : LinearIndependent (RatFunc ℚ)
      fun k ↦ PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (g k) := by
    have h := combQ2L_generic_linearIndependent_rat.comp s hs
    convert h using 1
    funext k
    exact combQ2L_jetMonomial_map _ _ _
  have hcol : ∀ c : Fin n → RatFunc ℚ,
      (∀ N, ∑ k, algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff N (g k)) * c k = 0) →
        c = 0 := by
    intro c hc
    funext k
    refine Fintype.linearIndependent_iff.1 hli c ?_ k
    ext N
    rw [map_sum, map_zero, ← hc N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, mul_comm]
  obtain ⟨r, hr⟩ := combQI_exists_minor
    (fun N k ↦ algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff N (g k))) hcol
  have hdet : combQ2L_minor s r ≠ 0 := by
    intro h0
    apply hr
    have h1 : (Matrix.of fun a k ↦
        algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff (r a) (g k))) =
        (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix
          (Matrix.of fun a k ↦ PowerSeries.coeff (r a) (g k)) := by
      ext a k
      rfl
    rw [h1, ← RingHom.map_det]
    exact (congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h0).trans (map_zero _)
  refine ⟨r, fun a b hab ↦ ?_, hdet⟩
  by_contra hne
  refine hdet (Matrix.det_zero_of_row_eq hne ?_)
  funext k
  show PowerSeries.coeff (r a) (g k) = PowerSeries.coeff (r b) (g k)
  rw [hab]

/-- **`Δ(Q₀)` is the minor of the specialised expressions** (l.1335, "evaluation commutes with
coefficient extraction"): the value at `Q₀` of `Δ(Q)` is the determinant of the same rows of the
coefficient matrix of `V^i ∏_j (θ^j 𝓕_LT(Q₀, V))^{e_j}`. -/
theorem combQ2L_minor_aeval {n : ℕ} (s : Fin n → ℕ × (ℕ →₀ ℕ)) (r : Fin n → ℕ) (Q₀ : ℂ) :
    Polynomial.aeval Q₀ (combQ2L_minor s r) =
      (Matrix.of fun a k ↦
        PowerSeries.coeff (r a) (combQ2L_jetMonomial (lowTC_slice Q₀) (s k))).det := by
  have h := RingHom.map_det ((Polynomial.aeval Q₀ : ℚ[X] →ₐ[ℚ] ℂ) : ℚ[X] →+* ℂ)
    (Matrix.of fun a k ↦
      PowerSeries.coeff (r a) (combQ2L_jetMonomial combQ2L_series (s k)))
  rw [combQ2L_minor]
  refine h.trans ?_
  congr 1
  ext a k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    combQ2L_coeff_specialize]
  rfl

/-- **`Δ(Q₀) ≠ 0`** (l.1335): a nonzero minor `Δ(Q) ∈ ℚ[Q]` does not vanish at a transcendental
number `Q₀`. -/
theorem combQ2L_minor_ne_zero_at {n : ℕ} {s : Fin n → ℕ × (ℕ →₀ ℕ)} {r : Fin n → ℕ}
    (h : combQ2L_minor s r ≠ 0) {Q₀ : ℂ} (hQ : Transcendental ℚ Q₀) :
    Polynomial.aeval Q₀ (combQ2L_minor s r) ≠ 0 :=
  combQI_aeval_ne_zero_of_transcendental hQ h

/-- **The row `N = 0`** (l.1335): if the constant expression (`i = 0`, `e = 0`, the series `1`)
occurs among the columns, every nonzero minor uses the row `N = 0`, the only row in which that
column has a nonzero entry. -/
theorem combQ2L_minor_row_zero {n : ℕ} {s : Fin n → ℕ × (ℕ →₀ ℕ)} {r : Fin n → ℕ}
    (h : combQ2L_minor s r ≠ 0) {k : Fin n} (hk : s k = (0, 0)) : ∃ a, r a = 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [combQ2L_minor]
  refine Matrix.det_eq_zero_of_column_eq_zero k fun a ↦ ?_
  rw [Matrix.of_apply, hk, combQ2L_jetMonomial_zero, PowerSeries.coeff_one]
  simp only [hcon a, ↓reduceIte]

/-- **The minor excludes every specialised relation.** Let `φ : ℚ[Q] → K` be a ring homomorphism
to a field which does not kill the nonzero minors `Δ(Q)`. Then the expressions
`V^i ∏_j (θ^j φ(𝓕_LT))^{e_j}` of the specialised series are linearly independent over `K`. -/
theorem combQ2L_linearIndependent_map {K : Type*} [Field K] (φ : ℚ[X] →+* K)
    (hφ : ∀ (n : ℕ) (s : Fin n → ℕ × (ℕ →₀ ℕ)) (r : Fin n → ℕ),
      combQ2L_minor s r ≠ 0 → φ (combQ2L_minor s r) ≠ 0) :
    LinearIndependent K (combQ2L_jetMonomial (PowerSeries.map φ combQ2L_series)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro T
  set e : Fin T.card ≃ T := T.equivFin.symm with he
  set s : Fin T.card → ℕ × (ℕ →₀ ℕ) := fun k ↦ (e k : ℕ × (ℕ →₀ ℕ)) with hs
  have hsinj : Function.Injective s := Subtype.val_injective.comp e.injective
  obtain ⟨r, -, hr⟩ := combQ2L_exists_minor s hsinj
  have h := combQ2L_linearIndependent_of_minor φ
    (fun k ↦ combQ2L_jetMonomial combQ2L_series (s k)) r (hφ _ s r hr)
  refine (linearIndependent_equiv e).1 ?_
  convert h using 1
  funext k
  exact (combQ2L_jetMonomial_map φ combQ2L_series (s k)).symm

/-- **Independence over `ℂ(Q)` before specialisation** (l.1333). The expressions
`V^i ∏_j (δ^j 𝓕_LT)^{e_j}`, `i ≥ 0`, `e` a multi-index, are linearly independent over `ℂ(Q)`
(in `ℂ(Q)⟦V⟧`). -/
theorem combQ2L_generic_linearIndependent :
    LinearIndependent (RatFunc ℂ)
      (combQ2L_jetMonomial (PowerSeries.map combQ2L_toRatFunc combQ2L_series)) :=
  combQ2L_linearIndependent_map _ fun _ _ _ h ↦
    (map_ne_zero_iff _ combQ2L_toRatFunc_injective).2 h

/-- **No polynomial relation among the jets over `ℂ(Q, V)`** (l.1333): no nonzero polynomial in
the jet variables with coefficients in `ℂ(Q)[V]` vanishes on the Euler jets `δ^j 𝓕_LT` in
`ℂ(Q)⟦V⟧` (the polynomial-relation form of `combQ2L_generic_linearIndependent`; denominators in
`V` can be cleared). -/
theorem combQ2L_generic_no_relation (P : MvPolynomial ℕ (RatFunc ℂ)[X])
    (h : MvPolynomial.aeval
      (fun k ↦ spread_iterTheta k (PowerSeries.map combQ2L_toRatFunc combQ2L_series)) P = 0) :
    P = 0 :=
  (combQ2L_linearIndependent_iff _).1 combQ2L_generic_linearIndependent P h

/-- **The specialised expressions are independent** (l.1335). For transcendental `Q₀` the
expressions `V^i ∏_j (θ^j 𝓕_LT(Q₀, V))^{e_j}` are linearly independent over `ℂ`: every finite
subfamily has a minor `Δ(Q₀) ≠ 0`, which excludes a relation with arbitrary complex
coefficients. -/
theorem combQ2L_slice_linearIndependent (Q₀ : ℂ) (hQ : Transcendental ℚ Q₀) :
    LinearIndependent ℂ (combQ2L_jetMonomial (lowTC_slice Q₀)) := by
  rw [← combQ2L_series_specialize]
  exact combQ2L_linearIndependent_map _ fun _ _ _ h ↦ combQ2L_minor_ne_zero_at h hQ

/-- **Conclusion of the finite-minor argument** (l.1329-1335, first assertion of
`lt:cor:slices`): for transcendental `Q₀` the formal series `𝓕_LT(Q₀, V)` satisfies no algebraic
differential equation over `ℂ(V)`, in `θ = V d/dV` or in `d/dV`. The proof is the one of the
tex: a relation would be a linear dependence among the specialised expressions
(`combQ2L_ADEEuler_iff`), excluded by `combQ2L_slice_linearIndependent`. -/
theorem combQ2L_slice_not_ADE (Q₀ : ℂ) (hQ : Transcendental ℚ Q₀) :
    ¬ lowTC_SatisfiesADEEuler (lowTC_slice Q₀) ∧ ¬ SatisfiesADE (lowTC_slice Q₀) := by
  have h : ¬ lowTC_SatisfiesADEEuler (lowTC_slice Q₀) := fun h ↦
    (combQ2L_ADEEuler_iff _).1 h (combQ2L_slice_linearIndependent Q₀ hQ)
  exact ⟨h, fun h' ↦ h (lowTC_ADEEuler_of_ADE _ h')⟩

end

end Ising3D
