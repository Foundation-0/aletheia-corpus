import Ising.Shared.Consequences.DifferentialEquations.Specialization

/-!
# Linear independence of the jet monomials and a nonzero minor (audit entry SLp1)

`manuscript/ising_obstructions_combined.tex`, l.1004-1016 (proof of Corollary `aniso:slice`).
Let `𝒯 = Σ_n T_n(q) uⁿ ∈ ℚ(q)⟦u⟧` be the transverse series with its rational coefficients and
`δ = u d/du`. A hypothetical differential equation for a specialisation is a linear relation
among finitely many distinct monomials `μ = u^i ∏_a (δ^a 𝒯)^{e_a}` (`combQA_jetMonomial`).

* `combQA_jetMonomial_linearIndependent` (SLp1): by Theorem `aniso:main` these monomials are
  linearly independent over `ℚ(q)` (hence over `ℂ(q)`) prior to specialisation.
* `combQA_exists_minor` (SLp1): for every finite set `𝔐` of monomials, the matrix with rows
  indexed by `N ≥ 0`, columns by `𝔐` and entries `[u^N] μ ∈ ℚ(q)` has a nonzero square minor
  `Δ(q) ∈ ℚ(q)` of full column size (the rows are chosen by an injection `ρ : 𝔐 → ℕ`; the row
  `N = 0` is available).

The library proves the corollary by spreading out and linear-functional descent
(`spread_descent_complex`, `spread_spec_generic_no_ADE`), without minors.

Proofs. Clearing denominators turns a `ℚ(q)`-linear relation among the monomials into a
polynomial over `ℚ[q][u]` vanishing on the Euler jets, which is zero by the transfer argument of
`spread_spec_generic_no_ADE` (`combQA_min_jets_independent`). For the minor, the rows of the
coefficient matrix of a linearly independent family span the space of row vectors
(`combQA_min_span_rows`), so a basis can be extracted from them
(`combQA_exists_minor_of_linearIndependent`).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The monomial `u^i ∏_a (δ^a 𝒯)^{e_a}` of the Euler jets of `𝒯 = Σ_n T_n uⁿ`, indexed by
`m = (i, e)`. -/
noncomputable def combQA_jetMonomial (T : ℕ → RatFunc ℚ) (m : ℕ × (ℕ →₀ ℕ)) :
    PowerSeries (RatFunc ℚ) :=
  PowerSeries.X ^ m.1 * m.2.prod fun a e ↦ spread_iterTheta a (PowerSeries.mk T) ^ e

/-- Algebraic independence of the Euler jets `δ^k 𝒯` over `ℚ[q][u]`: a polynomial with
coefficients in `ℚ[q][u]` vanishing on them is zero (the second half of the proof of
`spread_spec_generic_no_ADE`). -/
theorem combQA_min_jets_independent (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (P₁ : MvPolynomial ℕ ℚ[X][X])
    (h₁ : MvPolynomial.eval₂ ((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
        (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ))))
      (fun k ↦ spread_iterTheta k (PowerSeries.mk T)) P₁ = 0) : P₁ = 0 := by
  obtain ⟨Q, hQ⟩ := MvPolynomial.map_surjective _ spread_specCoeff_surjective P₁
  have hinj : Function.Injective
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp
        (spread_layerHom (A := ℚ))) := by
    rw [RingHom.coe_comp]
    exact (PowerSeries.map_injective _ HahnSeries.ofPowerSeries_injective).comp
      spread_layerHom_injective
  have hQ0 : Q = 0 := by
    apply spread_no_relation_delta
    refine spread_transfer _ _ spread_specCoeff _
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

/-- **SLp1** (l.1006-1012): the monomials `u^i ∏_a (δ^a 𝓕)^{e_a}` are linearly independent over
`ℚ(q)`; `T n` is the rational function whose expansion is the coefficient of `uⁿ` in `𝓕`. -/
theorem combQA_jetMonomial_linearIndependent (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    LinearIndependent (RatFunc ℚ) (combQA_jetMonomial T) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg m₀ hm₀
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℚ[X]) s g
  have hd2 : ∀ m ∈ s, ∃ y : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) y = (d : ℚ[X]) • g m := hd
  choose! p hp using hd2
  have hP₁ : (∑ m ∈ s, MvPolynomial.monomial m.2 (Polynomial.C (p m) * Polynomial.X ^ m.1) :
      MvPolynomial ℕ ℚ[X][X]) = 0 := by
    apply combQA_min_jets_independent T hT
    rw [MvPolynomial.eval₂_sum]
    have hterm : ∀ m ∈ s, MvPolynomial.eval₂ ((algebraMap (RatFunc ℚ)[X] (RatFunc ℚ)⟦X⟧).comp
          (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ))))
        (fun k ↦ spread_iterTheta k (PowerSeries.mk T))
        (MvPolynomial.monomial m.2 (Polynomial.C (p m) * Polynomial.X ^ m.1)) =
        PowerSeries.C (algebraMap ℚ[X] (RatFunc ℚ) d) * (g m • combQA_jetMonomial T m) := by
      intro m hm
      rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        spread_algebraMap_coe, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, hp m hm, combQA_jetMonomial, Algebra.smul_def, map_mul,
        PowerSeries.smul_eq_C_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hg, mul_zero]
  have hcoeff := congrArg (fun P ↦ (P.coeff m₀.2).coeff m₀.1) hP₁
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Polynomial.finsetSum_coeff,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  rw [Finset.sum_eq_single m₀] at hcoeff
  · simp only [↓reduceIte, Polynomial.coeff_C_mul_X_pow] at hcoeff
    have h0 := hp m₀ hm₀
    rw [hcoeff, map_zero, Algebra.smul_def] at h0
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h)
        (nonZeroDivisors.coe_ne_zero d)
    · exact h
  · intro m hm hne
    by_cases h2 : m.2 = m₀.2
    · have h1 : m₀.1 ≠ m.1 := fun h ↦ hne (Prod.ext h.symm h2)
      simp [h2, h1]
    · simp [h2]
  · intro h
    exact absurd hm₀ h

/-- The rows `N ↦ ([u^N] f_j)_j` of the coefficient matrix of a finite linearly independent
family of power series over a field span the space of all row vectors. -/
theorem combQA_min_span_rows {K ι : Type*} [Field K] [Fintype ι]
    (f : ι → PowerSeries K) (hf : LinearIndependent K f) :
    Submodule.span K (Set.range fun (n : ℕ) (j : ι) ↦ PowerSeries.coeff n (f j)) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hφ
  have hc : ∑ j, φ (fun i ↦ if j = i then 1 else 0) • f j = 0 := by
    ext n
    have hn := hle (Submodule.subset_span ⟨n, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hn
    simpa [mul_comm] using hn
  have hzero := Fintype.linearIndependent_iff.mp hf _ hc
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [hzero]

/-- A finite linearly independent family of power series over a field has a nonzero minor of
full column size in its coefficient matrix (the general fact behind `combQA_exists_minor`). -/
theorem combQA_exists_minor_of_linearIndependent {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (f : ι → PowerSeries K) (hf : LinearIndependent K f) :
    ∃ ρ : ι → ℕ, Function.Injective ρ ∧
      (Matrix.of fun i j : ι ↦ PowerSeries.coeff (ρ i) (f j)).det ≠ 0 := by
  obtain ⟨g, hg_mem, -, hg_li⟩ := Submodule.exists_fun_fin_finrank_span_eq K
    (Set.range fun (n : ℕ) (j : ι) ↦ PowerSeries.coeff n (f j))
  have hcard : Fintype.card ι = Module.finrank K (Submodule.span K
      (Set.range fun (n : ℕ) (j : ι) ↦ PowerSeries.coeff n (f j))) := by
    rw [combQA_min_span_rows f hf, finrank_top, Module.finrank_fintype_fun_eq_card]
  choose ρ₀ hρ₀ using hg_mem
  have hρ₀inj : Function.Injective ρ₀ := by
    intro a b hab
    apply hg_li.injective
    rw [← hρ₀ a, ← hρ₀ b, hab]
  refine ⟨ρ₀ ∘ Fintype.equivFinOfCardEq hcard,
    hρ₀inj.comp (Fintype.equivFinOfCardEq hcard).injective, ?_⟩
  have hrow : LinearIndependent K
      (Matrix.of fun i j : ι ↦ PowerSeries.coeff ((ρ₀ ∘ Fintype.equivFinOfCardEq hcard) i)
        (f j)).row := by
    have h := hg_li.comp _ (Fintype.equivFinOfCardEq hcard).injective
    convert h using 1
    funext i
    exact hρ₀ _
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

/-- **SLp1** (l.1012-1016): for every finite set `𝔐` of monomials the coefficient matrix
`([u^N] μ)_{N ≥ 0, μ ∈ 𝔐}` over `ℚ(q)` has a nonzero square minor of full column size: there is
an injective choice `ρ` of rows with `det ([u^{ρ(μ')}] μ)_{μ', μ ∈ 𝔐} ≠ 0`. -/
theorem combQA_exists_minor (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (𝔐 : Finset (ℕ × (ℕ →₀ ℕ))) :
    ∃ ρ : {m // m ∈ 𝔐} → ℕ, Function.Injective ρ ∧
      (Matrix.of fun i j : {m // m ∈ 𝔐} ↦
        PowerSeries.coeff (ρ i) (combQA_jetMonomial T j.1)).det ≠ 0 :=
  combQA_exists_minor_of_linearIndependent (fun j : {m // m ∈ 𝔐} ↦ combQA_jetMonomial T j.1)
    ((combQA_jetMonomial_linearIndependent T hT).comp _ Subtype.val_injective)

end Ising3D
