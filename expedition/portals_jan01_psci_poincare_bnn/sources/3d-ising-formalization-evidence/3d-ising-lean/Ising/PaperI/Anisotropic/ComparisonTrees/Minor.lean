import Ising.PaperI.Anisotropic.Transfer.Minor

/-!
# Independence of the jet monomials over `ℂ(q)` (audit entry SLp1)

`manuscript/ising_obstructions_combined.tex`, l.1004-1016 (proof of Corollary `aniso:slice`):
"By Theorem `aniso:main`, these monomials are linearly independent over `ℂ(q)` prior to
specialization." The library proves the independence of the monomials
`μ = u^i ∏_a (δ^a 𝒯)^{e_a}` (`combQA_jetMonomial`, `𝒯 = Σ_n T_n(q) uⁿ`, `δ = u d/du`) over
`ℚ(q)` (`combQA_jetMonomial_linearIndependent`) and the nonzero minor over `ℚ(q)`
(`combQA_exists_minor`). Here the statements are carried over to `ℂ(q)`.

* `combQ2A_minor_linearIndependent_map`: linear independence of power series over a field
  survives every field homomorphism `φ : K → L` applied to the coefficients (a nonzero minor
  stays nonzero under `φ`).
* `combQ2A_minor_baseChange`: the canonical map `ℚ(q) → ℂ(q)`, with
  `combQ2A_minor_baseChange_algebraMap`, `combQ2A_minor_baseChange_X`,
  `combQ2A_minor_baseChange_C`.
* `combQ2A_minor_jetMonomial_linearIndependent_complex`: the monomials, with coefficients
  mapped to `ℂ(q)`, are linearly independent over `ℂ(q)`.
* `combQ2A_minor_map_jetMonomial`, `combQ2A_minor_monomial_linearIndependent`: the mapped
  monomials are the monomials `u^i ∏_a (δ^a 𝒯_ℂ)^{e_a}` of the series `𝒯_ℂ = Σ_n T_n(q) uⁿ`
  over `ℂ(q)`, which are therefore linearly independent over `ℂ(q)`.
* `combQ2A_minor_exists_minor_complex`: for a finite set of monomials, the nonzero minor over
  `ℚ(q)` of `combQA_exists_minor` maps to the corresponding minor over `ℂ(q)`, which is nonzero.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The minors of the coefficient matrix commute with a ring homomorphism `φ` applied to the
coefficients: `det ([u^{ρ i}] φ(f j)) = φ (det ([u^{ρ i}] f j))`. -/
theorem combQ2A_minor_det_map {K L ι : Type*} [CommRing K] [CommRing L] [Fintype ι]
    [DecidableEq ι] (φ : K →+* L) (f : ι → PowerSeries K) (ρ : ι → ℕ) :
    (Matrix.of fun i j : ι ↦ PowerSeries.coeff (ρ i) (PowerSeries.map φ (f j))).det =
      φ (Matrix.of fun i j : ι ↦ PowerSeries.coeff (ρ i) (f j)).det := by
  rw [RingHom.map_det]
  congr 1

/-- Linear independence of power series over a field survives a field extension: if the `f i`
are linearly independent over `K` and `φ : K → L` is a homomorphism of fields, the series
`φ(f i)` are linearly independent over `L`. A relation over `L` among finitely many of them
would be annihilated by the image under `φ` of a nonzero minor over `K`. -/
theorem combQ2A_minor_linearIndependent_map {K L ι : Type*} [Field K] [Field L] (φ : K →+* L)
    (f : ι → PowerSeries K) (hf : LinearIndependent K f) :
    LinearIndependent L (fun i ↦ PowerSeries.map φ (f i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨ρ, -, hdet⟩ := combQA_exists_minor_of_linearIndependent (fun j : s ↦ f j.1)
    (hf.comp _ Subtype.val_injective)
  have hne : (Matrix.of fun k j : s ↦
      PowerSeries.coeff (ρ k) (PowerSeries.map φ (f j.1))).det ≠ 0 := by
    rw [combQ2A_minor_det_map φ (fun j : s ↦ f j.1) ρ]
    exact (map_ne_zero φ).mpr hdet
  have hv : Matrix.mulVec
      (Matrix.of fun k j : s ↦ PowerSeries.coeff (ρ k) (PowerSeries.map φ (f j.1)))
      (fun j : s ↦ g j.1) = 0 := by
    funext k
    have h := congrArg (PowerSeries.coeff (ρ k)) hg
    rw [map_sum, map_zero, ← Finset.sum_coe_sort s] at h
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.of_apply, PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hne hv) ⟨i, hi⟩

/-- The canonical map `ℚ(q) → ℂ(q)`: numerator and denominator are mapped coefficientwise by
`ℚ → ℂ`. -/
noncomputable def combQ2A_minor_baseChange : RatFunc ℚ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))

/-- The map `ℚ(q) → ℂ(q)` sends a polynomial `p ∈ ℚ[q]` to `p` viewed in `ℂ[q]`. -/
theorem combQ2A_minor_baseChange_algebraMap (p : ℚ[X]) :
    combQ2A_minor_baseChange (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.map (algebraMap ℚ ℂ)) := by
  have h := RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)) p 1
  rw [map_one, div_one, map_one, map_one, div_one] at h
  exact h

/-- The map `ℚ(q) → ℂ(q)` sends the variable `q` to `q`. -/
theorem combQ2A_minor_baseChange_X : combQ2A_minor_baseChange RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, combQ2A_minor_baseChange_algebraMap, Polynomial.map_X,
    RatFunc.algebraMap_X]

/-- The map `ℚ(q) → ℂ(q)` sends a rational constant `c` to the complex constant `c`. -/
theorem combQ2A_minor_baseChange_C (c : ℚ) :
    combQ2A_minor_baseChange (RatFunc.C c) = RatFunc.C (c : ℂ) := by
  rw [← RatFunc.algebraMap_C, combQ2A_minor_baseChange_algebraMap, Polynomial.map_C,
    RatFunc.algebraMap_C, eq_ratCast]

/-- **SLp1** (l.1012): the monomials `u^i ∏_a (δ^a 𝒯)^{e_a}`, with coefficients mapped from
`ℚ(q)` to `ℂ(q)`, are linearly independent over `ℂ(q)`; `T n` is the rational function whose
expansion is the coefficient of `uⁿ` in `𝓕`. -/
theorem combQ2A_minor_jetMonomial_linearIndependent_complex (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    LinearIndependent (RatFunc ℂ)
      (fun m : ℕ × (ℕ →₀ ℕ) ↦
        PowerSeries.map combQ2A_minor_baseChange (combQA_jetMonomial T m)) :=
  combQ2A_minor_linearIndependent_map _ _ (combQA_jetMonomial_linearIndependent T hT)

/-- The mapped monomial is the monomial `u^i ∏_a (δ^a 𝒯_ℂ)^{e_a}` of the series
`𝒯_ℂ = Σ_n T_n(q) uⁿ` over `ℂ(q)` (`δ = u d/du` commutes with the change of coefficients). -/
theorem combQ2A_minor_map_jetMonomial (T : ℕ → RatFunc ℚ) (m : ℕ × (ℕ →₀ ℕ)) :
    PowerSeries.map combQ2A_minor_baseChange (combQA_jetMonomial T m) =
      PowerSeries.X ^ m.1 * m.2.prod fun a e ↦
        spread_iterTheta a (PowerSeries.mk fun n ↦ combQ2A_minor_baseChange (T n)) ^ e := by
  rw [combQA_jetMonomial, map_mul, map_pow, PowerSeries.map_X, Finsupp.prod, map_prod,
    Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_pow, ← spread_iterTheta_map]
  congr 2

/-- **SLp1** (l.1012), in the notation of the tex: the monomials `u^i ∏_a (δ^a 𝒯_ℂ)^{e_a}` of
the series `𝒯_ℂ = Σ_n T_n(q) uⁿ ∈ ℂ(q)⟦u⟧` are linearly independent over `ℂ(q)`. -/
theorem combQ2A_minor_monomial_linearIndependent (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    LinearIndependent (RatFunc ℂ)
      (fun m : ℕ × (ℕ →₀ ℕ) ↦ PowerSeries.X ^ m.1 * m.2.prod fun a e ↦
        spread_iterTheta a (PowerSeries.mk fun n ↦ combQ2A_minor_baseChange (T n)) ^ e) := by
  convert combQ2A_minor_jetMonomial_linearIndependent_complex T hT using 1
  funext m
  exact (combQ2A_minor_map_jetMonomial T m).symm

/-- **SLp1** (l.1012-1016) over `ℂ(q)`: for every finite set `𝔐` of monomials there is an
injective choice `ρ` of rows such that the minor `Δ(q) = det ([u^{ρ(μ')}] μ)_{μ', μ ∈ 𝔐}` over
`ℚ(q)` is nonzero, its image in `ℂ(q)` is the same minor of the mapped monomials, and that minor
is nonzero. -/
theorem combQ2A_minor_exists_minor_complex (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (𝔐 : Finset (ℕ × (ℕ →₀ ℕ))) :
    ∃ ρ : {m // m ∈ 𝔐} → ℕ, Function.Injective ρ ∧
      (Matrix.of fun i j : {m // m ∈ 𝔐} ↦
        PowerSeries.coeff (ρ i) (combQA_jetMonomial T j.1)).det ≠ 0 ∧
      (Matrix.of fun i j : {m // m ∈ 𝔐} ↦ PowerSeries.coeff (ρ i)
          (PowerSeries.map combQ2A_minor_baseChange (combQA_jetMonomial T j.1))).det =
        combQ2A_minor_baseChange (Matrix.of fun i j : {m // m ∈ 𝔐} ↦
          PowerSeries.coeff (ρ i) (combQA_jetMonomial T j.1)).det ∧
      (Matrix.of fun i j : {m // m ∈ 𝔐} ↦ PowerSeries.coeff (ρ i)
          (PowerSeries.map combQ2A_minor_baseChange (combQA_jetMonomial T j.1))).det ≠ 0 := by
  classical
  obtain ⟨ρ, hρ, hdet⟩ := combQA_exists_minor T hT 𝔐
  have heq := combQ2A_minor_det_map combQ2A_minor_baseChange
    (fun j : {m // m ∈ 𝔐} ↦ combQA_jetMonomial T j.1) ρ
  refine ⟨ρ, hρ, hdet, heq, ?_⟩
  rw [heq]
  exact (map_ne_zero _).mpr hdet

end Ising3D
