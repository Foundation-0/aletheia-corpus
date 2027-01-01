import Ising.Shared.Arithmetic.MeromorphicFunctions.Main
import Ising.Shared.Arithmetic.Independence.Conditional
import Ising.Shared.Isotropic.Partition.PartitionSpan

/-!
# The partition function per site as a named series (equation `eq:defs`, l.142-154)

The manuscript defines `𝒵 = 2 G / (1 - z²)^{3/2}`, `P = log 𝒵 = log 2 - (3/2) log(1 - z²) + F`,
with the branches fixed by `F(0) = 0`, `G(0) = 1`, `𝒵(0) = 2`, `P(0) = log 2`. In the library
`𝒵` was never a named series: the statements about it are quantified over every `Zs` with
`Zs² (1 - z²)³ = 4 G²` (which also covers `-𝒵`), and `𝒵(0) = 2`, `𝒵 = e^P` were not stated
(audit, entries I07 / T-NH1 of the list of lossy reformulations).

* `combQI_ZQ = 2 exp(P - log 2) ∈ ℚ⟦z⟧` and its image `combQI_Z ∈ ℂ⟦z⟧`: the partition function
  per site (`P - log 2 = -(3/2) log(1 - z²) + F` is the rational series `artMerPQ`);
* `combQI_Z_constantCoeff`: `𝒵(0) = 2`;
* `combQI_Z_eq_exp`: `𝒵 = e^P`, in the form `𝒵 = e^{P(0)} · exp(P - P(0))` with `P(0) = log 2`
  (the formal exponential needs a series without constant term) and `e^{log 2} = 2`;
* `combQI_Z_sq`: `𝒵² (1 - z²)³ = 4 G²`, i.e. `𝒵 = 2 G / (1 - z²)^{3/2}` with the sign fixed by
  `𝒵(0) = 2`; this is the hypothesis under which the library states its results on `𝒵`;
* `combQI_Z_unique`: `𝒵` is the only series with `𝒵² (1 - z²)³ = 4 G²` and `𝒵(0) = 2`;
* `combQI_Z_transcendental`, `combQI_Z_span_not_finite`: Theorem `thm:mer` and Theorem
  `thm:nonhol` for the named series.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

noncomputable section

/-- The partition function per site with rational coefficients,
`𝒵 = 2 exp(P - log 2) = 2 exp(-(3/2) log(1 - z²) + F) ∈ ℚ⟦z⟧`. -/
def combQI_ZQ : ℚ⟦X⟧ := C (2 : ℚ) * ((PowerSeries.exp ℚ).subst artMerPQ : ℚ⟦X⟧)

/-- **The partition function per site** `𝒵 = 2 G / (1 - z²)^{3/2} = e^P ∈ ℂ⟦z⟧`. -/
def combQI_Z : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) combQI_ZQ

/-- `(P - log 2)(0) = 0`. -/
theorem combQI_constantCoeff_PQ : constantCoeff artMerPQ = 0 := by
  rw [artMerPQ, map_add, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, artMerFQ,
    constantCoeff_expand, constantCoeff_isotropicSeries]
  simp

/-- The exponential of a series without constant term has constant term `1`. -/
theorem combQI_constantCoeff_exp_subst {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((PowerSeries.exp ℚ).subst f : ℚ⟦X⟧) = 1 := by
  have h1 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf (PowerSeries.exp ℚ)
  rw [PowerSeries.constantCoeff_exp, map_one] at h1
  exact h1

/-- `𝒵(0) = 2` over `ℚ`. -/
theorem combQI_ZQ_constantCoeff : constantCoeff combQI_ZQ = 2 := by
  rw [combQI_ZQ, map_mul, constantCoeff_C, combQI_constantCoeff_exp_subst combQI_constantCoeff_PQ,
    mul_one]

/-- **`𝒵(0) = 2`** (l.154). -/
theorem combQI_Z_constantCoeff : constantCoeff combQI_Z = 2 := by
  rw [combQI_Z, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, combQI_ZQ_constantCoeff, map_ofNat]

/-- **`𝒵 = e^P`** (l.149-150): `𝒵 = e^{log 2} · exp(P - log 2)`, where `exp` is the formal
exponential series over `ℂ` and `P(0) = log 2`. -/
theorem combQI_Z_eq_exp :
    combQI_Z = C (Complex.exp (Real.log 2 : ℂ)) *
      ((PowerSeries.exp ℂ).subst (artMerP - C (Real.log 2 : ℂ)) : ℂ⟦X⟧) := by
  have hs : HasSubst artMerPQ := HasSubst.of_constantCoeff_zero' combQI_constantCoeff_PQ
  have h2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have h3 : map (algebraMap ℚ ℂ) ((PowerSeries.exp ℚ).subst artMerPQ : ℚ⟦X⟧) =
      ((PowerSeries.exp ℂ).subst (artMerP - C (Real.log 2 : ℂ)) : ℂ⟦X⟧) := by
    rw [← artMer_map_PQ, ← PowerSeries.map_exp (algebraMap ℚ ℂ)]
    exact PowerSeries.map_subst hs (PowerSeries.exp ℚ)
  rw [combQI_Z, combQI_ZQ, map_mul, h3, h2, map_C, map_ofNat]

/-- `exp 0 = 1` for the formal exponential. -/
theorem combQI_exp_subst_zero : ((PowerSeries.exp ℚ).subst (0 : ℚ⟦X⟧) : ℚ⟦X⟧) = 1 := by
  have h0 : constantCoeff (0 : ℚ⟦X⟧) = 0 := map_zero _
  have h1 := exp_subst_add h0 h0
  rw [add_zero] at h1
  have hc := combQI_constantCoeff_exp_subst h0
  have hne : ((PowerSeries.exp ℚ).subst (0 : ℚ⟦X⟧) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have h2 : ((PowerSeries.exp ℚ).subst (0 : ℚ⟦X⟧) : ℚ⟦X⟧) *
      (((PowerSeries.exp ℚ).subst (0 : ℚ⟦X⟧) : ℚ⟦X⟧) - 1) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    exact h1.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)

/-- `𝒵² (1 - z²)³ = 4 G²` over `ℚ`. -/
theorem combQI_ZQ_sq : combQI_ZQ ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerGQ ^ 2 := by
  set ℓ : ℚ⟦X⟧ := (PowerSeries.log ℚ).subst (-(X : ℚ⟦X⟧) ^ 2) with hℓ
  have hℓ0 : constantCoeff ℓ = 0 := constantCoeff_log_subst_neg_X_pow two_ne_zero
  have hF0 : constantCoeff artMerFQ = 0 := by
    rw [artMerFQ, constantCoeff_expand, constantCoeff_isotropicSeries]
  have hF2 : constantCoeff (artMerFQ + artMerFQ) = 0 := by rw [map_add, hF0, add_zero]
  have h3ℓ : constantCoeff (((-3 : ℤ) : ℚ) • ℓ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply, hℓ0,
      smul_zero]
  -- `P - log 2 + (P - log 2) = F + F - 3 log(1 - z²)`
  have hPP : artMerPQ + artMerPQ = artMerFQ + artMerFQ + ((-3 : ℤ) : ℚ) • ℓ := by
    have h2L := artIndep_two_mul_LQ
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2, artIndep_LQ] at h2L
    rw [hℓ, ← h2L, artMerPQ]
    ring
  -- `exp(log(1 - z²)) = 1 - z²`
  have hexpℓ : ((PowerSeries.exp ℚ).subst ℓ : ℚ⟦X⟧) = 1 - X ^ 2 := by
    have h := exp_log_subst_eq_self (σ := Unit) (f := (1 - X ^ 2 : ℚ⟦X⟧)) (by
      change constantCoeff (1 - X ^ 2 : ℚ⟦X⟧) = 1
      simp)
    have e : (1 - X ^ 2 : ℚ⟦X⟧) - 1 = -(X : ℚ⟦X⟧) ^ 2 := by ring
    rw [e] at h
    exact h
  -- `exp(-3 log(1 - z²)) (1 - z²)³ = 1`
  have hinv : ((PowerSeries.exp ℚ).subst (((-3 : ℤ) : ℚ) • ℓ) : ℚ⟦X⟧) * (1 - X ^ 2) ^ 3 = 1 := by
    have hℓ2 : constantCoeff (ℓ + ℓ) = 0 := by rw [map_add, hℓ0, add_zero]
    have hℓ3 : constantCoeff (ℓ + ℓ + ℓ) = 0 := by rw [map_add, hℓ2, hℓ0, add_zero]
    have h1 : ((PowerSeries.exp ℚ).subst (ℓ + ℓ + ℓ) : ℚ⟦X⟧) = (1 - X ^ 2) ^ 3 := by
      rw [exp_subst_add hℓ2 hℓ0, exp_subst_add hℓ0 hℓ0, hexpℓ]
      ring
    have h2 : ((-3 : ℤ) : ℚ) • ℓ + (ℓ + ℓ + ℓ) = 0 := by
      rw [Int.cast_neg, Int.cast_ofNat, neg_smul, ofNat_smul_eq_nsmul]
      abel
    rw [← h1, ← exp_subst_add h3ℓ hℓ3, h2, combQI_exp_subst_zero]
  rw [combQI_ZQ, show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2, mul_pow,
    sq ((PowerSeries.exp ℚ).subst artMerPQ : ℚ⟦X⟧),
    ← exp_subst_add combQI_constantCoeff_PQ combQI_constantCoeff_PQ, hPP,
    exp_subst_add hF2 h3ℓ, exp_subst_add hF0 hF0, ← artMer_GQ_eq_exp, mul_assoc, mul_assoc,
    hinv, mul_one, ← sq]
  norm_num

/-- **`𝒵² (1 - z²)³ = 4 G²`** (l.147-148: `𝒵 = 2 G / (1 - z²)^{3/2}`). -/
theorem combQI_Z_sq : combQI_Z ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 := by
  have h := congrArg (map (algebraMap ℚ ℂ)) combQI_ZQ_sq
  rw [map_mul, map_pow, map_pow, map_sub, map_one, map_pow, map_X, map_mul, map_pow,
    map_ofNat (map (algebraMap ℚ ℂ)) 4] at h
  rw [← artMer_map_GQ, combQI_Z]
  exact h

/-- **Uniqueness of the normalised branch**: `𝒵` is the only power series with
`𝒵² (1 - z²)³ = 4 G²` and `𝒵(0) = 2`. -/
theorem combQI_Z_unique (Zs : ℂ⟦X⟧) (hZs : Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2)
    (h0 : constantCoeff Zs = 2) : Zs = combQI_Z := by
  have hne : ((1 : ℂ⟦X⟧) - X ^ 2) ^ 3 ≠ 0 := by
    refine pow_ne_zero _ fun h ↦ ?_
    have h1 := congrArg (constantCoeff (R := ℂ)) h
    simp at h1
  have hsq : Zs ^ 2 = combQI_Z ^ 2 := by
    refine mul_right_cancel₀ hne ?_
    rw [hZs, combQI_Z_sq]
  have hfac : (Zs - combQI_Z) * (Zs + combQI_Z) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have h1 := congrArg (constantCoeff (R := ℂ)) h
    rw [map_add, h0, combQI_Z_constantCoeff, map_zero] at h1
    norm_num at h1

/-- **Theorem `thm:mer` for the named partition function**: `𝒵` is transcendental over
`Mer(ℂ)`. -/
theorem combQI_Z_transcendental : artMerTranscendental combQI_Z :=
  artMer_main.2.2.2.2.2 combQI_Z combQI_Z_sq

/-- **Theorem `thm:nonhol` for the named partition function**: the `ℂ(z)`-span of the
derivatives of `𝒵` is infinite-dimensional. -/
theorem combQI_Z_span_not_finite :
    ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
      (Set.range fun j : ℕ ↦ ((iterDeriv j combQI_Z : ℂ⟦X⟧) : LaurentSeries ℂ))) :=
  comb_partition_span_not_finite.2 combQI_Z combQI_Z_sq

end

end Ising3D
