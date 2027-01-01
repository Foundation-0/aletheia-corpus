import Ising.Shared.Anisotropic.DifferentialEquations.RegSeries

/-!
# Vanishing at the primitive roots of unity of infinitely many prime orders

The arithmetic end of the argument for statement C23. Let `N_i ∈ ℂ[q]` (`i` in a finite set,
with pairwise different exponents `α i`) and suppose that for infinitely many primes `r` the
polynomial `Σ_i (2r - 1)^{α i} N_i` vanishes at all `r - 1` primitive `r`-th roots of unity.
Its degree is bounded independently of `r`, so it is `0` for infinitely many `r`; a polynomial in
`x = 2r - 1` with infinitely many roots is `0`; hence all `N_i = 0`
(`eq_zero_of_eval_primitiveRoots_eq_zero`). The same for rational series and their values
(`eq_zero_of_regSeriesVal_eq_zero`).

Part of the scaffold for statement C23 of `Challenge_full.lean`; see `ADETransverse.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Vanishing lemma, polynomial form.** Let `s` be a finite index set, `α : ι → ℕ` injective
on `s`, and `N i ∈ ℂ[q]`. If for every bound `r₀` there is a prime `r ≥ r₀` such that
`Σ_{i ∈ s} (2r - 1)^{α i} N_i` vanishes at every primitive `r`-th root of unity, then `N i = 0`
for all `i ∈ s`. -/
theorem eq_zero_of_eval_primitiveRoots_eq_zero {ι : Type*} (s : Finset ι) (α : ι → ℕ)
    (hα : Set.InjOn α s) (N : ι → ℂ[X])
    (h : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i).eval ζ = 0) :
    ∀ i ∈ s, N i = 0 := by
  classical
  have hA : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧
      ∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i = 0 := by
    intro r₀
    obtain ⟨r, hr₀, hr, hζ⟩ := h (max r₀ (s.sup fun i ↦ (N i).natDegree) + 2)
    refine ⟨r, by omega, ?_⟩
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (primitiveRoots r ℂ)
    · intro ζ hζ'
      exact hζ ζ ((mem_primitiveRoots hr.pos).1 hζ')
    · rw [Complex.card_primitiveRoots, Nat.totient_prime hr]
      have hle : (∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i).natDegree ≤
          s.sup fun i ↦ (N i).natDegree :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            (Finset.le_sup (f := fun i ↦ (N i).natDegree) hi)
      omega
  have hinf : Set.Infinite
      {r : ℕ | ∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i = 0} := by
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
    obtain ⟨r, hr, hr0⟩ := hA (b + 1)
    have := hb hr0
    omega
  intro i hi
  ext k
  rw [Polynomial.coeff_zero]
  have hroot : ∀ r : ℕ, ∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i = 0 →
      (∑ j ∈ s, Polynomial.C ((N j).coeff k) * Polynomial.X ^ α j).IsRoot
        ((2 * r - 1 : ℕ) : ℂ) := by
    intro r hr
    have hc := congrArg (fun f : ℂ[X] ↦ f.coeff k) hr
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hp0 : ∑ j ∈ s, Polynomial.C ((N j).coeff k) * Polynomial.X ^ α j = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (hinf.image (f := fun r : ℕ ↦ ((2 * r - 1 : ℕ) : ℂ)) ?_)
    · rintro _ ⟨r, hr, rfl⟩
      exact hroot r hr
    · intro a _ b _ hab
      have := Nat.cast_injective hab
      omega
  have hc := congrArg (fun f : ℂ[X] ↦ f.coeff (α i)) hp0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun h ↦ absurd hi h)] at hc
  · simpa using hc
  · have : α i ≠ α j := fun he ↦ hji (hα hj hi he.symm)
    simp [this]

/-- **Vanishing lemma, rational form.** Let `s` be a finite index set, `α : ι → ℕ` injective on
`s`, and `d i` rational power series. If for every bound `r₀` there is a prime `r ≥ r₀` such
that for every primitive `r`-th root of unity `ζ` the series `Σ_{i ∈ s} (2r - 1)^{α i} d_i` is
regular at `ζ` and vanishes there, then `d i = 0` for all `i ∈ s`. -/
theorem eq_zero_of_regSeriesVal_eq_zero {ι : Type*} (s : Finset ι) (α : ι → ℕ)
    (hα : Set.InjOn α s) (d : ι → ℂ⟦X⟧) (hd : ∀ i ∈ s, d i ∈ ratSeriesC)
    (h : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∑ i ∈ s, ((2 * r - 1 : ℕ) : ℂ⟦X⟧) ^ α i * d i) ∈ regSeries ζ ∧
      regSeriesVal ζ (∑ i ∈ s, ((2 * r - 1 : ℕ) : ℂ⟦X⟧) ^ α i * d i) = 0) :
    ∀ i ∈ s, d i = 0 := by
  obtain ⟨D, hD, N, hN⟩ := exists_common_denom_ratSeriesC s d hd
  have hN0 : ∀ i ∈ s, N i = 0 := by
    refine eq_zero_of_eval_primitiveRoots_eq_zero s α hα N fun r₀ ↦ ?_
    obtain ⟨r, hr₀, hr, hζ⟩ := h r₀
    refine ⟨r, hr₀, hr, fun ζ hζr ↦ ?_⟩
    obtain ⟨hmem, hval⟩ := hζ ζ hζr
    have hmul : (D : ℂ⟦X⟧) * ∑ i ∈ s, ((2 * r - 1 : ℕ) : ℂ⟦X⟧) ^ α i * d i =
        ((∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i : ℂ[X]) : ℂ⟦X⟧) := by
      have hcoe : ((∑ i ∈ s, Polynomial.C (((2 * r - 1 : ℕ) : ℂ) ^ α i) * N i : ℂ[X]) : ℂ⟦X⟧) =
          ∑ i ∈ s, ((2 * r - 1 : ℕ) : ℂ⟦X⟧) ^ α i * (N i : ℂ⟦X⟧) := by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
          map_pow, map_natCast]
      rw [hcoe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hN i hi]
      ring
    rw [eval_eq_eval_mul_regSeriesVal hmem hmul, hval, mul_zero]
  intro i hi
  have h0 : (D : ℂ⟦X⟧) * d i = 0 := by rw [hN i hi, hN0 i hi, Polynomial.coe_zero]
  have hD' : (D : ℂ⟦X⟧) ≠ 0 := by
    rw [← Polynomial.coe_zero]
    exact fun hc ↦ hD (Polynomial.coe_injective ℂ hc)
  exact (mul_eq_zero.mp h0).resolve_left hD'

end Ising3D
