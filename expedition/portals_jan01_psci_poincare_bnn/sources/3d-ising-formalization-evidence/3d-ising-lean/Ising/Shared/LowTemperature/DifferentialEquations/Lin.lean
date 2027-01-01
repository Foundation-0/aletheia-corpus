import Ising.Shared.LowTemperature.DifferentialEquations.Bound

/-!
# The low-temperature obstruction: linearisation along `u` (`LT-LINEARIZATION`,
`LT-TRUNCATION-IDENTITY`)

Let `P ∈ ℂ[q, u][y_0, y_1, …]` vanish on the `u`-jets `δ^a G` (`δ = u ∂_u`), let `h` be such that
all layers below `h` of the evaluated gradient `G_i = (∂P/∂y_i)(δ^• G)` vanish, and put
`g_i = [u^h] G_i ∈ ℂ⟦q⟧`. For every `N > h` (`lowTD_linearised`):

`L(q, N) b_N(q) = -[u^{N+h}] P(δ^• H_N)`,  `L(q, N) = Σ_i N^i g_i(q)`,  `H_N = Σ_{n < N} b_n uⁿ`.

`lowTD_exists_lead`: if the `g_i` are polynomials, not all zero, then `L(q, N)` has one and the
same exact `q`-degree `b` for all large `N` (the leading coefficient `Σ_i [q^b] g_i T^i` is a
non-zero polynomial in `T` and has finitely many roots).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The `u`-jets of the truncation `H_n` of `G` evaluate a polynomial to a series with the same
layers below `n` as on the jets of `G`. -/
theorem lowTD_uLayer_aeval_uTrunc (G : MvPowerSeries (Fin 2) ℂ)
    (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) {k n : ℕ} (hk : k < n) :
    uLayer k (MvPolynomial.aeval (fun a ↦ mixedJet (uTrunc n G) a 0) Q) =
      uLayer k (MvPolynomial.aeval (fun a ↦ mixedJet G a 0) Q) := by
  have hYZ : (fun a ↦ mixedJet G a 0) =
      (fun a ↦ mixedJet (uTrunc n G) a 0) + (fun a ↦ mixedJet (G - uTrunc n G) a 0) := by
    funext a
    rw [Pi.add_apply, ← mixedJet_add, add_sub_cancel]
  have h := mvPolynomial_aeval_add_sub_aeval_mem (uIdeal n : Ideal (MvPowerSeries (Fin 2) ℂ))
    (fun a ↦ mixedJet (uTrunc n G) a 0) (fun a ↦ mixedJet (G - uTrunc n G) a 0)
    (fun a ↦ mixedJet_sub_uTrunc_mem_uIdeal G n a 0) Q
  rw [← hYZ, mem_uIdeal_iff] at h
  have h' := h k hk
  rw [map_sub, sub_eq_zero] at h'
  exact h'.symm

/-- **The truncation identity.** Let `P(δ^• G) = 0` and let all layers below `h` of the
evaluated gradient `G_i = (∂P/∂y_i)(δ^• G)` vanish. Then for every `n > h`

`(Σ_{i ∈ vars P} n^i [u^h] G_i) · [uⁿ] G = -[u^{n+h}] P(δ^• H_n)`,  `H_n = Σ_{m < n} [u^m] G u^m`.

(First-order Taylor expansion at the jet of `H_n` with increment the jet of `G - H_n ∈ (uⁿ)`; the
quadratic remainder lies in `(u^{2n})` and `2n > n + h`; `(∂P/∂y_i)(δ^• H_n) ≡ G_i` mod `uⁿ`.) -/
theorem lowTD_linearised (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ))
    (G : MvPowerSeries (Fin 2) ℂ) (hP : MvPolynomial.aeval (fun a ↦ mixedJet G a 0) P = 0)
    (h n : ℕ) (hhn : h < n)
    (hh : ∀ i, ∀ k < h,
      uLayer k (MvPolynomial.aeval (fun a ↦ mixedJet G a 0) (MvPolynomial.pderiv i P)) = 0) :
    (∑ i ∈ P.vars, (n : ℂ⟦X⟧) ^ i *
        uLayer h (MvPolynomial.aeval (fun a ↦ mixedJet G a 0) (MvPolynomial.pderiv i P))) *
        uLayer n G =
      -uLayer (n + h) (MvPolynomial.aeval (fun a ↦ mixedJet (uTrunc n G) a 0) P) := by
  have hYZ : (fun a ↦ mixedJet G a 0) =
      (fun a ↦ mixedJet (uTrunc n G) a 0) + (fun a ↦ mixedJet (G - uTrunc n G) a 0) := by
    funext a
    rw [Pi.add_apply, ← mixedJet_add, add_sub_cancel]
  have hZ : ∀ a, mixedJet (G - uTrunc n G) a 0 ∈ uIdeal n := fun a ↦
    mixedJet_sub_uTrunc_mem_uIdeal G n a 0
  have hterm : ∀ i ∈ P.vars,
      uLayer (n + h) (MvPolynomial.aeval (fun a ↦ mixedJet (uTrunc n G) a 0)
        (MvPolynomial.pderiv i P) * mixedJet (G - uTrunc n G) i 0) =
      (n : ℂ⟦X⟧) ^ i *
        uLayer h (MvPolynomial.aeval (fun a ↦ mixedJet G a 0) (MvPolynomial.pderiv i P)) *
        uLayer n G := by
    intro i _
    rw [uLayer_mul_of_mem_uIdeal (hZ i) fun k hk ↦ by
      rw [lowTD_uLayer_aeval_uTrunc G _ (hk.trans hhn)]
      exact hh i k hk, lowTD_uLayer_aeval_uTrunc G _ hhn, uLayer_mixedJet_sub_uTrunc,
      iterDeriv, Function.iterate_zero, id]
    ring
  have hT := mvPolynomial_aeval_add_sub_linear_mem_sq
    (uIdeal n : Ideal (MvPowerSeries (Fin 2) ℂ)) (fun a ↦ mixedJet (uTrunc n G) a 0)
    (fun a ↦ mixedJet (G - uTrunc n G) a 0) hZ P P.vars subset_rfl
  rw [← hYZ, hP, uIdeal_sq, mem_uIdeal_iff] at hT
  have hT' := hT (n + h) (by omega)
  rw [map_sub, map_sub, map_zero, map_sum, Finset.sum_congr rfl hterm] at hT'
  rw [Finset.sum_mul]
  linear_combination -hT'

/-- The coefficient of the product of two series of `q`-degrees at most `b` and `c` at
`q^{b+c}` is the product of their top coefficients. -/
theorem lowTD_coeff_mul_top (f g : ℂ⟦X⟧) (b c : ℕ)
    (hf : ∀ a, b < a → PowerSeries.coeff a f = 0) (hg : ∀ a, c < a → PowerSeries.coeff a g = 0) :
    PowerSeries.coeff (b + c) (f * g) = PowerSeries.coeff b f * PowerSeries.coeff c g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (b, c)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij
    by_cases hi : b < i
    · rw [hf i hi, zero_mul]
    · have hj : c < j := by
        by_contra hj
        exact hne (by rw [show i = b by omega, show j = c by omega])
      rw [hg j hj, mul_zero]
  · intro h
    simp at h

/-- **Eventually fixed leading degree.** Let `g_i ∈ ℂ⟦q⟧` (`i ∈ s`) have `q`-degree at most `D`,
not all zero. Then there are `b` and `E` such that for every `N > E` the series
`L_N = Σ_{i ∈ s} N^i g_i` has `q`-degree at most `b` and a non-zero coefficient at `q^b`. -/
theorem lowTD_exists_lead (s : Finset ℕ) (g : ℕ → ℂ⟦X⟧) (D : ℕ)
    (hD : ∀ i ∈ s, ∀ a, D < a → PowerSeries.coeff a (g i) = 0) (hne : ∃ i ∈ s, g i ≠ 0) :
    ∃ b E : ℕ, ∀ N : ℕ, E < N →
      (∀ a, b < a → PowerSeries.coeff a (∑ i ∈ s, (N : ℂ⟦X⟧) ^ i * g i) = 0) ∧
        PowerSeries.coeff b (∑ i ∈ s, (N : ℂ⟦X⟧) ^ i * g i) ≠ 0 := by
  classical
  have hcoeff : ∀ (N a : ℕ), PowerSeries.coeff a (∑ i ∈ s, (N : ℂ⟦X⟧) ^ i * g i) =
      ∑ i ∈ s, (N : ℂ) ^ i * PowerSeries.coeff a (g i) := by
    intro N a
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ lowTD_coeff_natCast_pow_mul a N i (g i)
  have hex : ∃ a, ∃ i ∈ s, PowerSeries.coeff a (g i) ≠ 0 := by
    obtain ⟨i, hi, hgi⟩ := hne
    obtain ⟨a, ha⟩ : ∃ a, PowerSeries.coeff a (g i) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hgi (PowerSeries.ext fun a ↦ by rw [hc a, map_zero])
    exact ⟨a, i, hi, ha⟩
  obtain ⟨a₀, i₀, hi₀, ha₀⟩ := hex
  have ha₀D : a₀ ≤ D := by
    by_contra hlt
    exact ha₀ (hD i₀ hi₀ a₀ (by omega))
  set b := Nat.findGreatest (fun a ↦ ∃ i ∈ s, PowerSeries.coeff a (g i) ≠ 0) D
  have hb : ∃ i ∈ s, PowerSeries.coeff b (g i) ≠ 0 :=
    Nat.findGreatest_spec (P := fun a ↦ ∃ i ∈ s, PowerSeries.coeff a (g i) ≠ 0) ha₀D
      ⟨i₀, hi₀, ha₀⟩
  have hgt : ∀ a, b < a → ∀ i ∈ s, PowerSeries.coeff a (g i) = 0 := by
    intro a ha i hi
    by_cases haD : a ≤ D
    · have := Nat.findGreatest_is_greatest ha haD
      push Not at this
      exact this i hi
    · exact hD i hi a (by omega)
  set ℓ : ℂ[X] := ∑ i ∈ s, Polynomial.C (PowerSeries.coeff b (g i)) * Polynomial.X ^ i
  have hℓ : ℓ ≠ 0 := by
    obtain ⟨i₁, hi₁, hb₁⟩ := hb
    intro h0
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff i₁) h0
    simp only [ℓ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ absurd hi₁ h)] at hc
    simp only [↓reduceIte] at hc
    exact hb₁ hc
  have hfin : {N : ℕ | ℓ.IsRoot (N : ℂ)}.Finite := by
    by_contra hinf
    apply hℓ
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.Infinite.image (f := fun r : ℕ ↦ (r : ℂ))
      (Nat.cast_injective.injOn) hinf)
    rintro _ ⟨r, hr, rfl⟩
    exact hr
  obtain ⟨E, hE⟩ := hfin.bddAbove
  refine ⟨b, E, fun N hN ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
  · rw [hcoeff]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hgt a ha i hi, mul_zero]
  · have hroot : ¬ ℓ.IsRoot (N : ℂ) := fun hr ↦ absurd (hE hr) (by omega)
    rw [hcoeff]
    intro h0
    apply hroot
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm]

end Ising3D
