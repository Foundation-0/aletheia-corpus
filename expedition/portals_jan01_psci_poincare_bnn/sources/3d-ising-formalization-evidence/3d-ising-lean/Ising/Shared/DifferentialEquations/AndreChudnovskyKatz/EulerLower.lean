import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage E: an Euler-product lower bound for `ζ_K`

`ack_prod_one_add_le_dedekindZeta`: for a finite set `S` of nonzero prime ideals of the ring of
integers of a number field `K` and a real `s > 1`,
`∏_{𝔭 ∈ S} (1 + N𝔭 ^ (-s)) ≤ ζ_K(s)`.

Helpers (Mathlib has no Euler product or summability statement for `dedekindZeta`):

* `ack_euler_lseriesSummable` — the Dedekind L-series is summable for `re s > 1`;
* `ack_euler_hasSum_re_dedekindZeta` — for real `s > 1`, `re ζ_K(s)` is the sum of the real
  series `Σ_n #{I | N(I) = n} · n ^ (-s)`;
* `ack_euler_card_filter_le`, `ack_euler_sum_le_dedekindZeta` — a finite sum of `N(I) ^ (-s)`
  over distinct ideals is at most `re ζ_K(s)`;
* `ack_euler_prod_injOn` — squarefree products of nonzero primes determine their factors.
-/

open Polynomial NumberField

namespace Ising3D

/-- The L-series of the ideal-counting function `n ↦ #{I ⊆ 𝓞 K | N(I) = n}` of a number field
is summable for `re s > 1` (the argument inside Mathlib's
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`). -/
theorem ack_euler_lseriesSummable (K : Type*) [Field K] [NumberField K] (s : ℂ)
    (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      Filter.atTop (nhds (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp,
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have h1 := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)) (r := 1) (s := s)
    (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa using h1

/-- For real `s > 1`, the real series `Σ_n #{I | N(I) = n} · n ^ (-s)` converges to the real
part of `ζ_K(s)` (the term `n = 0` vanishes since `0 ^ (-s) = 0`). -/
theorem ack_euler_hasSum_re_dedekindZeta (K : Type*) [Field K] [NumberField K] (s : ℝ)
    (hs : 1 < s) :
    HasSum (fun n : ℕ ↦
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s))
      (dedekindZeta K (s : ℂ)).re := by
  have hsum : HasSum
      (LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (s : ℂ))
      (dedekindZeta K (s : ℂ)) :=
    (ack_euler_lseriesSummable K (s : ℂ) (by simpa using hs)).hasSum
  have hterm : ∀ n : ℕ,
      (LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
        (s : ℂ) n).re =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast n, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [hterm] using Complex.hasSum_re hsum

/-- A finite set of ideals contains at most `#{I | N(I) = n}` ideals of norm `n`. -/
theorem ack_euler_card_filter_le (K : Type*) [Field K] [NumberField K]
    (F : Finset (Ideal (𝓞 K))) (n : ℕ) :
    (F.filter fun I ↦ Ideal.absNorm I = n).card ≤
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).to_subtype
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective
    (fun I ↦ ⟨I.1, (Finset.mem_filter.1 I.2).2⟩)
    (fun I J h ↦ Subtype.ext (Subtype.mk.inj h))

/-- **Finite sub-sums of the Dedekind zeta series.** For a finite set `F` of ideals of `𝓞 K`
and real `s > 1`: `Σ_{I ∈ F} N(I) ^ (-s) ≤ re ζ_K(s)` (the zero ideal contributes
`0 ^ (-s) = 0`). -/
theorem ack_euler_sum_le_dedekindZeta (K : Type*) [Field K] [NumberField K]
    (F : Finset (Ideal (𝓞 K))) (s : ℝ) (hs : 1 < s) :
    ∑ I ∈ F, (Ideal.absNorm I : ℝ) ^ (-s) ≤ (dedekindZeta K (s : ℂ)).re := by
  classical
  rw [Finset.sum_comp (fun n : ℕ ↦ (n : ℝ) ^ (-s)) (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)]
  calc ∑ n ∈ F.image (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I),
        (F.filter fun I ↦ Ideal.absNorm I = n).card • (n : ℝ) ^ (-s)
      ≤ ∑ n ∈ F.image (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I),
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        exact_mod_cast ack_euler_card_filter_le K F n
    _ ≤ (dedekindZeta K (s : ℂ)).re :=
        sum_le_hasSum _ (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (ack_euler_hasSum_re_dedekindZeta K s hs)

/-- **Squarefree products determine their factors.** On the subsets of a finite set `S` of
nonzero prime ideals of `𝓞 K`, the map `T ↦ ∏_{𝔭 ∈ T} 𝔭` is injective (prime avoidance and
maximality of nonzero primes; no unique factorisation needed). -/
theorem ack_euler_prod_injOn (K : Type*) [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, I.IsPrime ∧ I ≠ ⊥) :
    Set.InjOn (fun T : Finset (Ideal (𝓞 K)) ↦ ∏ I ∈ T, I)
      (S.powerset : Set (Finset (Ideal (𝓞 K)))) := by
  have key : ∀ T ∈ S.powerset, ∀ T' ∈ S.powerset,
      ∏ I ∈ T, I = ∏ I ∈ T', I → T ⊆ T' := by
    intro T hT T' hT' h P hP
    rw [Finset.mem_powerset] at hT hT'
    obtain ⟨hPp, -⟩ := hS P (hT hP)
    have hle : ∏ I ∈ T', I ≤ P := by
      rw [← h]
      exact hPp.prod_le.2 ⟨P, hP, le_rfl⟩
    obtain ⟨Q, hQ, hQP⟩ := hPp.prod_le.1 hle
    obtain ⟨hQp, hQ0⟩ := hS Q (hT' hQ)
    have hQP' : Q = P := (hQp.isMaximal hQ0).eq_of_le hPp.ne_top hQP
    exact hQP' ▸ hQ
  intro T hT T' hT' h
  exact Finset.Subset.antisymm (key T hT T' hT' h) (key T' hT' T hT h.symm)

/-- **L-E1, Euler lower bound (squarefree products only).** For a finite set `S` of nonzero
prime ideals of `𝓞 K` and real `s > 1`: `∏_{𝔭 ∈ S} (1 + N𝔭 ^ (-s)) ≤ re ζ_K(s)`.

Proof: `∏_{𝔭 ∈ S} (1 + N𝔭 ^ (-s)) = Σ_{T ⊆ S} N(∏_{𝔭 ∈ T} 𝔭) ^ (-s)` (`Finset.prod_one_add`,
`map_prod` for `Ideal.absNorm`); the map `T ↦ ∏_{𝔭 ∈ T} 𝔭` is injective on subsets of `S`
(prime avoidance `Ideal.IsPrime.prod_le` and maximality of nonzero primes; no unique
factorisation needed) with nonzero values, so the right-hand side is a sub-sum of
`Σ_{I ≠ 0} N(I) ^ (-s) = Σ_n #{I | N(I) = n} n ^ (-s)`, which is the real number
`NumberField.dedekindZeta K s`; the summability of that L-series for `s > 1` comes from
`LSeriesSummable_of_sum_norm_bigO_and_nonneg` and
`NumberField.Ideal.tendsto_norm_le_div_atTop₀`, as in Mathlib's proof of
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. -/
theorem ack_prod_one_add_le_dedekindZeta (K : Type*) [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, I.IsPrime ∧ I ≠ ⊥) (s : ℝ) (hs : 1 < s) :
    ∏ I ∈ S, (1 + (Ideal.absNorm I : ℝ) ^ (-s)) ≤ (dedekindZeta K (s : ℂ)).re := by
  classical
  have hprod : ∀ T ∈ S.powerset, ∏ I ∈ T, (Ideal.absNorm I : ℝ) ^ (-s) =
      (Ideal.absNorm (∏ I ∈ T, I) : ℝ) ^ (-s) := by
    intro T _
    rw [map_prod, Nat.cast_prod, Real.finsetProd_rpow _ _ (fun I _ ↦ Nat.cast_nonneg _)]
  rw [Finset.prod_one_add, Finset.sum_congr rfl hprod,
    ← Finset.sum_image (f := fun J : Ideal (𝓞 K) ↦ (Ideal.absNorm J : ℝ) ^ (-s))
      (ack_euler_prod_injOn K S hS)]
  exact ack_euler_sum_le_dedekindZeta K _ s hs

end Ising3D
