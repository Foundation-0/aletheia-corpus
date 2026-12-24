/- Reading edition
Uses the Galois share kernel hypothesis to continue the logarithmically weighted prime
series of a nonprincipal Dirichlet character holomorphically to Re w > 1/2.
-/

module

public import P.ZeroEstimates.W.WeightedFrobeniusSeriesContinuation
public import P.ZeroEstimates.C.CyclotomicFrobeniusCharacterIdentity
public import P.ZeroEstimates.C.CyclotomicCharacterSumVanishing
public import P.ZeroEstimates.P.PrimeSupportedDirichletSeries

@[expose] public section

namespace ZeroEstimates.FieldBounds

open NumberField

theorem character_log_prime_sum_extension (hB : galoisShareKernelHypothesis) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, hCyclotomicSpec⟩ := weighted_share_sum_sub_pole_extension (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (dirichletValueOnGalois N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, dirichletValueOnGalois N χ c * (frobeniusShare (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have hDiscrAbsPos : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have hNPos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have hGZeroOnPrimesOutside : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have hNotDvdN : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd hNPos h; omega
    have hNotDvdDiscr : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd hDiscrAbsPos (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [sum_char_mul_frobenius_share_eq N χ hp hNotDvdN hNotDvdDiscr, sub_self]
  have hdiff := prime_lSeries_differentiable_of_finite hGZeroOnPrimesOutside
  refine ⟨fun w => G w - LSeries (ZeroEstimates.primeRestriction g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have hLSeriesFSecondSummable : LSeriesSummable (ZeroEstimates.primeRestriction f₂) w := by
    have h := ZeroEstimates.prime_logMul_lSeries_summable (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, ZeroEstimates.primeRestriction, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hLSeriesGSummable : LSeriesSummable (ZeroEstimates.primeRestriction g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, ZeroEstimates.prime_restriction_eq_zero_of_notMem hGZeroOnPrimesOutside hn]
  have hsplit : ZeroEstimates.primeRestriction f₁ = ZeroEstimates.primeRestriction f₂ + ZeroEstimates.primeRestriction g := by
    funext n
    simp only [ZeroEstimates.primeRestriction, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := ZeroEstimates.prime_tsum_eq_lSeries f₁ w
  have h₂ := ZeroEstimates.prime_tsum_eq_lSeries f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (ZeroEstimates.primeRestriction g) w = _
  rw [hCyclotomicSpec w hw, sum_cyclotomic_char_eq_zero hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add hLSeriesFSecondSummable hLSeriesGSummable]
  ring

end ZeroEstimates.FieldBounds
