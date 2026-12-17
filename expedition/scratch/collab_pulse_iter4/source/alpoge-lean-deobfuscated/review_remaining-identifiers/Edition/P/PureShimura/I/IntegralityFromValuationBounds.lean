/- Reading edition
Assuming a projection bounds framework, shows an algebraic complex number with all
valuations away from p at most one becomes integral after multiplying by some power of p.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.P.PadicEmbeddingsAndNormBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open PadicLevelBounds (Place2)

theorem valuation_natCast_eq_one_of_not_dvd6 {l : ℕ} [Fact l.Prime] (v : Place2 l) (m : ℕ) (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  have e := v.nm (m : ℚ_[l])
  rw [map_natCast] at e
  rw [e]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem isIntegral_of_coprime_mul_isIntegral (main_statement_of_inputs4 : PadicLevelBounds.BoundedSplitPrimeForPairs) (p : ℕ) (w : ℂ)
    (hw : ∀ (l : ℕ) [Fact l.Prime] (v : Place2 l), l ≠ p → v.ν w ≤ 1) :
    ∀ m : ℕ, 0 < m → m.Coprime p → IsIntegral ℤ ((m : ℂ) * w) → IsIntegral ℤ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro m0 hkDef hm
  by_cases h1 : m = 1
  · subst h1; simpa using hm
  obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd h1
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' l hl.ne_one
  have lp : l ≠ p := by
    rintro rfl
    have : l ∣ Nat.gcd (l ^ e * k) l := Nat.dvd_gcd hlm dvd_rfl
    rw [hkDef] at this
    exact hl.ne_one (Nat.dvd_one.1 this)
  have hkPos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at m0)
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hlm
    exact hk hlm
  have hex : ∃ a : ℕ, IsIntegral ℤ ((l : ℂ) ^ a * ((k : ℂ) * w)) :=
    ⟨e, by simpa [mul_assoc] using hm⟩
  classical
  have key : IsIntegral ℤ ((k : ℂ) * w) := by
    rcases h : Nat.find hex with _ | a
    · have := Nat.find_spec hex
      rw [h] at this
      simpa using this
    · have s := Nat.find_spec hex
      rw [h] at s
      have hFindMin := Nat.find_min hex (show a < Nat.find hex by omega)
      obtain ⟨v, hWitness⟩ := (main_statement_of_inputs4 l).2.2 _ a _ le_rfl s hFindMin
      have h2 : v.ν ((k : ℂ) * w) ≤ 1 := by
        rw [map_mul, valuation_natCast_eq_one_of_not_dvd6 v k hk, one_mul]
        exact hw l v lp
      have h3 : v.ν ((k : ℂ) * w) ^ (2 * (minpoly ℚ ((k : ℂ) * w)).natDegree) ≤ 1 :=
        pow_le_one₀ (v.ν.nonneg _) h2
      have h4 : (1 : ℝ) < (l : ℝ) ^ (a + 1) :=
        one_lt_pow₀ (by exact_mod_cast hl.one_lt) (Nat.succ_ne_zero a)
      linarith
  have exists_common_fiber_multiplier : k < l ^ e * k := by
    have : 1 < l ^ e := Nat.one_lt_pow e0 hl.one_lt
    nlinarith
  exact ih k exists_common_fiber_multiplier hkPos (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hkDef) key

theorem TorsionValuesFromExplicitBounds (main_statement_of_inputs4 : PadicLevelBounds.BoundedSplitPrimeForPairs) : DiscreteValueAndLogHeightBounds := by
  intro p z hp hz hWitness
  obtain ⟨y, hyNonzero, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz).exists_integral_multiple
  have hN : IsIntegral ℤ (((y.natAbs : ℕ) : ℂ) * z) := by
    rcases Int.natAbs_eq y with h | h
    · rw [h] at hy; simpa [zsmul_eq_mul] using hy
    · have : IsIntegral ℤ (-(y • z)) := hy.neg
      rw [h] at this; simpa [zsmul_eq_mul] using this
  have hNatAbsNe : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hyNonzero
  obtain ⟨j, m, hmp, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hNatAbsNe p hp.ne_one
  rw [hm] at hN
  refine ⟨j, isIntegral_of_coprime_mul_isIntegral main_statement_of_inputs4 p _ ?_ m ?_ ?_ ?_⟩
  · intro l _ v hl
    have lp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h)
    rw [map_mul, map_pow, valuation_natCast_eq_one_of_not_dvd6 v p lp, one_pow, one_mul]
    exact hWitness l v hl
  · exact Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hm; exact hNatAbsNe hm)
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  · convert hN using 1; push_cast; ring

theorem discrete_value_height_bounds_holds : DiscreteValueAndLogHeightBounds := TorsionValuesFromExplicitBounds PadicLevelBounds.HasBoundedProjectiveCoords.main_statement_of_inputs4

end PureShimura2.EffectiveLieBound
