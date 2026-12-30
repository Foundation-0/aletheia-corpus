import Mathlib
import AbcConjecture.NumberFields.Effective.Bounds.StatementRational

namespace AbcNumberFields.E.Bounds
open NumberField IsDedekindDomain

noncomputable def eQ : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem ratIntegersEquiv_mem_map_iff (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : eQ x ∈ I.map eQ ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eQ eQ.surjective).1 h
    exact eQ.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem eQ

theorem absNorm_eq_absNorm_map_ratIntegersEquiv (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map eQ) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map eQ) eQ rfl).toEquiv

theorem span_absNorm_eq_map_ratIntegersEquiv (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map eQ := by
  rw [absNorm_eq_absNorm_map_ratIntegersEquiv]
  exact Int.ideal_span_absNorm_eq_self _

theorem intCast_mem_ratIdeal_iff_absNorm_dvd (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_absNorm_eq_map_ratIntegersEquiv, ← ratIntegersEquiv_mem_map_iff, map_intCast, Int.cast_id]

theorem absNorm_ratPrime_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hJ : (v.asIdeal.map eQ).IsPrime := Ideal.map_isPrime_of_equiv eQ
  rw [← span_absNorm_eq_map_ratIntegersEquiv] at hJ
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hJ)

theorem valRat : ValRat := by
  intro v
  refine ⟨absNorm_ratPrime_prime v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← intCast_mem_ratIdeal_iff_absNorm_dvd, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem normInjRat : NormInjRat := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map eQ = w.asIdeal.map eQ := by
    rw [← span_absNorm_eq_map_ratIntegersEquiv, ← span_absNorm_eq_map_ratIntegersEquiv, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← ratIntegersEquiv_mem_map_iff, h', ratIntegersEquiv_mem_map_iff]

end AbcNumberFields.E.Bounds
