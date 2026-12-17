/- Reading edition
Constructs compatible p-adic embeddings, identifies divisibility of integers at a place,
and bounds the product of residue field sizes over places dividing a nonzero integer.
-/

import P.AdditionalResults.P.PadicPrimeIdealOfAlgebraicIntegers
import P.AdditionalResults.G.GaloisActionOnAlgebraicIntegers
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

set_option linter.unusedSectionVars false
namespace Hypotheses

open NumberField AbelianVarietyArithmetic
variable {K : ComplexSubfield} [NumberField K]

theorem exists_padic_embedding_above (w : FinitePlace6 K) : Nonempty (CoordinateRankEmbedding w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hPrime, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* PadicAlgCl p := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 AlgNumbers) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 AlgNumbers))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 AlgNumbers), R.IsPrime → (p : 𝓞 AlgNumbers) ∈ R → ∀ n : ℤ,
      (n : 𝓞 AlgNumbers) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 hPMem n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using hPMem))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 AlgNumbers) ∈ PadicPrimeIdeal.padicPrimeIdeal e := by
    change ‖e ((p : 𝓞 AlgNumbers) : AlgNumbers)‖ < 1
    rw [show ((p : 𝓞 AlgNumbers) : AlgNumbers) = p from map_natCast (algebraMap (𝓞 AlgNumbers) AlgNumbers) p, map_natCast,
      ArithmeticAuxiliaries.norm_nat_cast_lt_one_iff_dvd]
  have hpMem : (p : 𝓞 AlgNumbers) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hPrime
  obtain ⟨g, hg⟩ := GaloisActionOnAlgIntegers.exists_galois_conj_of_under_eq ℚ (PadicPrimeIdeal.padicPrimeIdeal e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime hpMem])
  exact ⟨⟨p, e.comp (g : AlgNumbers →+* AlgNumbers), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem CoordinateRankEmbedding.place_divides_iff_prime_dvd {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (n : ℤ) : placeDividesInt w n ↔ (E.p : ℤ) ∣ n := by
  rw [placeDividesInt, E.above, show (((n : 𝓞 K) : K) : AlgNumbers) = n from map_intCast (algebraMap (𝓞 K) AlgNumbers) n,
    map_intCast, ArithmeticAuxiliaries.norm_int_cast_eq_padic, Padic.norm_intCast_lt_one_iff]

theorem exists_places_dvd_norm_prod_le {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (FinitePlace6 K), (∀ w, w ∈ S ↔ placeDividesInt w n) ∧
    ∏ w ∈ S, residueFieldCard w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : FinitePlace6 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, placeDividesInt, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end Hypotheses
