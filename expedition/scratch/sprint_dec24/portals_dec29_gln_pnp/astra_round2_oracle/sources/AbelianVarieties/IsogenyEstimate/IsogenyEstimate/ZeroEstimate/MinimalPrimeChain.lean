import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

theorem dim_pol : ringKrullDim Pol = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem exists_e {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
    (hp : p ∈ I.minimalPrimes) : ∃ e : R, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I := by
  classical
  have hpP : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let S := hfin.toFinset.erase p
  let A : Ideal R := S.inf id
  have hA : ¬ A ≤ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' hpP).1 h
    have hq' := Finset.mem_erase.1 hq
    have hqm : q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hq'.2
    exact hq'.1 (le_antisymm hqp (hp.2 hqm.1 hqp))
  obtain ⟨e, heA, hep⟩ := SetLike.not_le_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I.radical)
    (IsNoetherian.noetherian I.radical)
  refine ⟨e ^ c, fun h => hep (hpP.mem_of_pow_mem _ h), c, ?_⟩
  rw [← Ideal.span_singleton_pow, ← mul_pow]
  refine le_trans (Ideal.pow_right_mono ?_ c) hc
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_le_right
  · have hqS : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le hqS : A ≤ id q) heA

theorem chain (I : ℕ → Ideal Pol) (q : Ideal Pol) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (hbad : ∀ r < 9, ¬ ∃ p : Ideal Pol, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum Pol), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP hPq
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', hP'P⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, hP'P.trans hPq⟩ (hbad n (by omega))
    · obtain ⟨s, hs, hsl⟩ := ih (by omega) P' hP' (hP'P.trans hPq)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [hsl]
        exact lt_of_le_of_ne hP'P heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

theorem minimal_prime_chain : IsogenyEstimate.TranscendenceArgument.Z.Z1a := by
  intro I q hq hmono h9
  by_contra hno
  have hbad : ∀ r < 9, ¬ ∃ p : Ideal Pol, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := exists_e (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le h9
  obtain ⟨s, hs, -⟩ := chain I q hmono hbad 9 le_rfl P hP hPq
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have h8 : Order.krullDim (PrimeSpectrum Pol) = 8 := dim_pol
  rw [h8] at h
  exact absurd h (by decide)

end IsogenyEstimate.TranscendenceArgument
