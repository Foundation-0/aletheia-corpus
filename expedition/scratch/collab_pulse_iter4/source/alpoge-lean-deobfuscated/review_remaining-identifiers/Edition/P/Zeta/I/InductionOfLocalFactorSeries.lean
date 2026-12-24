/- Reading edition
Matches primes of a number field with rational primes and power indices via norms, showing
the induced Dirichlet series over ℚ equals the original for Re s > 1.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.F.FrobeniusAverageOverRationalPrimes
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain

noncomputable section

private lemma two_le_abs_norm5 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma cpow_eq_of_pow_eq {a b k n : ℕ} (h : a ^ k = b ^ n) (s : ℂ) :
    (a : ℂ) ^ (-((k : ℂ) * s)) = (b : ℂ) ^ (-((n : ℂ) * s)) := by
  rw [← mul_neg, ← mul_neg, Complex.natCast_cpow_natCast_mul, Complex.natCast_cpow_natCast_mul]
  congr 1
  exact_mod_cast h

variable {K : Type} [Field K] [NumberField K]

private lemma comap_ring_of_integers_ne_bot (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) ≠ ⊥ := by
  obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  exact Ideal.comap_ne_bot_of_integral_mem hx0 hxv
    (IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral x))

private def rationalPrimeBelow (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)), by haveI := v.isPrime; infer_instance,
    comap_ring_of_integers_ne_bot v⟩

private lemma absNorm_eq_pow_contraction (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm v.asIdeal = Ideal.absNorm (rationalPrimeBelow v).asIdeal ^ f := by
  haveI : Module.Finite (𝓞 ℚ) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : v.asIdeal.LiesOver (rationalPrimeBelow v).asIdeal := ⟨rfl⟩
  haveI := v.isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (rationalPrimeBelow v).asIdeal v.asIdeal
  refine ⟨v.asIdeal.inertiaDeg (𝓞 ℚ), ?_, e.symm⟩
  by_contra hf
  have h0 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 0 := by omega
  rw [h0, pow_zero] at e
  have := two_le_abs_norm5 v
  omega

private def residueDegree4 (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (absNorm_eq_pow_contraction v).choose

private def placePowerIndex (vj : HeightOneSpectrum (𝓞 K) × ℕ) : HeightOneSpectrum (𝓞 ℚ) × ℕ :=
  (rationalPrimeBelow vj.1, residueDegree4 vj.1 * (vj.2 + 1) - 1)

private lemma placePowerIndex_eq_iff (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (p : HeightOneSpectrum (𝓞 ℚ))
    (m : ℕ) : placePowerIndex (v, j) = (p, m) ↔
      v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ j + 1 ∧
        Ideal.absNorm v.asIdeal ^ (j + 1) = Ideal.absNorm p.asIdeal ^ (m + 1) := by
  obtain ⟨h1, h2⟩ := (absNorm_eq_pow_contraction v).choose_spec
  have hpos : 1 ≤ residueDegree4 v * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by unfold residueDegree4; positivity)
  show (rationalPrimeBelow v, residueDegree4 v * (j + 1) - 1) = (p, m) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, by omega, ?_⟩
    rw [Nat.sub_add_cancel hpos, h2, ← pow_mul]
    rfl
  · rintro ⟨hc, -, hNormPowEq⟩
    have hp : rationalPrimeBelow v = p := HeightOneSpectrum.ext hc
    subst hp
    refine ⟨rfl, ?_⟩
    rw [h2, ← pow_mul] at hNormPowEq
    have := Nat.pow_right_injective (two_le_abs_norm5 (rationalPrimeBelow v)) hNormPowEq
    change residueDegree4 v * (j + 1) = m + 1 at this
    rw [this, Nat.add_sub_cancel]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem series_induction_eq [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLogSeries (K := ℚ) (inducedFunction2 (fixingSubgroup3 K M) (pullbackClassFunction φ)) s = artinLogSeries φ s := by
  have key : ∀ c : HeightOneSpectrum (𝓞 ℚ) × ℕ,
      ∑' b : placePowerIndex (K := K) ⁻¹' {c}, artinLogTerm φ s (b : HeightOneSpectrum (𝓞 K) × ℕ) =
        artinLogTerm (inducedFunction2 (fixingSubgroup3 K M) (pullbackClassFunction φ)) s c := by
    rintro ⟨p, m⟩
    have hmem : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, b ∈ placePowerIndex (K := K) ⁻¹' {(p, m)} ↔
        b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ b.2 + 1 ∧
          Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (m + 1) := by
      rintro ⟨v, j⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact placePowerIndex_eq_iff v j p m
    have hfin : (placePowerIndex (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)).Finite := by
      refine (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K)
        (Ideal.absNorm p.asIdeal ^ (m + 1))).preimage
          (fun a _ b _ h => HeightOneSpectrum.ext h)).prod
            (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ (m + 1)))).subset ?_
      rintro ⟨v, j⟩ hb
      obtain ⟨-, -, hMemSupport4⟩ := (hmem (v, j)).mp hb
      have h2 := two_le_abs_norm5 v
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · show Ideal.absNorm v.asIdeal ≤ _
        rw [← hMemSupport4]
        exact Nat.le_self_pow (by omega) _
      · show j ≤ _
        rw [← hMemSupport4]
        have hj : j + 1 ≤ 2 ^ (j + 1) := by
          first
            | exact (Nat.lt_two_pow_self).le
            | exact (Nat.lt_two_pow_self (j + 1)).le
        calc j ≤ j + 1 := by omega
          _ ≤ 2 ^ (j + 1) := hj
          _ ≤ _ := Nat.pow_le_pow_left h2 _
    have hFibreTerm : ∀ b : (placePowerIndex (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
        artinLogTerm φ s b.1 = averageFrobeniusValue φ b.1.1 (b.1.2 + 1) / ((b.1.2 + 1 : ℕ) : ℂ) *
          (Ideal.absNorm p.asIdeal : ℂ) ^ (-(((m : ℂ) + 1) * s)) := by
      rintro ⟨⟨v, j⟩, hb⟩
      obtain ⟨-, -, hMemSupport4⟩ := (hmem (v, j)).mp hb
      have hc := cpow_eq_of_pow_eq hMemSupport4 s
      push_cast at hc
      simp only [artinLogTerm]
      rw [hc]
      push_cast
      ring
    have hS : {vj : HeightOneSpectrum (𝓞 K) × ℕ |
        vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (m + 1)} =
        (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) '' (placePowerIndex (K := K) ⁻¹' {(p, m)}) := by
      ext ⟨v, j⟩
      constructor
      · rintro ⟨hc, hj, hMemSupport4⟩
        refine ⟨(v, j - 1), (hmem (v, j - 1)).mpr ⟨hc, by omega, ?_⟩, ?_⟩
        · rw [Nat.sub_add_cancel hj]
          exact hMemSupport4
        · simp only [Prod.mk.injEq, true_and]
          omega
      · rintro ⟨⟨w, i⟩, hb, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hmem (w, i)).mp hb
    have hinj : Function.Injective (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) := by
      rintro ⟨a, i⟩ ⟨b, k⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Prod.mk.injEq, true_and]
      omega
    have h1 : ∑' b : (placePowerIndex (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
        averageFrobeniusValue φ b.1.1 (b.1.2 + 1) / ((b.1.2 + 1 : ℕ) : ℂ) =
        ∑ᶠ b ∈ (placePowerIndex (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
          averageFrobeniusValue φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) := by
      rw [tsum_subtype (placePowerIndex (K := K) ⁻¹' {(p, m)})
        (fun b : HeightOneSpectrum (𝓞 K) × ℕ => averageFrobeniusValue φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ)),
        tsum_eq_finsum (hfin.subset (Set.support_indicator_subset)), finsum_mem_def]
    have h2 : ∑ᶠ b ∈ (placePowerIndex (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
          averageFrobeniusValue φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) =
        ∑ᶠ vj ∈ (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) ''
          (placePowerIndex (K := K) ⁻¹' {(p, m)}), averageFrobeniusValue φ vj.1 vj.2 / (vj.2 : ℂ) :=
      (finsum_mem_image (f := fun vj : HeightOneSpectrum (𝓞 K) × ℕ =>
        averageFrobeniusValue φ vj.1 vj.2 / (vj.2 : ℂ)) hinj.injOn).symm
    have hloc := averageFrobeniusValue_over_rational_prime φ p (m + 1) (by omega)
    rw [tsum_congr hFibreTerm, tsum_mul_right, h1, h2, ← hS]
    change (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (m + 1)),
        averageFrobeniusValue φ vj.1 vj.2 / (vj.2 : ℂ)) * _ = _
    rw [← hloc]
    simp only [artinLogTerm]
    push_cast
    ring
  have hFibrewiseHasSum := (summable_artinLogTerm φ hs).hasSum.tsum_fiberwise placePowerIndex
  rw [show (fun c => ∑' b : placePowerIndex (K := K) ⁻¹' {c}, artinLogTerm φ s (b : HeightOneSpectrum (𝓞 K) × ℕ)) =
    artinLogTerm (inducedFunction2 (fixingSubgroup3 K M) (pullbackClassFunction φ)) s from funext key] at hFibrewiseHasSum
  exact hFibrewiseHasSum.tsum_eq

end

end ZetaTheory.LocalFactors
