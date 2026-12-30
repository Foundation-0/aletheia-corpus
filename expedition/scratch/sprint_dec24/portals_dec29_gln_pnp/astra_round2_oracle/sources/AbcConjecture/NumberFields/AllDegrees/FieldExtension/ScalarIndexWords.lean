import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ScalarIndexWords.PowerSplitting
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ScalarIndexWords.Character

namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

section
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem tauAtE_eq_zero_of_dvd (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpm : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.tauAtE p (scalarMatrix ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := tauAtE_scalarMatrix_mul E S p hx hy0
  rw [← hy, tauAtE_scalarMatrix_intCast E S p hm, padicValInt.eq_zero_of_not_dvd hpm] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem tauAtE_scalarMatrix_pow (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.tauAtE p (scalarMatrix ω ι (x ^ k)) (E.st.e ι S) = k * A.tauAtE p (scalarMatrix ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := tauAtE_scalarMatrix_intCast E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, tauAtE_scalarMatrix_mul E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem scalarIndexWords : ScalarIndexWords := by
  intro char words A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.tauAtE ℓ (scalarMatrix ω ι a) (E.st.e ι S) = _
  have hw : A.Word (E.st.e ι S) := (words A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hlogℓ : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hℓm, hβ⟩ := exists_pow_eq_mul_primePart (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := tauAtE_eq_zero_of_dvd E S ℓ hβ0 hm hℓm hβ
  have hℓM : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hαM : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.tauAtE p (scalarMatrix ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine tauAtE_eq_zero_of_dvd E S p hα0 hℓM ?_ hαM
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNα : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hαM
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have hNα' : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNα
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNα'
  have hvα : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have habsα : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hlogα : logNorm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm, lp, habsα, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := tau_scalarMatrix_eq E S char hw hα0
  rw [Arith.tau, tsum_eq_single ℓ (fun p hp => by rw [Arith.tauAt_eq, tα p hp, ENNReal.toReal_zero, mul_zero]),
    Arith.tauAt_eq, hlogα] at hτ
  have hα' : (A.tauAtE ℓ (scalarMatrix ω ι α) (E.st.e ι S)).toReal = j * FiniteLengthSystem.lg S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpow := tauAtE_scalarMatrix_pow E S ℓ ha h
  rw [hab, tauAtE_scalarMatrix_mul E S ℓ hα0 hβ0, tβ, add_zero] at hpow
  have hreal : (h : ℝ) * (A.tauAtE ℓ (scalarMatrix ω ι a) (E.st.e ι S)).toReal = j * FiniteLengthSystem.lg S := by
    rw [← hα', hpow, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hNβ : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact hℓm ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNa0 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hv : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 hβ0), hvα,
      padicValInt.eq_zero_of_not_dvd hNβ, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.tauAtE ℓ (scalarMatrix ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FiniteLengthSystem.lg S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hv
    apply mul_left_cancel₀ hh'.ne'
    rw [hreal, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (tauAtE_scalarMatrix_ne_top E S hw ℓ a)]

end AbcNumberFields.DegreeFree
