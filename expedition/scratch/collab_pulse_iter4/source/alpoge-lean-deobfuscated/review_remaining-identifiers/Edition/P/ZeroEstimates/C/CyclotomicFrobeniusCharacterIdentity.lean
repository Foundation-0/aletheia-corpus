/- Reading edition
Identifies arithmetic Frobenius with the residue of p modulo N and recovers the character
value at eligible primes by weighting cyclotomic Frobenius shares.
-/

module

public import P.ZeroEstimates.G.GaloisShareKernelHypothesis
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts

@[expose] public section

namespace ZeroEstimates.FieldBounds

open NumberField

namespace CyclotomicFrobenius

theorem cyclotomic_frobenius_eq_prime_mod (N : ℕ) [NeZero N] {p : ℕ} (hPNotDvd : ¬ p ∣ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {P : Ideal (𝓞 (CyclotomicField N ℚ))}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)))
    (hc : IsArithFrobAt ℤ c P) :
    ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N) =
      p := by
  obtain ⟨hPp, hPSpec⟩ := hP
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).toInteger_isPrimitiveRoot
  have hPUnder : P.under ℤ = Ideal.span {(p : ℤ)} := hPSpec.over.symm
  have hN : ((N : ℕ) : 𝓞 (CyclotomicField N ℚ)) ∉ P := by
    intro h
    have h' : ((N : ℕ) : ℤ) ∈ P.under ℤ := by
      show _ ∈ Ideal.comap _ P
      rw [Ideal.mem_comap]
      simpa using h
    rw [hPUnder, Ideal.mem_span_singleton] at h'
    exact hPNotDvd (Int.natCast_dvd_natCast.mp h')
  have h1 := hc.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [hPUnder, Int.card_ideal_quot, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ c hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h1
  exact h1

end CyclotomicFrobenius

theorem sum_char_mul_frobenius_share_eq (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (hPNotDvd : ¬ p ∣ N) (hd : ¬ (p : ℤ) ∣ discr (CyclotomicField N ℚ)) :
    ∑ c, dirichletValueOnGalois N χ c * (frobeniusShare (CyclotomicField N ℚ) c p : ℂ) = χ p := by
  classical
  have key : ∀ c, dirichletValueOnGalois N χ c * (frobeniusShare (CyclotomicField N ℚ) c p : ℂ) =
      χ p * (frobeniusShare (CyclotomicField N ℚ) c p : ℂ) := by
    intro c
    by_cases h : frobeniusShare (CyclotomicField N ℚ) c p = 0
    · simp [h]
    · have h0 : Nat.card {P : Ideal (𝓞 (CyclotomicField N ℚ)) //
          P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)) ∧
          IsArithFrobAt ℤ c P} ≠ 0 := by
        intro h0
        apply h
        simp only [frobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte, h0,
          Nat.cast_zero, zero_div]
      obtain ⟨⟨P, hP, hc⟩⟩ := (Nat.card_ne_zero.mp h0).1
      rw [dirichletValueOnGalois, CyclotomicFrobenius.cyclotomic_frobenius_eq_prime_mod N hPNotDvd c hP hc]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_frobeniusShare_eq_one (CyclotomicField N ℚ) hp hd, Complex.ofReal_one, mul_one]

end ZeroEstimates.FieldBounds
