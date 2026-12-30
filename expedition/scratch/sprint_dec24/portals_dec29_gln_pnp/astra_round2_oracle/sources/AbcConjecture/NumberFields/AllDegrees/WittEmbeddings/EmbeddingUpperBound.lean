import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem card_ringHom_witt_le_finrank (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* Witt P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* Witt P) ≃ (𝓞 𝔽 →ₐ[ℤ] Witt P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* Witt P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* Witt P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] Witt P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (Witt P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end AbcNumberFields.DegreeFree
