import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements

namespace AbcNumberFields.Relative

open NumberField IsDedekindDomain

namespace ResiduePrime

theorem apply_natCast {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem exists_char {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end ResiduePrime

open ResiduePrime in
theorem residuePrime : ResiduePrime := by
  intro F _ _ P
  obtain ⟨q, hq, hqmem, hmem, hle⟩ := exists_char P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [apply_natCast]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr hqmem
  · rw [apply_natCast]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end AbcNumberFields.Relative
