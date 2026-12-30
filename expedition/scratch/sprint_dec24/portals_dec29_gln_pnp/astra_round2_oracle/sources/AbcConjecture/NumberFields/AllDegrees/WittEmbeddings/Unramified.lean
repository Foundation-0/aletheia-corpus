import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.WittVectors

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem natCast_notMem_ker_res_sq (P : Nat.Primes) (τ : 𝓞 𝔽 →+* Witt P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.res ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hmap : (RingHom.ker (Pair.res ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : Witt P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Witt.mem_span_iff_coeff_zero]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : Witt P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmap 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : Witt P).coeff 0 = 0 :=
    (Witt.mem_span_iff_coeff_zero P _).mp (Ideal.mem_span_singleton_self _)
  have hne : ((P : ℕ) : Witt P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have hone : ((P : ℕ) : Witt P) * w = 1 := by
    refine (mul_left_cancel₀ hne ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (Witt.isUnit_iff_coeff_zero_ne_zero P _).mp (IsUnit.of_mul_eq_one _ hone) hz

end AbcNumberFields.DegreeFree
