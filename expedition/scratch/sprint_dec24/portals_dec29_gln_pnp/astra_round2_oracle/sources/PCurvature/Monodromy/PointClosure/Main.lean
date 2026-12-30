import PCurvature.Monodromy.PointClosure.MatrixEmbedding
import PCurvature.Monodromy.PointClosure.Jets
import Mathlib.RingTheory.NoetherNormalization

namespace PCurvatureTheory.Monodromy
open MvPolynomial Module
variable {F K ξ : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ξ]

theorem exists_dimension (z : ξ → K) (hz : ∃ i, Transcendental F (z i)) : ∃ d > 0,
    (∃ (ν : ℕ) (ζ : MvPolynomial ξ F →ₐ[F] Matrix (Fin ν) (Fin ν) (MvPolynomial (Fin d) F)), ∀ f, ζ f = 0 ↔ aeval z f = 0) ∧
    ∀ k, (k + d - 1).choose d ≤ finrank K (MvPolynomial ξ K ⧸ point z ^ k ⊔ closure (algebraMap F K) z) := by
  obtain ⟨A, _, _, q, j, hq, hj, e⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra F A) (q : MvPolynomial ξ F →ₐ[F] A) (j : A →ₐ[F] K),
      Function.Surjective q ∧ Function.Injective j ∧ ∀ f, j (q f) = aeval z f :=
    ⟨(aeval (R := F) z).range, inferInstance, inferInstance, (aeval z).rangeRestrict, Subalgebra.val _,
      AlgHom.rangeRestrict_surjective _, Subtype.val_injective, fun _ => rfl⟩
  have := hj.isDomain j
  have : Infinite F := .of_injective _ Nat.cast_injective
  have := Algebra.FiniteType.of_surjective q hq
  obtain ⟨d, g, hg, fin⟩ := exists_finite_inj_algHom_of_fg F A
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    obtain ⟨i, hi⟩ := hz
    have := fin.comp (.of_surjective (Algebra.ofId F _) (C_surjective (Fin 0)))
    rw [Algebra.comp_ofId] at this
    have : IsIntegral F (q (X i)) := RingHom.Finite.to_isIntegral this _
    exact hi (by simpa [e] using (this.map j).isAlgebraic)
  refine ⟨d, hd, ?_, ?_⟩
  · obtain ⟨ν, ζ, hζ⟩ := Variety.fits_finite g hg fin
    exact ⟨ν, ζ.comp q, fun f => by rw [← e, map_eq_zero_iff j hj, AlgHom.comp_apply, map_eq_zero_iff ζ hζ]⟩
  rintro (_ | k)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  choose p hp using fun i => hq (g (X i))
  have e : (aeval fun i => aeval z (p i)) = j.comp g := algHom_ext fun i => by rw [aeval_X, ← e, hp, AlgHom.comp_apply]
  rw [show k + 1 + d - 1 = k + d by omega]
  refine Variety.le_finrank_jets z p ?_ k
  rw [AlgebraicIndependent, e]
  exact hj.comp hg

end PCurvatureTheory.Monodromy
