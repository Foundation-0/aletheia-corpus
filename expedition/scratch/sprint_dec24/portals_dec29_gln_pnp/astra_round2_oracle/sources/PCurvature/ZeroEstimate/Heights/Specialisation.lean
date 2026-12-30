import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

namespace PCurvatureTheory.Zero.Heights
open Function
variable {R B σ : Type} [CommRing R] [CommRing B] [IsDomain B]

theorem exists_over [IsNoetherianRing R] (f : R →+* B) (hf : f.FiniteType) {b : B} (hb : b ≠ 0) (hi : Injective f) :
    ∃ c ≠ 0, ∀ P : Ideal R, P.IsPrime → c ∉ P → ∃ Q : Ideal B, Q.IsPrime ∧ b ∉ Q ∧ Q.comap f = P := by
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 <|
    PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.1 hf) (PrimeSpectrum.isConstructible_basicOpen (f := b))
  have h : PrimeSpectrum.comap f ⟨⊥, inferInstance⟩ ∈ S.toSet := hS ▸ ⟨_, by simpa using hb, rfl⟩
  obtain ⟨C, hC, hg, hc⟩ := Set.mem_iUnion₂.1 h
  refine ⟨C.f, fun e => hc (by simp [e]), fun P hP hcP => ?_⟩
  have h : (⟨P, hP⟩ : PrimeSpectrum R) ∈ S.toSet := Set.mem_iUnion₂.2 ⟨C, hC, fun x hx => by
    rw [(map_eq_zero_iff f hi).1 (show f x = 0 from hg hx)]; exact P.zero_mem, by simpa using hcP⟩
  rw [hS] at h
  obtain ⟨Q, hQ, e⟩ := h
  exact ⟨Q.1, Q.2, hQ, congr(($e).1)⟩

theorem jacobson_int : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  obtain rfl | h := eq_or_ne P ⊥
  · refine eq_bot_iff.2 fun x hx => Ideal.mem_bot.2 ?_
    have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx 3)
    omega
  · have := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem exists_residue [Algebra.FiniteType ℤ B] {b : B} (hb : b ≠ 0) :
    ∃ (k : Type) (_ : Field k) (φ : B →+* k), Surjective φ ∧ φ b ≠ 0 ∧ ¬CharZero k := by
  have := jacobson_int
  have h : b ∉ (⊥ : Ideal B).jacobson := by
    rwa [isJacobsonRing_iff_prime_eq.1 (isJacobsonRing_of_finiteType (A := ℤ)) (⊥ : Ideal B) inferInstance]
  simp only [Ideal.jacobson, Ideal.mem_sInf, not_forall] at h
  obtain ⟨m, ⟨-, hm⟩, h⟩ := h
  obtain ⟨k, _, φ, hφ, h⟩ : ∃ (k : Type) (_ : Field k) (φ : B →+* k), Surjective φ ∧ φ b ≠ 0 :=
    ⟨B ⧸ m, Ideal.Quotient.field m, Ideal.Quotient.mk m, Ideal.Quotient.mk_surjective, mt Ideal.Quotient.eq_zero_iff_mem.1 h⟩
  refine ⟨k, _, φ, hφ, h, fun _ => ?_⟩
  have := Algebra.FiniteType.of_surjective φ.toIntAlgHom hφ
  have := finite_of_finite_type_of_isJacobsonRing ℤ k
  exact Int.not_isField (isField_of_isIntegral_of_isField (algebraMap ℤ k).injective_int (Field.toIsField k))

theorem specialise [IsDomain R] [Algebra R B] [Finite σ] (hR : Algebra.FiniteType ℤ R) (hB : Algebra.FiniteType R B)
    {z : σ → B} (hz : AlgebraicIndependent R z) {b : B} (hb : b ≠ 0) :
    ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L) (φ : R →+* k) (ψ : B →+* L), ¬CharZero k ∧ Infinite k ∧ IsAlgClosed L ∧
      ψ.comp (algebraMap R B) = (algebraMap k L).comp φ ∧ ψ b ≠ 0 ∧ AlgebraicIndependent k (ψ ∘ z) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨c, hc, h⟩ := exists_over (MvPolynomial.aeval (R := R) z).toRingHom
    (.of_comp_finiteType (f := algebraMap R _) (by
      rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]; exact RingHom.finiteType_algebraMap.2 hB)) hb hz
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hc
  obtain ⟨k, _, φ, hφ, hd, hk⟩ := exists_residue hd
  obtain ⟨Q, _, hb, hQ⟩ := h (RingHom.ker (MvPolynomial.map φ)) (RingHom.ker_isPrime _)
    (MvPolynomial.ne_zero_iff.2 ⟨d, by rwa [MvPolynomial.coeff_map]⟩)
  obtain ⟨L, _, _, ψ, hψ⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (ψ : B →+* L), ∀ x, ψ x = 0 ↔ x ∈ Q :=
    ⟨AlgebraicClosure Q.ResidueField, inferInstance, inferInstance, (algebraMap Q.ResidueField _).comp (algebraMap B _), fun x => by
      rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]⟩
  have key (P) : ψ (MvPolynomial.aeval z P) = 0 ↔ MvPolynomial.map φ P = 0 := (hψ _).trans (SetLike.ext_iff.1 hQ P)
  obtain ⟨g, hg⟩ : ∃ g : k →+* L, g.comp φ = ψ.comp (algebraMap R B) :=
    ⟨φ.liftOfSurjective hφ ⟨ψ.comp (algebraMap R B), fun x (hx : φ x = 0) => by simpa [hx] using key (.C x)⟩, RingHom.liftOfRightInverse_comp ..⟩
  let := g.toAlgebra
  have hz : AlgebraicIndependent k (ψ ∘ z) := algebraicIndependent_iff.2 fun P hP => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective φ hφ P
    rw [← key, ← hP, MvPolynomial.map_aeval, ← hg, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have := IsAlgClosure.isAlgClosed k (K := algebraicClosure k L)
  exact ⟨algebraicClosure k L, L, inferInstance, inferInstance, inferInstance, (algebraMap k _).comp φ, ψ,
    fun _ => hk (algebraMap k (algebraicClosure k L)).charZero, inferInstance, ‹_›, hg.symm, mt (hψ b).1 hb, hz.algebraicClosure⟩

end PCurvatureTheory.Zero.Heights
