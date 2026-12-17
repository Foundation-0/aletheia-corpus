/- Reading edition
Embeds countable fields of characteristic zero into ℂ. A complex point realizing a prime ideal
in countably many rational variables gives the contradiction needed for the algebraic dependence
witness. Clearing denominators gives an integral witness for the computability argument.
-/

import P.Arithmetic.C.ComputablePolyFamilyClosure
import P.Arithmetic.D.DefinableRelationClosure
import P.Arithmetic.U.UnsatisfiabilityRecursiveEnumerability
import P.Arithmetic.R.RecursivelyEnumerablePredicateClosure
import P.Arithmetic.F.FiniteEnumerationClosure
import P.Arithmetic.B.BiDefinableClosureAndPackage
import P.Vojta.D.DefinableParameterFamilies
import P.Vojta.S.SignedPolynomialEncodingCorrectness
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial V.SchemeSetting2 SearchHeights2
open MvPolynomial

namespace NullstellensatzWitness

theorem nonempty_ringHom_complex_of_countable (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h' : Cardinal.mk s' = Cardinal.mk ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs'
      Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have hle : Cardinal.mk s ≤ Cardinal.mk s' := by
    rw [h', Cardinal.mk_complex]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := hs.1.aevalEquiv
  let ψ : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) →+* ℂ :=
    (MvPolynomial.aeval fun i => ((g i : s') : ℂ)).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have h₁ : Function.Injective
      (MvPolynomial.aeval fun i => ((g i : s') : ℂ) : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :=
    hs'.1.comp _ g.injective
  have hψ : Function.Injective ψ := h₁.comp e.symm.injective
  let _ : Algebra (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hψ
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[Algebra.adjoin ℚ (Set.range ((↑) : s → K))] ℂ).toRingHom⟩

theorem exists_complex_point_of_prime {ι : Type} [Countable ι] (P : Ideal (MvPolynomial ι ℚ)) [P.IsPrime] :
    ∃ z : ι → ℂ, ∀ f, aeval z f = 0 ↔ f ∈ P := by
  have : Countable (MvPolynomial ι ℚ) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have : Countable (MvPolynomial ι ℚ ⧸ P) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι ℚ ⧸ P))).countable
  have : CharZero (MvPolynomial ι ℚ ⧸ P) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : CharZero (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPolynomial ι ℚ ⧸ P) (FractionRing (MvPolynomial ι ℚ ⧸ P)))
  obtain ⟨e⟩ := nonempty_ringHom_complex_of_countable (FractionRing (MvPolynomial ι ℚ ⧸ P))
  let j : MvPolynomial ι ℚ →+* ℂ :=
    (e.comp (algebraMap _ (FractionRing (MvPolynomial ι ℚ ⧸ P)))).comp (Ideal.Quotient.mk P)
  have hj : (aeval fun i => j (X i)).toRingHom = j :=
    MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((aeval fun i => j (X i)).toRingHom.comp C) (j.comp C)) r) fun i => by simp
  refine ⟨fun i => j (X i), fun f => ?_⟩
  change (aeval fun i => j (X i)).toRingHom f = 0 ↔ _
  rw [hj]
  simp [j, map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem val_eq_aeval_of_correctness (hC : SignedPolynomialCorrectness) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : SignedPolynomialCode) :
    p.val x = aeval x (SignedPolynomialCode.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem exists_int_mul_eq_map2 {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem clear : SearchHeights2.CommonDenominatorStep := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : SignedPolynomialCode => map (algebraMap ℤ ℚ) (SignedPolynomialCode.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, hDisjoint⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := exists_complex_point_of_prime P
    have hPairEq : interleave6 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [interleave6]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [hPairEq, val_eq_aeval_of_correctness hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [SelectedAlgebraicIndependent, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 hDisjoint hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, haMem, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, hdSpec, g', hg'⟩ := exists_int_mul_eq_map2 g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have hCompEq21 : (selectCoordinates (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [selectCoordinates, l.2]
      rw [val_eq_aeval_of_correctness hC, hD, aeval_rename, hCompEq21, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact hdSpec (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (interleave6 x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← val_eq_aeval_of_correctness hC]
        exact hy c hc
      have h₁ : aeval (interleave6 x y) (ρ g) = 0 := hJ₀ haMem
      have hCompEq21 : (interleave6 x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [interleave6]
      rw [aeval_rename, hCompEq21] at h₁
      have hCompEq : (selectCoordinates T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [selectCoordinates]
      rw [val_eq_aeval_of_correctness hC, hD, aeval_rename, hCompEq, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end NullstellensatzWitness

theorem jump_iterate_property : AuxiliaryInputs :=
  have c := signed_polynomial_correctness
  have e := rePred_closure
  have k := computable_mvpoly_family_closure c e
  have d := definable_relation_closure_package c k
  have t := definable_function_closure_package c k d
  ⟨c, k, e, enumeration_closure, d, t, definable_unsat_re_package c k e d t (NullstellensatzWitness.clear c), V.Vojta.polynomial_bound_properties2⟩

end ArithmeticCore.Vojta
