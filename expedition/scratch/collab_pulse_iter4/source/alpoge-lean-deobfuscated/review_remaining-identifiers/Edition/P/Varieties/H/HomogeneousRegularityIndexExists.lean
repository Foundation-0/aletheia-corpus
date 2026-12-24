/- Reading edition
Shows component-closed ideals are homogeneous and finds a linear form acting as a
nonzerodivisor in high degree, yielding an index beyond which the ideal satisfies the
saturation and patching regularity condition.
-/

import P.Varieties.H.HomogeneousSaturationByGenericForm
import P.Varieties.R.RegularityFromLinearForms
set_option autoImplicit false

namespace ProjectiveVarieties2.F.HomogeneousRegularity
open MvPolynomial
variable {N : ℕ} {E : Type} [Field E] {I : Ideal (Poly2 N E)}
attribute [local instance] gradedAlgebra

theorem hom : (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ↔ I.IsHomogeneous (homogeneousSubmodule (Fin N) E) :=
  ⟨fun h m f q => (decomposition.decompose'_apply f m).symm.subst (motive := (· ∈ I)) (h f q m),
    fun h f q m => (decomposition.decompose'_apply f m).subst (motive := (· ∈ I)) (h m q)⟩

theorem exists_linear_nonzerodivisor_of_saturated [Infinite E] (hS : ∀ f, (∀ l, X l * f ∈ I) → f ∈ I) : ∃ l : Poly2 N E, l.IsHomogeneous 1 ∧ ∀ f, l * f ∈ I → f ∈ I := by
  classical
  have fin : Finite (associatedPrimes (Poly2 N E) (Poly2 N E ⧸ I)) := associatedPrimes.finite _ _
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : associatedPrimes (Poly2 N E) (Poly2 N E ⧸ I) =>
    (P.1.restrictScalars E).comap (homogeneousSubmodule (Fin N) E 1).subtype) fun P h => by
      obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.1 P.2
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf : f ∈ I := hS f fun l => by
        have h1 : X l ∈ P.1 := Submodule.eq_top_iff'.1 h ⟨X l, isHomogeneous_X E l⟩
        rw [hx, Submodule.mem_colon_singleton] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.1 h1
      refine hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [hx, Submodule.mem_colon_singleton, Ideal.Quotient.eq_zero_iff_mem.2 hf]
      simp
  refine ⟨l, l.2, fun f hf => by_contra fun h => ?_⟩
  obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (Poly2 N E) (Ideal.Quotient.mk I f) (mt Ideal.Quotient.eq_zero_iff_mem.1 h)
  exact hl ⟨P, hP⟩ (le (Submodule.mem_colon_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.2 hf)))

theorem one2 [Infinite E] (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) :
    ∃ (l : Poly2 N E) (e : ℕ), l.IsHomogeneous 1 ∧ ∀ k ≥ e, ∀ f : Poly2 N E, f.IsHomogeneous k → l * f ∈ I → f ∈ I := by
  obtain ⟨e, he⟩ := HomogeneousSaturation.exists_degree_mem_of_saturation (S := hom_isSaturated I) (fun _ h => h) h
  obtain ⟨l, l1, hl⟩ := exists_linear_nonzerodivisor_of_saturated (I := hom_isSaturated I) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, l1, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩

theorem exists_regular_exponent [Infinite E] (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∃ e, IsRegularFrom e I := by
  obtain ⟨l, e, l1, a⟩ := one2 h
  obtain ⟨l', e', hLMem, b⟩ := one2 (hom.2 ((hom.1 h).sup (Ideal.homogeneous_span _ {l} fun x m => ⟨1, m ▸ l1⟩)))
  exact ⟨max e e', regularity_bound_proof N _ E I l l' l1 hLMem h fun k hk f hf => ⟨a k (le_of_max_le_left hk) f hf, b k (le_of_max_le_right hk) f hf⟩⟩

theorem all (fb : FieldExtensionLaws) (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∃ e, IsRegularFrom e I := by
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ I).1 (hom.1 h)
  obtain ⟨e₀, r⟩ := exists_regular_exponent (I := I.map (map (algebraMap E (AlgebraicClosure E)))) (hom.2 (by
    rw [hS, Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨x, m, q⟩, -, rfl⟩, rfl⟩
    exact ⟨m, IsHomogeneous.map q _⟩))
  obtain ⟨hFieldSpec, hFieldBound, -⟩ := fb N E (AlgebraicClosure E) I
  have up : ∀ f, IsSaturated2 I f → IsSaturated2 (I.map (map (algebraMap E (AlgebraicClosure E)))) (map (algebraMap E _) f) := fun f q =>
    hFieldBound.ge (Ideal.mem_map_of_mem _ (I := hom_isSaturated I) q)
  refine ⟨e₀, fun k hk => ⟨fun f a q => hFieldSpec.le ((r k hk).1 _ (a.map _) (up f q)), fun e g a q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := (r k hk).2 e (fun l => map (algebraMap E _) (g l)) (fun l => (a l).map _) fun l l' => by simpa using up _ (q l l')
  obtain ⟨π, p⟩ := (Algebra.linearMap E (AlgebraicClosure E)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E _).injective)
  obtain ⟨u, u1, hPiEval⟩ := (fb N E (AlgebraicClosure E) (hom_isSaturated I)).2.2 (Fin 2) _ (fun l => ![g l, -X l ^ e]) ![map (algebraMap E _) 1, f] π fun l => by
    simpa [sub_eq_add_neg] using hFieldBound.le (f2 l)
  have u0 : u 0 = 1 := MvPolynomial.ext _ _ fun α => (u1 0 α).trans ((congrArg π (coeff_map _ _ α)).trans (LinearMap.congr_fun p _))
  refine ⟨u 1, fun α n => f1 fun z => n ((u1 1 α).trans ((congrArg π z).trans π.map_zero)), fun l => ?_⟩
  have := hPiEval l
  rw [Fin.sum_univ_two, u0, mul_one] at this
  rw [sub_eq_add_neg, ← neg_mul]
  exact this

end ProjectiveVarieties2.F.HomogeneousRegularity
