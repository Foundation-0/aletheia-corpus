/- Reading edition
Proves lying-over, going-up, and incomparability style statements for prime and maximal
ideals across compatible quotient maps of rings, relating primes containing the kernels.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.EuclideanPlane
open Ideal.Quotient
open Ideal (span)

variable {U V : Type} [CommRing U] [CommRing V] {I : Ideal U} {J : Ideal V} {π : U →+* V} {f : U ⧸ I →+* V ⧸ J}

theorem exists_prime_quotient_comap_eq {P : Ideal U} (h : P.IsPrime) (l : I ≤ P) : ∃ P' : Ideal (U ⧸ I), P'.IsPrime ∧ P'.comap (mk I) = P :=
  ⟨_, Ideal.map_isPrime_of_surjective mk_surjective (Ideal.mk_ker.le.trans l), Ideal.comap_map_mk l⟩
theorem up (P : Ideal (U ⧸ I)) : I ≤ P.comap (mk I) := Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)
theorem comap_comap_comm (e : f.comp (mk I) = (mk J).comp π) (Q : Ideal (V ⧸ J)) : (Q.comap (mk J)).comap π = (Q.comap f).comap (mk I) := by
  rw [Ideal.comap_comap, Ideal.comap_comap, e]

variable (hf : f.Etale) (e : f.comp (mk I) = (mk J).comp π)
include hf e

theorem exists_prime_le_comap_eq {P : Ideal U} {Q : Ideal V} (hP : P.IsPrime) (hQ : Q.IsPrime) (l : I ≤ P) (l' : J ≤ Q) (h : P ≤ Q.comap π) :
    ∃ Q' ≤ Q, Q'.IsPrime ∧ J ≤ Q' ∧ Q'.comap π = P := by
  obtain ⟨P, _, rfl⟩ := exists_prime_quotient_comap_eq hP l
  obtain ⟨Q, _, rfl⟩ := exists_prime_quotient_comap_eq hQ l'
  rw [comap_comap_comm e, Ideal.comap_le_comap_iff_of_surjective _ mk_surjective] at h
  algebraize [f]
  obtain ⟨Q', a, b, c⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := P) (q := Q.under (U ⧸ I)) Q h
  exact ⟨_, Ideal.comap_mono a, inferInstance, up _, (comap_comap_comm e _).trans (congrArg _ c.over.symm)⟩

theorem eq_of_comap_eq2 {Q Q' : Ideal V} (hQ : Q.IsPrime) (hQ' : Q'.IsPrime) (l : J ≤ Q) (l' : Q ≤ Q') (h : Q.comap π = Q'.comap π) : Q = Q' := by
  obtain ⟨Q', _, rfl⟩ := exists_prime_quotient_comap_eq hQ' (l.trans l')
  obtain ⟨Q, _, rfl⟩ := exists_prime_quotient_comap_eq hQ l
  rw [comap_comap_comm e, comap_comap_comm e] at h
  algebraize [f]
  rw [Algebra.QuasiFinite.eq_of_le_of_under_eq (R := U ⧸ I) Q Q' ((Ideal.comap_le_comap_iff_of_surjective _ mk_surjective _ _).1 l')
    (Ideal.comap_injective_of_surjective _ mk_surjective h)]

theorem exists_finite_valuation_conditions {Q : Ideal V} (hQ : Q.IsPrime) (l : J ≤ Q) {b : V} (hb : b ∉ Q) : ∃ a, π a ∉ Q ∧ ∀ P : Ideal U, P.IsPrime → I ≤ P → a ∉ P →
    ∃ Q' : Ideal V, Q'.IsPrime ∧ J ≤ Q' ∧ b ∉ Q' ∧ Q'.comap π = P := by
  obtain ⟨Q, hQ', rfl⟩ := exists_prime_quotient_comap_eq hQ l
  algebraize [f]
  obtain ⟨_, ⟨a, rfl⟩, h1, h2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_image_of_mem _ (show (⟨Q, hQ'⟩ : PrimeSpectrum _) ∈ (PrimeSpectrum.basicOpen (mk J b) : Set _) from hb))
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := U ⧸ I) _ (PrimeSpectrum.basicOpen _).isOpen)
  obtain ⟨a, rfl⟩ := mk_surjective a
  refine ⟨a, fun h => h1 ((comap_comap_comm e Q).le h), fun P hP l h => ?_⟩
  obtain ⟨P, hP', rfl⟩ := exists_prime_quotient_comap_eq hP l
  obtain ⟨Q', c, d⟩ := h2 (show (⟨P, hP'⟩ : PrimeSpectrum _) ∈ _ from h)
  exact ⟨Q'.asIdeal.comap (mk J), inferInstance, up _, c, (comap_comap_comm e _).trans (congrArg _ (congrArg PrimeSpectrum.asIdeal d))⟩

theorem exists_avoiding_lift_maximal {b : V} (hb : b ∉ J.radical) : ∃ a ∉ I, ∀ P : Ideal U, P.IsMaximal → I ≤ P → a ∉ P →
    ∃ Q : Ideal V, Q.IsMaximal ∧ b ∉ Q ∧ Q.comap π = P := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hb
  push Not at hb
  obtain ⟨Q, ⟨l, hQ⟩, hb⟩ := hb
  obtain ⟨a, a1, a2⟩ := exists_finite_valuation_conditions hf e hQ l hb
  refine ⟨a, fun h => a1 (l (eq_zero_iff_mem.1 ((DFunLike.congr_fun e a).symm.trans ?_))), fun P hP l h => ?_⟩
  · rw [RingHom.comp_apply, eq_zero_iff_mem.2 h, map_zero]
  obtain ⟨Q, hQMaximal4, hNotMem34, hComapLe2, hQProp⟩ := a2 P hP.isPrime l h
  obtain ⟨M, m1, hQLeM⟩ := Ideal.exists_le_maximal Q hQMaximal4.ne_top
  obtain rfl := eq_of_comap_eq2 hf e hQMaximal4 m1.isPrime hNotMem34 hQLeM (hQProp.trans (hP.eq_of_le (Ideal.comap_ne_top _ m1.ne_top) (hQProp.ge.trans (Ideal.comap_mono hQLeM))))
  exact ⟨Q, m1, hComapLe2, hQProp⟩

theorem hermitianDomain2 (hIndexJ : J.IsPrime) {K : Ideal V} (l : J ≤ K) (h : K.comap π ≤ I) : K ≤ J := by
  have a : I ≤ J.comap π := fun a h => (eq_zero_iff_mem (I := J)).1 ((DFunLike.congr_fun e a).symm.trans (by
    rw [RingHom.comp_apply, eq_zero_iff_mem.2 h, map_zero]))
  obtain ⟨Q, hQMaximal4, hNotMem34, hComapLe2⟩ := Ideal.exists_ideal_comap_le_prime (f := π) (J.comap π) K (h.trans a)
  exact hQMaximal4.le.trans (eq_of_comap_eq2 hf e hIndexJ hNotMem34 le_rfl (l.trans hQMaximal4) (le_antisymm (Ideal.comap_mono (l.trans hQMaximal4)) hComapLe2)).ge
end PureShimura2.FrobeniusChartsAndTransfer.EuclideanPlane
