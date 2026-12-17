/- Reading edition
Proves good reduction away from a prime set, using injectivity of point maps along field
embeddings, functoriality of spectrum maps, and extension of field automorphisms to ℂ.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.AdditionalResults.C.ComplexAutomorphismExtensionAndFixedField

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 AbelianVarietyGalois Matrix CategoryTheory AlgebraicGeometry NumberField ArithmeticThetaSystem

namespace GoodReductionAwayFrom2

theorem map_injective12 {K R R' : Type} [Field K] [Field R] [Field R'] (A : AbelianVariety3 K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (CoordinateFamily.map A ψ h) := by
  intro P Q e
  have : Flat (specMap2 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap2 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap2 ψ)
  exact CoordinateFamily.ext ((cancel_epi (specMap2 ψ)).mp (congrArg CoordinateFamily.schemeHom e))

theorem specMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    specMap2 g ≫ specMap2 f = specMap2 (g.comp f) := by
  simp [specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end GoodReductionAwayFrom2

theorem good_reduction_away_from : GoodReductionAwayFrom2 := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := ThetaArithmetic.T.extend_field_aut_to_complex e γ.1
  let σ : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (place_divides_iff_prime_dvd E E.p).2 dvd_rfl
    simpa [placeDividesInt] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((place_divides_iff_prime_dvd E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = CoordinateFamily.map A e rfl P := by
    obtain ⟨v, hVEq⟩ := hu.surj (CoordinateFamily.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.siegelProof.exists_differential_equiv_rat
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.coverEq, ← hR]; exact hVEq⟩
  obtain ⟨b, hb, hba⟩ := ArithmeticThetaSystem.mem_periodLattice_iff5.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : RatCharSpace (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : withTensor y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [withTensor, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [withTensor, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : RatCharSpace (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((place_divides_iff_prime_dvd E n).2 d)) ny)
  rw [ry] at mv
  refine GoodReductionAwayFrom2.map_injective12 A e rfl ?_
  apply CoordinateFamily.ext
  have e₁ : (CoordinateFamily.map A e rfl P).schemeHom = specMap2 e ≫ P.schemeHom := rfl
  have e₂ : (CoordinateFamily.map A e rfl (γ • P)).schemeHom = specMap2 e ≫ specMap2 (γ.1 : AlgNumbers →+* AlgNumbers) ≫ P.schemeHom := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, GoodReductionAwayFrom2.specMap_comp, GoodReductionAwayFrom2.specMap_comp]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end PeriodLatticeRealization.ConcreteEstimates
