/- Reading edition
Turns a monoid endomorphism of an abelian variety into an additive map on points, shows it
is algebraic, and lifts it to an endomorphism of the lattice model.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.L.LinearLiftsOfGeometricHomomorphisms

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois CategoryTheory AlgebraicGeometry MonObj diagonalEqualizer.stepFiber

namespace EndomorphismLifts

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def endAddHom (f : A.X ⟶ A.X) [IsMonHom f] : CoordinateFamily A i →+ CoordinateFamily A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem endAddHom_isAlgebraicPointMap (f : A.X ⟶ A.X) [IsMonHom f] :
    Hypotheses.IsAlgebraicPointMap (A := model5 A) (B := model5 A) (endAddHom f : GeometricPoint2 A →+ GeometricPoint2 A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem endAddHom_compatible_points (f : A.X ⟶ A.X) [IsMonHom f]
    (h : Hypotheses.IsAlgebraicPointMap (A := model5 A) (B := model5 A) (endAddHom f : GeometricPoint2 A →+ GeometricPoint2 A))
    (e : AlgNumbers →+* ℂ) (P : Hypotheses.CoordinateFamily (model5 A) (e.comp (algebraMap K AlgNumbers))) :
    (Hypotheses.GeometricBaseChange.ext h e rfl rfl P).schemeHom = P.schemeHom ≫ f.left := by
  have hm : Hypotheses.GeometricBaseChange.pointMapMorphism h = Limits.pullback.fst _ _ ≫ f.left := Hypotheses.GeometricBaseChange.ext_of_points
    ((Hypotheses.GeometricBaseChange.morphism_comp_structure h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (Hypotheses.GeometricBaseChange.basePoint_comp_morphism h P).trans (by rw [Hypotheses.GeometricBaseChange.point_lift_fst_assoc]; rfl))
  change Hypotheses.GeometricBaseChange.pointToPullback e rfl P ≫ Hypotheses.GeometricBaseChange.pointMapMorphism h = _
  rw [hm, Hypotheses.GeometricBaseChange.point_lift_fst_assoc]

end EndomorphismLifts

open EndomorphismLifts in
theorem endomorphism_lifts : EndomorphismLifts := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).schemeHom = (u z).schemeHom ≫ f.hom.hom.left := by
    have h := endAddHom_isAlgebraicPointMap (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := exists_linear_lift_of_geometric_hom (A := model5 A) (B := model5 A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg Hypotheses.CoordinateFamily.schemeHom (hT z)).symm.trans (endAddHom_compatible_points f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.siegelProof.exists_differential_equiv_rat
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have hRealCond (a) : remaining_condition Z.Ω (real a) = M *ᵥ remaining_condition Z.Ω a := by
    simp [real, ← hE]
  have hCoverEq (a) : (Z.cover (real a)).schemeHom = (Z.cover a).schemeHom ≫ f.hom.hom.left := by
    rw [Z.coverEq, Z.coverEq, hRealCond, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = endAddHom f.hom.hom (Z.cover a) := CoordinateFamily.ext (hCoverEq a)
  have rat (l) : IsRat (real (localShiftPoint l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • localShiftPoint l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := exists_rat_linear_of_rat_on_lattice rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, hRealCond]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := ArithmeticThetaSystem.mem_periodLattice_iff5.1 ((law.periods (withTensor (p a))).2 (by
      rw [hp, hcov, (law.periods (withTensor a)).1 (ArithmeticThetaSystem.mem_periodLattice_iff5.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← RationalLattice.rational_to_real_injective hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold ThetaCoordinateUniformization.HasLabelSymmetry at hm ⊢
    rw [hp, hp, hCoverEq, hCoverEq, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end PeriodLatticeRealization.ConcreteEstimates
