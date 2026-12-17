/- Reading edition
Shows that abelian variety endomorphisms act additively on geometric points, commute with
field extension and Galois action, and admit complex matrix lifts.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Periods.L.LinearLiftsOfGeometricHomomorphisms
import P.Heights.R.RealCoordinatesForComplexPeriodMatrices
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Additive

theorem RealPeriodCoordinates.ratio_scalar_descends {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ KernelTestBounds A e} (h : ExplicitRepresentation A Ω j)
    {φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 A} (hφ : Hypotheses.IsAlgebraicPointMap φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, remaining_condition Ω a' = N *ᵥ remaining_condition Ω a →
      j a = Hypotheses.CoordinateFamily.map A e rfl P → j a' = Hypotheses.CoordinateFamily.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := PeriodLatticeRealization.exists_linear_lift_of_geometric_hom hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ remaining_condition Ω a' = T *ᵥ (N *ᵥ remaining_condition Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact Hypotheses.GeometricBaseChange.ext_map_eq_map hφ rfl rfl P

theorem RealPeriodCoordinates.map_point_comp_eq_map_composite {K : ComplexSubfield} (A : AbelianVariety3 K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : Hypotheses.CoordinateFamily A i) (f : A.X ⟶ A.X) : (Hypotheses.CoordinateFamily.map A ψ h P).hom ≫ f = (Hypotheses.CoordinateFamily.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (Hypotheses.specOverMap ψ h) P.hom f

theorem RealPeriodCoordinates.curve_valuation_ratio_cases {K : ComplexSubfield} {A : AbelianVariety3 K} (f : A.X ⟶ A.X) (φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 A) (h : ∀ P, (φ P).schemeHom = P.schemeHom ≫ f.left) : Hypotheses.IsAlgebraicPointMap φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties := by
  intro K _ A m c s f hf
  have add : ∀ P P' : GeometricPoint2 A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => RealPeriodCoordinates.map_point_comp_eq_map_composite (mollify A) (γ.1 : AlgNumbers →+* AlgNumbers) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (RealPeriodCoordinates.map_point_comp_eq_map_composite (mollify A) (i := RingHom.id K) (algebraMap K AlgNumbers) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := RealPeriodCoordinates.ratio_scalar_descends s.emb.tr (RealPeriodCoordinates.curve_valuation_ratio_cases (A := mollify A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, remaining_condition s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := RealPeriodCoordinates.jet_block_map_eq_top s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ remaining_condition s.X.Ω a)
  rw [← h']
  exact (s.emb.inducedMap.2 a' _).2 (hN a a' P h' ((s.emb.inducedMap.2 a P).1 h))
end CanonicalHeights2.P
