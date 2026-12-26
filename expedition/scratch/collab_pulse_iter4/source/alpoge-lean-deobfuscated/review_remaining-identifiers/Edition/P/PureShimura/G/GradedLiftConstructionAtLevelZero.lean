/- Reading edition
Defines level-zero evaluations of environment and local properties and uses derivation
normalization and Frobenius uniqueness to construct graded lifts, bounded index data, and
related points satisfying lying-over conditions.
-/

import P.PureShimura.L.LevelDefinabilityAndIntegralCosets
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
import P.PureShimura.U.UniformChartSizeBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A MvPowerSeries IsLocalRing
open TriBits (map_ringHom2 nonsing_inv bounded_det2 bounded_mul4 isLatticeAutomorphism_one isWeightTriangular_map isWeightTriangular_mul inv10 inv_map pScaling_map)
open Witness hiding lattice_automorphism_top
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
abbrev envAtZero {degree18 Sₜ} {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (_ : forAllLargePrimesEnv degree18 Sₜ Q) {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
  [Fact p.Prime] (e : Environment D C p) : Prop := Q e 0
abbrev locAtZero {degree18 Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, Transfer4.WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop} (_ : forAllLargePrimesWeight degree18 Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p N N' m : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {P Q : CoordinateFamily e} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {h h' h₃ b : SquareMatrix e.s.N e.K}
  {r : IsRegularCoweight e.toLoc} {G G' Γ k k' : SquareMatrix e.s.N (FormalCoordinateData m e.W)} {G₀ γ : SquareMatrix e.s.N e.W} {ε : FormalCoordinateData m e.W →+* e.w.V} {φ : FormalCoordinateData m e.W →+* FormalCoordinateData m e.W}
variable (E : StructuralHypotheses e) (hOrderAux : PowerSeriesLiftProperties)
include E
theorem normalized_derivation_frame {delta5 : DerivationCompatibility2} (nb : locAtZero delta5 e.toLoc) (Δ : IsUniformizerLike Λ P) (φ i) : isGaugeCompatible e.H Δ.a (e.selectCoordinateBlock Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, hCombined3, hConstraint⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.properties_of_route
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.frobeniusOnValuationRing Δ.a.φ (.id _) Δ.F Δ.a.G G _ (selectedChart_withinBounds e u.1 f) (frobCompat_of_discriminant E Δ)
    ⟨1, (E.K Λ).one2 o (dividedPowerCond_span_prime fact_prime E.monic_relation_bound o.pad.1) Δ.a.φ, (one_mul _).symm⟩ hCombined3 (commutesWithCalc_symm_of_isUnit_det hConstraint ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (derivation_eq_zero3 (hLocW E) (E.output.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include hOrderAux
theorem exists_graded_lift_data {frobenius_power_series_extension : FrobeniusDeformationUnique} (hLocal42 : locAtZero frobenius_power_series_extension e.toLoc) (Δ : IsUniformizerLike Λ P) (hWidthBound : e.LocalCompatibility2 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.sameIntegralCoset h₃ Δ.h)
    {G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} (wn : HasIndexFactorization p e.H e.μ Λ G) (w : e.LocalCompatibility2 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, StructuralData p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ IsPrimrecBoundedIndex e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ isDefinedAtLevel 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * netParams e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, mulVec_eq_zero_of_det_ne_zero⟩ := sl
  obtain ⟨j, hFirstCond, rfl⟩ := E.levelProduct.1 s2
  have o := Δ.ok.1
  have hMatrixMem : netParams e j ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (netParams e j) (hEq10 w.1), ← mulVec_eq_zero_of_det_ne_zero]; exact mul_mem (inv_mem_and_lie e.hH.1 w.1).1 hWidthBound.1
  have cm : Intertwining2 e.frobeniusOnValuationRing (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := castToField_injective ((E.evaluation_eq_and_mem_of_height_bounds (mem_top4 w.1) w.2.2).1.mul_left_cancel (by
    have := hWidthBound.2.2
    rw [mulVec_eq_zero_of_det_ne_zero, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : IsLiftCompatible p e.H Δ.a e.frobeniusOnValuationRing constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [permutationTags hOrderAux fact_prime (frobCompat_of_discriminant E Δ)]; exact (E.K Λ).one2 o E.posDef_succ_smul_sub_of_form_le _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := hLocal42 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.scale2.1 (isReduced_quotient E hOrderAux) fb wn
    ⟨(E.isAut_unipotent_real (.id _) hFirstCond).1.1, fun a b c => sub_family_of_mem_group hMatrixMem a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, hYMem, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.posDef_succ_smul_sub_of_form_le y.1).2 Y y
  obtain ⟨_, hGCond, hGSpec⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, level_three_bound_of_box_bound E hOrderAux a1 ?_, hFirstCond, mulVec_eq_zero_of_det_ne_zero⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det2 y2), map_mul]
  exact mul_mem hMatrixMem ((E.isAut_unipotent_real (.id _) (hGCond.aut hGSpec (hGCond.controlled_approx_of_same_point hGSpec y2 (E.hMax2 ▸ hYMem))).2).2.2 _)
theorem exists_lifted_point_frame {delta5 : DerivationCompatibility2} (nb : locAtZero delta5 e.toLoc) {frobenius_power_series_extension : FrobeniusDeformationUnique} (hLocal42 : locAtZero frobenius_power_series_extension e.toLoc) (hyPolar : ∀ P Q : CoordinateFamily e, FormAlgebra P Q → FormAlgebra Q P) (Δ : IsUniformizerLike Λ P)
    (m : CombinedMaskIndex P h b) (sl : e.sameIntegralCoset h h₃) {G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} (wn : HasIndexFactorization p e.H e.μ Λ G) (w : e.LocalCompatibility2 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : FormalCoordinateData Δ.m e.W →+* FormalCoordinateData 1 e.W) (κ : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) (P' : CoordinateFamily e), isLatticeAutomorphism e.H Λ κ ∧ isWeightTriangular e.H e.μ κ ∧ isDefinedAtLevel 0 Λ κ ∧
      AsympMonotone (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ FormAlgebra P P' ∧ P'.a ∈ levelCongruenceSet D p 3 ∧ Frame2 P' h₃ b ∧
      LiesOverIdeal Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨auxWitness, s1, hWidthBound⟩ := properties_of_route E hOrderAux hyPolar Δ m
  obtain ⟨ξ, κ, Y, fa, y, hYSpec, hFirstCond, mulVec_eq_zero_of_det_ne_zero⟩ := exists_graded_lift_data (r := r) E hOrderAux hLocal42 Δ hWidthBound (sameIntegralCoset_trans (sameIntegralCoset_symm sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, hCombined3, hConstraint⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.properties_of_route
  have o := Δ.ok.1
  have K := E.K Λ
  have hTopCond : isLatticeAutomorphism e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := hOrderAux p 1 _ _ fact_prime E.wittProperty (hLocW E)
  have q := permutationTags hOrderAux fact_prime r.scale2.1
  have hAuxResult := graded_family_pullback K o (E.K ⊤) (selectedChart_withinBounds e u.1 f) hTopCond (normalized_derivation_frame E nb Δ φ) f2 hCombined3 hConstraint le_top z.2.2.1 (z.2.1 _ r.scale2.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ IsPrimrecBoundedIndex e.H (selectCoordinateBlock Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, transport_replace_frobenius_data (pull K o (E.K ⊤) (selectedChart_withinBounds e u.1 f) hTopCond (normalized_derivation_frame E nb Δ φ) E.posDef_succ_smul_sub_of_form_le y.1 y) (selectCoordinateBlock Δ.c).φ (selectCoordinateBlock Δ.c).G⟩
  have hTypeSpec := E.controlled_approx_of_same_point u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (bounded_det2 (map_ringHom2 hTopCond _)))
  obtain ⟨P', r', v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 t.lowerTail) (complexMatrixEmbedding e (h₃ * netParams e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : FormAlgebra P P' := E.trans n (formAlgebra_of_bounds r' (by
    rw [show intCast_mulVec_eq e (Y'.map e.ι) = complexMatrixEmbedding e (netParams e Y') from rfl, ← map_mul (complexMatrixEmbedding e), Matrix.mul_assoc, ← map_mul (netParams e), e1, map_mul (netParams e) (_ * _),
      ← Matrix.mul_assoc, ← mulVec_eq_zero_of_det_ne_zero, map_mul (complexMatrixEmbedding e)]
    exact u) v t)
  obtain ⟨y', a', E', s, hAuxCond, on⟩ := chartPoint_exists_witness v
  have hConstantCoeffMem : (κ * Δ.k.map ξ).map constantCoeff ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det2 (E.isAut_unipotent_real (.id _) hTypeSpec).1), e1]
    exact mul_mem (mul_mem hFirstCond auxWitness) (E.isAut_unipotent_real (.id _) hTypeSpec).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, hYSpec, y.1, formRelated_of_eq_right n' s, hAuxCond, ?_, ⟨φ, f, hAuxResult⟩, E', on, rfl⟩
  obtain ⟨-, hKernelSeed, F', hFCond, hFSpec⟩ := hAuxResult
  exact ⟨_, E.levelProduct.2 ⟨_, hConstantCoeffMem, rfl⟩, isWeightTriangular_map (isWeightTriangular_map hKernelSeed _) _, mul_mem (mem_top4 w.1) ((E.isAut_unipotent_real (.id _) hConstantCoeffMem).2.2 _), Δ.c, _, eq_of_heightBound v s, φ, _, f,
    uniformization_map2 hFCond _ q, frobenius_relation_mul w.2.2 (map14 hFSpec _ q)⟩
end PureShimura2.LatticeModel.Y
