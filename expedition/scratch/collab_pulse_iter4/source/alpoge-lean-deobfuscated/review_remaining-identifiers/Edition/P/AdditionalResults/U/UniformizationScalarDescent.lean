/- Reading edition
Shows that an algebraic morphism between uniformized abelian varieties descends to a
rational linear map compatible with period lattices, and that such a morphism vanishing on
torsion is zero.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods
import P.AdditionalResults.S.SymplecticPeriodMatrixTransformation
import P.AdditionalResults.C.ComplexAndTorsionUniformizationData
import P.AdditionalResults.F.FiniteFieldDataForGeometricPoints

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
  {j' : V (Fin g') →+ KernelTestBounds B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {π' : RatCharSpace (Fin g') →+ Hypotheses.GeometricPoint2 B}

theorem TorsionUniformization.ratio_scalar_descends (h : TorsionUniformization A X π) (h' : TorsionUniformization B Y π') {φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 B} (k : IsAlgebraicPointMap φ) :
    ∃ ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g'), IsPeriodLinear X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.hAnalytic2
  obtain ⟨j', ⟨rfl, hJProp, ⟨k', -⟩, U', t', u', N', hu', hNormBounds, hj'⟩, hπ'⟩ := h'.hAnalytic2
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, hIndexJ⟩ := FixingAutomorphisms.exists_algebraic_matrix_of_point_map k ⟨U, t, fun σ => exponential_transfer_across_embeddings _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => exponential_transfer_across_embeddings _ _ _ _ _ σ _ hu'⟩
  replace hIndexJ := hIndexJ e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := hJProp.exists_differential_equiv_rat
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ remaining_condition X.Ω (withTensor a))) = CoordinateFamily.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit hNormBounds), Matrix.one_mul, ← mulVec_mulVec, ← hIndexJ, ← hj, ← hπ]
    exact GeometricBaseChange.ext_map_eq_map k rfl rfl _
  choose f hf using fun a => show ∃ b, withTensor b = P.symm (T *ᵥ remaining_condition X.Ω (withTensor a)) by
    obtain ⟨n, n0, hn⟩ := RationalLattice.exists_int_matrix_multiple a
    refine exists_rational_of_nsmul_mem_lattice (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => RationalLattice.rational_to_real_injective ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => map_injective_of_field B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.exists_differential_equiv_rat
    simp only [withTensor_add, hf, ← hP₀, map_add, mulVec_add]
  · change remaining_condition _ (withTensor (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = CoordinateFamily.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem eq_zero_of_torsion_eq_zero {φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 B} (k : IsAlgebraicPointMap φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := exists_uniformization_coordinates K A
  obtain ⟨b⟩ := exists_uniformization_coordinates F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K AlgNumbers))
  obtain ⟨v, hvExp⟩ := b.exp (e.comp (algebraMap F AlgNumbers))
  obtain ⟨J, hIndexJ⟩ := FixingAutomorphisms.exists_algebraic_matrix_of_point_map k a b
  replace hIndexJ := hIndexJ e _ _ rfl rfl u v hu hvExp
  have d := (exponential_kernel_is_lattice _ _ _ _ _ _ hvExp).1
  have l := FixingAutomorphisms.linearMap_eq_zero_of_torsion (exponential_kernel_is_lattice _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := exists_geometric_torsion_lift (torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl m₀.ne' q
      rw [mulVecLin_apply, ← hIndexJ, ← hP, GeometricBaseChange.ext_map_eq_map, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, map_injective_of_field A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => map_injective_of_field B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (CoordinateFamily.map A e rfl P)
  rw [← GeometricBaseChange.ext_map_eq_map k rfl rfl, ← hx, hIndexJ, ← mulVecLin_apply, l]
  simp

end diagonalEqualizer.stepFiber

end
