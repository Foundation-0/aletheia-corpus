/- Reading edition
Produces an integer spanning family with explicitly bounded entries for the centralizer
algebra, and shows adjoining a finite Galois-stable set of real algebraic numbers gives a
finite real Galois-stable field.
-/

import P.PureShimura.L.LocalChartRetractionCompat
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements
import P.PureShimura.P.PadicCongruenceNeighborhoods
import P.SpecialPoints.C.CommutantBasisBound

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.exponentialTransportMatrix
open Matrix
open L (ad_mul_vec_antisymm killing_det_ne_zero matrix_ext_of_dot_mul_vec pos_coeff)
open LT (hLowBound3 galois_symm_cancel ad_ratToComplex ratToComplex_ad_mulVec galois_smul map_ne_zero3)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ratCastMatrix_mem_adCentralizer killingForm_centralizer_symm adjoin_eq_ev)
open GeometricPointStabilizers (toFamily2 ExplicitAbc IsEquivariantEmbedding AllIntegral)
open GeometricPointStabilizers.R (RestIndex hasBoundedSpanningSet monoElt bounded_generated_field_properties localRelation_iff_minimalProjector semisimple_commutantSpan transpose_killing_comm_iff toFamily_le_iff le_commutantSpan complex_commutant_preserves_span span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv ringEquiv_mem_complexSpan forall_of_forall_conj)
open SubdataAndModularForms (hMem8)
section
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {S : Submodule ℂ (Vec2 n ℂ)} {e : SquareMatrix n ℂ} {e' : SquareMatrix n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : Datum2} {U : RationalSubspace D.n} {U' : RationalSubspace D'.n} {β : GeometricPointStabilizers.SymplecticGrowth D D'} {e : SquareMatrix D.n ℂ} {e' : SquareMatrix D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : ExplicitAbc ψ U U' β e e')
include t
omit t
theorem exists_bounded_int_span_centralizer (D : Datum2) : ∃ y : Fin D.n × Fin D.n → SquareMatrix D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((PureShimuraBounds2.X.genericFiberMap D + PureShimuraBounds2.X.genericFiberMap D) * (PureShimuraBounds2.X.genericFiberMap D + PureShimuraBounds2.X.genericFiberMap D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (adCentralizer D.L ℚ) :=
  (PureShimuraBounds2.X.lieCenter D.L.c (abs_le_bound D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (mem_centralizer_iff3.trans AdelicCongruence.commute_ad_iff_commute_structure).symm⟩
theorem adjoin_finite_real_galoisStable (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem retractionForLocalCharts_of_minimal [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] [hzPrimeBound] (hStructProps : structureProperties) (minLie : F.MinimalLieDomainProperties) : PureShimura2.PadicLevelBounds.T.RetractionForLocalCharts := fun D D' => by
  obtain ⟨Y, hYSpec, hT⟩ := exists_bounded_int_span_centralizer D'
  have hSpectrumGalois : ∀ (ω : SquareMatrix D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (hMem8 ω), σ z ∈ spectrum ℂ (hMem8 ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := mem_spectrum_iff_exists_eigenvector3.1 m
    exact mem_spectrum_iff_exists_eigenvector3.2 ⟨σ ∘ x, map_ne_zero3 σ d, by rw [← complexMatrix_map_ringEquiv σ, ← map_mulVec2, e, galois_smul]⟩
  have hEvalBound := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (hYSpec j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := adjoin_finite_real_galoisStable (⋃ j, spectrum ℂ (hMem8 ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨isIntegral_of_mem_spectrum (isIntegral_map_algebraMap _) m, real_ceiling_bound (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, hSpectrumGalois _ σ z m⟩⟩
  have g := hNormSmul (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (hEvalBound j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨isIntegral_of_mem_spectrum (by
      convert isIntegral_map_algebraMap (Y j) using 1; ext; simp) m, ((hEvalBound j).2 z m).1, fun σ => ((hEvalBound j).2 _ (hSpectrumGalois _ σ z m)).2⟩
  have hKillingDetPos : ∀ D : Datum2, 0 < (killingMatrix2 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [show killingMatrix2 D.L ℚ = (killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [killingMatrix2], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((killingMatrix2 D.L ℤ).det.natAbs * (killingMatrix2 D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := semisimple_commutantSpan minLie h
  have s' := semisimple_commutantSpan minLie h'
  have p := compatibility_holds t h.1.2.1 s s'
  refine ⟨p, fun σ a b => is_galois_of_algebraic_alg_closed t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (hKillingDetPos D) (hKillingDetPos D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, cartanForm_map_one, -, -, k⟩, -⟩ := hStructProps _ _ _ _ ℂ T R e e e (killing_det_ne_zero D.mem) (killing_det_ne_zero D.mem) (compat_refl p.1) sl
    exact idempotent_integral_of_compat (compat_refl p.1) (localRelation_iff_minimalProjector.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 cartanForm_map_one) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, cartanForm_map_one, -, -, k⟩, -⟩ := hStructProps _ _ _ _ ℂ T R e e' ψ (killing_det_ne_zero D.mem) (killing_det_ne_zero D'.mem) p sl
    exact idempotent_integral_of_compat p (localRelation_iff_minimalProjector.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 cartanForm_map_one) (dvd_mul_left _ _))
end PureShimura2.PadicLevelBounds.exponentialTransportMatrix
