/- Reading edition
Combines parallel transport uniqueness, pullback compatibility, gauge normal forms,
Frobenius structure uniqueness, automorphisms, fiber witnesses, and reduction inputs into
a single derived property.
-/

import P.PureShimura.B.BaseInputsAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.T.ThetaDataFormTransport
import P.PureShimura.U.UniformFormRelationTheorems
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A
open TriBits (map_ringHom2 bounded_det2 isLatticeAutomorphism_one isWeightTriangular_map isWeightTriangular_mul inv10)
open Witness hiding lattice_automorphism_top
open normProduct (ratMatrixToComplex)
theorem derived_property_of_transport (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : IsogenyRelationAxioms) : FormTransportPreservesThetaData := fun D 𝒞 g hg => by
  obtain ⟨c1, -, E⟩ := frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D 𝒞 g hg
  obtain ⟨c2, -, hCResult⟩ := formRelation_properties_uniform ty nat hgZero2 fb idealUnit output red D 𝒞 g hg
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a domainMulAction P P' b x h k x' h' k' Y primeThreshold ⟨F₀, o, w⟩ n ⟨k₁, hAdjointPairs, hKAddTwo, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace hCResult := (hCResult p e rfl (by omega)).1
  have h3 := E.monic_relation_bound
  obtain ⟨-, c, m, j, s, hCongruenceRelation⟩ := e.approxData.level2 _ a domainMulAction
  have hCompPreservesRelation : ∀ {x y F}, a.On2 x y F → c.On2 (x.comp j.toRingHom) y F := fun o => by
    have := on_transport_along_over h3 (Dvd.intro _ rfl) hCongruenceRelation o
    rwa [Units.val_one, map_one3, map_one3, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (bounded_descent_of_flatness domainMulAction) (E.K ⊤) (bounded_descent_of_flatness m) (η := j.toRingHom) isLatticeAutomorphism_one (fun i => by
    rw [isGaugeCompatible, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : SquareMatrix _ a.R).map ((selectCoordinateBlock a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.posDef_succ_smul_sub_of_form_le (t (.id _)).1 (t _)
  rw [map_one3, map_one3, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : FieldInequalityAt P c _ (e.C (h * k.map e.W.subtype)) := heightBound_of_chart m (by rw [← w]; exact eq_refl2) primeThreshold (hCompPreservesRelation o)
  obtain ⟨U, r, v⟩ := exists_rel_of_close_reduction h3 u (close_reductions_iff.1 T.lowerTail) (complexMatrixEmbedding e (h' * netParams e k'))
  have n' : FormAlgebra P U := formAlgebra_of_bounds r (by
    rw [show intCast_mulVec_eq e (Y.map e.ι) = complexMatrixEmbedding e (netParams e Y) from rfl, ← map_mul (complexMatrixEmbedding e), Matrix.mul_assoc, ← map_mul (netParams e)]
    exact (congrArg (fun z => FieldInequalityAt P c _ (e.C z)) z).mpr u) v T
  have hAdjointEq := hEq10 (mem_top4 hAdjointPairs)
  have hDetUnit : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ hEq10 i)
  have e1 := (hCResult _ _ (E.trans (hCResult _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (hEq10 i)).map (complexMatrixEmbedding e)) (by
    rw [← TriBits.inv_map (hEq10 i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * netParams e k')) ▸ isWeightTriangular_map ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hDetUnit]
    exact isWeightTriangular_mul (inv10 hKAddTwo hAdjointEq) (isWeightTriangular_map f' _))
  obtain ⟨y, β, F, e2, hBetaAux, o'⟩ := chartPoint_exists_witness v
  have hQPowLeftSq := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := coherent_of_rel h3 (rel_symm h3 (trans_eq3 r e2)) HeckeRelated.refl2 HeckeRelated.refl2 hBetaAux primeThreshold _
    (Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using hQPowLeftSq)) hQPowLeftSq
  obtain ⟨x'', F', o₂, hLiftRelation⟩ := exists_onChart_of_close o (chartClose_symm sp)
  have hGammaAux := onChart_action_of_congruence g1 o'
  have hPairingAux := eq_of_period_matching (hCompPreservesRelation o₂) hGammaAux (ResiduallyEqual.symm_trans (fun f => hLiftRelation (j f)) (close_reductions_iff.1 T.lowerTail))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun hPairingAux (j.symm f)
  refine ⟨⟨act2 γ y, auxWidth p (castMap2 γ) * β, _⟩, eq_trans e1 (eq_trans e2 (eq_of_congruence_subgroup g1 rfl rfl ?_)), levelSet_mul_mem (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g1)) hBetaAux,
    sameValueAt_symm cg, F', o₂, rfl⟩
  rw [onChart_matrix_unique h3 dvd_rfl (hCompPreservesRelation o₂) hGammaAux, Matrix.mul_assoc, Matrix.mul_assoc, ← castGL_inv, ratMatrix_inv_mul_of_isogeny (height_of_mem_congruence g1), Matrix.mul_one]
  rfl
end PureShimura2.LatticeModel.Y
