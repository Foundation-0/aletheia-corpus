/- Reading edition
Compares indexed bounds with iterates of a growth function and combines genus and domain
estimates to obtain a bound using 98 iterations.
-/

import P.PureShimura.U.UniformConstantBoundAssembly
import P.PureShimura.U.UniformConstantCeilingAssembly
import P.PureShimura.U.UniformConstantBoundAssemblyPart2
import P.PureShimura.U.UniformLevelBoundAssemblyPart2

set_option autoImplicit false
namespace PureShimuraBounds2.UniformConstantBounds
open PureShimura2 Setup6 HasPermutationExpansion BinaryPolynomial2
open Siegel2 (SymplecticIndex)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem ExistsAckBounded.up (h : ExistsAckBounded j R P) (e : j ≤ k := by decide) : hPos13 (A k R) P := h.imp fun _ h => ⟨Setup6.up h.1 e, h.2⟩
theorem hPos13.le (h : hPos13 R P) (e : R ≤ R') : hPos13 R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem A_nine_mul_le_iterate {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_comp_eq_add]
    exact (g.le _).trans (g.mono i)
theorem double_eq_add (g : ℕ) : Fintype.card (SymplecticIndex g) = g + g := by simp
theorem exists_domain_genus_constant_le_A60 {S : Scheme2} (f : SiegelAndGaloisRepresentationInputs S) (sg : UniformGenusBound) (B : ScaleAtLeast65536 R) {D : Datum2} {g : ℕ} (n : D.n ≤ R) (d : (killingMatrix2 D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : ExistsAckBounded 60 R (binaryStatementConst S D g) := by
  obtain ⟨a2, l1, routing_lower_bound, -, -, -, -, -, -, hCoordProp, -, -, a3, hThetaAux24, c2, f1⟩ := f.localReg
  obtain ⟨overflow_le_bucket_capacity, minLie, hXsProp, -, hAuxInput13, hXsAux, localReg, -⟩ := f.xs
  have hL1 := KillingFormTransport.real_rep_invariance_of_inputs l1
  have r1 := KillingFormTransport.bounded_torsion_input_of_inputs l1 overflow_le_bucket_capacity
  have i : Fintype.card (SymplecticIndex g) ≤ A 1 R := (double_eq_add g).trans_le (Setup6.ad B (Setup6.standardProductBasis h) (Setup6.standardProductBasis h))
  have G : 4 * Fintype.card (SymplecticIndex g) ≤ A 2 R := Setup6.segmentProfile B (Setup6.constantLift B (by decide)) i
  have z := sg _ _ (Setup6.hundred_le_lam B) G
  rw [A_comp_eq_add] at z
  have B' := Setup6.hundred_le_lam (j := 9 + 2) B
  have := bounded_constant_of_component_bounds (Setup6.hundred_le_lam (j := 20) B') l1 localReg r1 (KillingFormTransport.torsion_input_of_alg_transport (KillingFormTransport.statement_of_coefficientNorm l1)) rfl (Setup6.standardProductBasis (Setup6.up G))
    (DominatesLogIterates.bounded_constant_of_lattice_inputs B' l1 minLie hL1 r1 D (Setup6.up i)).up (FactorNormBound.gram_reduction B' a2 l1 overflow_le_bucket_capacity minLie hL1 r1 D z.io (Setup6.standardProductBasis n) (Setup6.standardProductBasis d))
    (linear_descent_of_trivial_torsion_fiber3 B' l1 hL1 r1 (KillingFormTransport.statement_of_coefficientNorm l1) D z.io).up (Intertwiners.bounded_constant_of_reduction_inputs B' r1 (AlgebraicValuationBounds.exists_poly_derivation_extends extendLie.isAdmissible.exists_scaled_trace_projection) padic_embedding_statement_holds D z.io).up
    (PadicLimits.bounded_constant_of_scheme_data B' a3 hXsAux hXsProp hAuxInput13 r1 S D z).up (bounded_constant_of_minor_norm B' l1 routing_lower_bound hCoordProp z) (bounded_constant_of_theta_dependence B' l1 routing_lower_bound hThetaAux24 c2 f1 z).up
  exact this.imp fun _ h => ⟨Setup6.up (h.1.trans_eq (A_comp_eq_add.trans A_comp_eq_add)), h.2⟩
theorem height_bound_of_growth_and_placement {S : Scheme2} (f : SiegelAndGaloisRepresentationInputs S) (sg : UniformGenusBound) (B : ScaleAtLeast65536 R) {g : ℕ} (h : g ≤ R) : ExistsAckBounded 45 R (binaryPolyConst g) := by
  obtain ⟨-, l1, routing_lower_bound, hRoutingCost, overflow_le_bucket_capacity, hStep, minLie, hElevenStep, hAux, -, -, a1, -, hThetaAux24, c2, f1⟩ := f.localReg
  have G : FrameworkConditions g ≤ A 3 R := by
    rw [FrameworkConditions, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, double_eq_add]
    exact Setup6.segmentProfile B (Setup6.standardProductBasis h) (Setup6.segmentProfile B (Setup6.ad B (Setup6.standardProductBasis h) (Setup6.standardProductBasis h)) (Setup6.constantLift B (by simp)))
  exact (bounded_constant_of_full_framework (Setup6.hundred_le_lam (Setup6.hundred_le_lam B)) l1 routing_lower_bound hRoutingCost overflow_le_bucket_capacity hStep minLie hElevenStep hAux a1 hThetaAux24 c2 f1 (sg _ _ (Setup6.hundred_le_lam B) (Setup6.standardProductBasis h)) (sg _ _ (Setup6.hundred_le_lam B) G)).imp
    fun _ h => ⟨Setup6.up (h.1.trans_eq (A_comp_eq_add.trans A_comp_eq_add)), h.2⟩

theorem combined_bound_by_iterate_98 (kf : K.boundedPrimitiveElementStatement) (binaryEncode : traceDescentBounds) (sg : UniformGenusBound) {F : ℕ → ℕ} {S : Scheme2} (f : SiegelAndGaloisRepresentationInputs S) (inducedMap : MonotoneWithAckermannLowerBound F) (lc : LocalizedEtaleBounds.BoundedValuationDuality F) :
    hasUniformBoundBy S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, routing_lower_bound, -, -, -, -, -, -, -, base, a1, -, hThetaAux24, c2, f1⟩ := f.localReg
  obtain ⟨overflow_le_bucket_capacity, minLie, -, t1, hAuxInput13, -, -, conditional_inputs_of_aux_inputs, gen⟩ := f.xs
  obtain ⟨coordWeight, ne, hUniformizerLt, hVanishing, hIndex, permuted_delta_det_sub_le_four, log, hScalarAction, map_algebraMap_self_eq, mk, x⟩ := f.e
  have n := i.sz.1
  have d := proj2 B i.sz
  obtain ⟨descentData, t, tor⟩ := shift_invariant_of_le.sizeCeiling_bound B coordWeight ne hUniformizerLt hVanishing hIndex permuted_delta_det_sub_le_four x kf binaryEncode a2 log hScalarAction map_algebraMap_self_eq mk padic_logVector_properties padic_embedding_statement_holds (IsAdStable.sum2 a2) conditional_inputs_of_aux_inputs gen i e
  obtain ⟨hFlipTheta, e₀, hNegS⟩ := e.1
  obtain ⟨c₀, c₁, hScalarSub⟩ : ExistsAckBounded 5 R (binaryDegreeConst D) := ⟨_, Setup6.segmentProfile B (Setup6.toPoint2 B (Setup6.standardProductBasis n)) (Setup6.ad B (Setup6.constantLift B (by decide)) (Setup6.scale2 B (Setup6.standardProductBasis n) (Setup6.constantLift B (by decide)))),
    fun y m => let ⟨_, h⟩ := IsAdStable.sum2 a2 D; ⟨(h y m).1, (h y m).2.1, IsAdStable.factorial_constant_bound a2 D y m, (h y m).2.2.2⟩⟩
  have re := (power_constant_bound W.weylElement a2 overflow_le_bucket_capacity minLie D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (Setup6.segmentProfile B (Setup6.scale2 B (Setup6.ad B (Setup6.standardProductBasis n) (Setup6.constantLift B (by decide))) (Setup6.standardProductBasis n)) (Setup6.constantLift B (by decide)))
  have B₁ := Setup6.hundred_le_lam (j := 60) (Setup6.hundred_le_lam (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => Setup6.standardProductBasis (Setup6.standardProductBasis h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (Setup6.standardProductBasis h).trans (inducedMap.le _)
  have B₀ : ScaleAtLeast65536 _ := v (Setup6.hundred_le_lam B₁)
  obtain ⟨abWitness, a₀, hA0Spec⟩ := Ab.uniform_level_bound_assembly B₀ l1 routing_lower_bound base a1 hThetaAux24 c2 f1 overflow_le_bucket_capacity minLie t1 padic_embedding_statement_holds hAuxInput13 gen hScalarSub re hNegS tor (InFundamentalDomain.constant_bound_implies padic_embedding_statement_holds gen tor)
    (fun g h => exists_domain_genus_constant_le_A60 f sg (Setup6.hundred_le_lam B) (Setup6.standardProductBasis n) (Setup6.up d) (h.trans r)) (fun g h => hPos13.le (height_bound_of_growth_and_placement f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (SymplecticIndex g) c₀ _ (Setup6.hundred_le_lam B₁) (u (Setup6.standardProductBasis n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (Setup6.standardProductBasis (i.sz.2 a b c))) ((double_eq_add g).trans_le (Setup6.ad B₁ (Setup6.standardProductBasis h) (Setup6.standardProductBasis h))) (u (Setup6.up c₁))
      ⟨_, D.mem⟩) (v (Setup6.standardProductBasis le_rfl)) (v (u (Setup6.standardProductBasis e₀))) (v (u t)) (v (u t)) (v (u (Setup6.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, total_bound_of_components hScalarSub hNegS (combined_bound_of_center_and_height padic_embedding_statement_holds hScalarSub tor) hA0Spec⟩
  · have n := v (u (Setup6.standardProductBasis n))
    have c := v (u (Setup6.up c₁))
    exact Setup6.ad (j := 35) B₀ (Setup6.ad B₀ (Setup6.ad B₀ (Setup6.segmentProfile B₀ (Setup6.constantLift B₀ (by decide)) (Setup6.segmentProfile B₀ (Setup6.segmentProfile B₀ (Setup6.toPoint2 B₀ (Setup6.standardProductBasis n)) (Setup6.scale2 B₀ (Setup6.ad B₀ (Setup6.segmentProfile B₀ (Setup6.scale2 B₀ (Setup6.standardProductBasis c)
      (Setup6.constantLift B₀ (by decide))) (Setup6.standardProductBasis n)) (Setup6.constantLift B₀ (by decide))) (Setup6.standardProductBasis n))) (Setup6.standardProductBasis (v (u (Setup6.up d)))))) (Setup6.segmentProfile B₀ (Setup6.constantLift B₀ (by decide))
        (Setup6.standardProductBasis (v (u t))))) (Setup6.standardProductBasis (v (u (Setup6.standardProductBasis e₀))))) (Setup6.up a₀)
  · rw [A_comp_eq_add, A_comp_eq_add]
    refine (A_nine_mul_le_iterate inducedMap 4 _).trans ((inducedMap.mono.iterate 4 (inducedMap.mono ((ack_iterate_mono_index (by decide)).trans (A_nine_mul_le_iterate inducedMap 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end PureShimuraBounds2.UniformConstantBounds
