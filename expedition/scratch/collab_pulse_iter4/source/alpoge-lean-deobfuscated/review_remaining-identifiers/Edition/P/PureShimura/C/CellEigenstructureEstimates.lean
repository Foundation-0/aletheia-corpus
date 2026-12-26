/- Reading edition
Registers linear approach instances for several explicit polynomial level functions and
uses them to prove uniform eigenstructure bounds for cells, with an explicit exponent
built from n and auxiliary quadratic bounds.
-/

import P.PureShimura.S.ShortLatticeBasesForSubspaces
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachTensor2 {Sₜ arg2} {IndexType3 : Type} {weightFun3 : IndexType3 → ℝ} {n : IndexType3 → ℕ} [hInst4 : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFun3 fun index9 => delta% PureShimura2.SubdataAndModularForms.U.e2 (n index9)) arg2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFun3 fun index9 => PureShimura2.SubdataAndModularForms.U.e2 (n index9)) arg2 := hInst4
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachWeight {Sₜ arg2} {IndexType3 : Type} {weightFun3 : IndexType3 → ℝ} {n : IndexType3 → ℕ} [hInst4 : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFun3 fun index9 => delta% PureShimura2.SubdataAndModularForms.U.e3 (n index9)) arg2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFun3 fun index9 => PureShimura2.SubdataAndModularForms.U.e3 (n index9)) arg2 := hInst4
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachLevel {Sₜ arg2} {IndexType3 : Type} {weightFun3 : IndexType3 → ℝ} {n : IndexType3 → ℕ} [hInst4 : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFun3 fun index9 => delta% PureShimura2.SubdataAndModularForms.U.hIdem4 (n index9)) arg2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFun3 fun index9 => PureShimura2.SubdataAndModularForms.U.hIdem4 (n index9)) arg2 := hInst4
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachE2_3 {Sₜ arg2} {n : ℕ} [hInst4 : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.e2 n)) arg2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.e2 n)) arg2 := hInst4
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachDualBound {Sₜ arg2} {n : ℕ} [hInst4 : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.e3 n)) arg2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.e3 n)) arg2 := hInst4
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachQuadBound2 {Sₜ arg2} {n : ℕ} [hInst4 : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.hIdem4 n)) arg2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.hIdem4 n)) arg2 := hInst4
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
open N.A (weightFiltration7 HasIntegralEigenvalues ev mem_realSpan_adjoin ArithmeticComputability IsSplitGadget IsAdInvariant IsInvariantSubmodule)
open Module (finrank)
variable {n : ℕ} {D : Datum2} {x u E w h : Vec2 D.n ℝ} {P : IntGL D.n} {T : ℝ} {S : Submodule ℝ (Vec2 D.n ℝ)}
theorem cell_eigenstructure_bounds_hold : CellEigenstructureBounds := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + e3 n) + 1 + 1 := ⟨_, rfl⟩
  try have hEq := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g hGCond => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := exists_reduction_data2 g
  have M := (all_domains D).cartanDecompositionPoint x B.1
  have C := Z.C
  have t := B.2.1
  have hCLogPos := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.NilpotentOrbitDegeneration.mem_roots_map_of_eval_eq_zero (D := D)
  obtain ⟨_, e, b, -, O, F, -, hBaseCond, hBaseBound, hBaseAux⟩ := (all_domains D).eventual_base_mem r Z.F Z.D
    (fun b => reduce_integer_eq (P := P) a b ▸ fun φ _ m => cast_mem_realSpan (mem_real_span_iff_rho_add_central.1 m φ)) B.1
  obtain ⟨st, hSt⟩ := hBaseAux Finset.univ (by simp)
  have R := O.degree_blockSum_ge M F Finset.univ
  have hPairIndep := F.hPairIndep Finset.univ
  have e1 : ∑ i, e i ∈ weightFiltration6 (coordinateVector2 P) a 1 := sum_mem fun i _ => weightSubmodule_antitone (hBaseCond i).1 (hBaseCond i).2.2.1
  replace hBaseBound := hBaseBound.1
  rw [Finset.sum_add_distrib, ← map_sum] at hBaseBound
  generalize ∑ i, e i = E, N.A.Frame2.corootSum e (twistTerm D x ∘ e) Finset.univ = w at R hPairIndep st hSt e1 hBaseBound
  have hScaleKappa : ∀ j, twistTerm D x (κ j) = -κ j := fun j => mem_lie_pp_iff.1 (hGCond.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.exists_ad_eigenvector_decomp M (τ := τ) hScaleKappa (fun j => by
    have := (hGCond.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) hGCond.kernel_iff_of_simple_factors
  rw [← hGCond.sum] at f1 f2
  have key : ∀ g, N.isAutomorphismMatrix D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.unique_of_compatible C Z.F Z.D ?_ e1 (Z.hPrimeCase hCLogPos ?_) hBaseBound
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.scaled_adjoint_product_nonneg (by rw [← mulVec_smul, ← (f1 j).1, lie_bracket_preserved u, q]) (hGCond.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [lie_bracket_preserved u, q, mulVec_zero, mulVec_sub, mulVec_add, ← cartan_involution_equivariant u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, twistTerm D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact isOdd_iff_ad_sq.1 p
  have killingBilin : twistTerm D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, hScaleKappa, Finset.sum_neg_distrib]
  have e2 : E - twistTerm D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have lie_sub_eq_zero := (R.lie_sub_eq_zero M (mem_realSpan_adjoin.2 R.top)).2
    have l1 := congrArg (twistTerm D x) lie_sub_eq_zero
    have hSqRelation := sq _ killingBilin
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, lie_sub_eq_zero, l1] at hSqRelation
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • hSqRelation
  have G := gen Z B l R hPairIndep st hSt
  have hMemEigTwoIff : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [mem_realSpan_adjoin, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, hNuBound⟩ := exists_short_basis B.1 l t ((N.A.weightFiltration_bounds M R hPairIndep).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (mem_realSpan_adjoin.2 R.top))
  rw [← hδ] at hNuBound
  have hBasisEstimate := (hodge_self_le_dim (mem_periods_of_mem_domain B.1)).trans (natCast_le_pow2 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, frameZeroSet (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (mul_le_pow_add5 t t2 (mul_le_pow_add5 t (hNuBound j) hBasisEstimate (C.nonneg8 _)) (mul_nonneg (C.nonneg8 _) (C.nonneg8 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have hNuQuadBound : ∀ j, 𝐐[D, x] (frameZeroSet (ν j)) (frameZeroSet (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := add_bound t (i := 2 * δ + 3 * n + 8) ((hNuBound j).trans (pow_le_pow_of_le6 t (by omega))) ((mul_le_pow_add5 t (mul_le_pow_add5 t t2 (sq_le_pow_double t p.le le_rfl) (sq_nonneg _))
      ((R.expMap M).trans hBasisEstimate) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))
    have := C.norm_add_le6 (frameZeroSet (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, cartanForm_smul, mul_pow, neg_sq] at this
    linarith [add_bound t d d]
  refine ⟨fun j => (Z.scaled_adjoint_product_nonneg (f1 j).1 (hGCond.pos j).1).2 fun z => (hGCond.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨mkNilpotentConeData B.1 R Z.F Z.D st li fun j => (N.A.mem_cone_of_close_to_E M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain B.1)).2 killingBilin⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using hGCond.binaryValuation 1, fun v => (hMemEigTwoIff v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (domainPairMatrix_eq_quadForm _ _).trans_le ((hNuQuadBound j).trans (pow_le_pow_of_le6 t (by omega)))⟩, fun α s0 u hLeMul ⟨q, q0, hQCond, d⟩ hMonodromyZero u4 => ?_⟩
  · rw [← sq _ (hScaleKappa j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨frameZeroSet ⁻¹' S, fun v m => (domainPairMatrix_eq_quadForm _ _).trans_le ((s1 _ m).2.trans (pow_le_pow_of_le6 t (by omega))), (N.A.iSup_eigen_eq_weightFiltration_double hPairIndep μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := frameZeroSet) fun v m => (s1 v m).1]
  · have k1_2 := (hMemEigTwoIff E).1 (mem_realSpan_adjoin.2 R.top)
    have k2 := C.theta_eigen_neg killingBilin (k1_2.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, k1_2, k2, neg_one_smul, lie_neg, neg_neg]
  replace hMonodromyZero : realSquareMatrix α *ᵥ x = x := hMonodromyZero
  have a1 := key _ u.1 hMonodromyZero u4
  have a2 : ∀ v, 𝐐[D, x] (v + realSquareMatrix α *ᵥ v) (v + realSquareMatrix α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := hodge_form_aut_invariant u.1 x v v
    rw [hMonodromyZero] at this
    linarith [C.norm_add_le6 v (realSquareMatrix α *ᵥ v)]
  have a3 : realSquareMatrix α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, lie_bracket_preserved u.1, ← cartan_involution_equivariant u.1, hMonodromyZero, a1]
  have hENeZero : E ≠ 0 := fun z => (hGCond.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have k1_2 := (hGCond.pos ⟨0, s0⟩).2.2.2
    have k2 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at k2
    replace k2 := k2.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (hGCond.kernel_iff_of_simple_factors ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at k1_2
    rw [← sq _ (hScaleKappa _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from k1_2, ← k2, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => hENeZero (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (mem_realSpan_adjoin.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (int_smul_mem_lattice (c := q) ⟨q, rfl⟩ (castIntVec_mem_lattice (ν j))) (cleared_rat_matrix_mulVec_mem d (castIntVec_mem_lattice (ν j)))
  replace hV : frameZeroSet V = (q : ℝ) • (frameZeroSet (ν j) + realSquareMatrix α *ᵥ frameZeroSet (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : frameZeroSet V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (mem_realSpan_adjoin.2 (by
    rw [← mulVec_smul, ← mem_realSpan_adjoin.1 (nm j), lie_bracket_preserved u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.mem_cone_of_close_to_E M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = frameZeroSet (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show frameZeroSet V - _ = (q : ℝ) • (z + realSquareMatrix α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, cartanForm_smul]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.nonneg8 x)) (sq_nonneg (q : ℝ))])
  refine ⟨mkNilpotentConeData B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 hENeZero
    ((congrArg frameZeroSet z).trans (map_zero (castIntVecHom _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show realSquareMatrix α *ᵥ frameZeroSet V = frameZeroSet V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← realSquareMatrix_mul2, hLeMul, show realSquareMatrix 1 = 1 from realMatrix_one, one_mulVec, add_comm]
  have hVMemAmbient : frameZeroSet V ∈ weightFiltration6 (coordinateVector2 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.weightFiltration_filtered_dual M R hPairIndep).2 0 z).1
    ((N.A.mem_weightFiltration_zero_iff M R hPairIndep).2 (st z k)) _ (N.A.mem_weightFiltration_of_eigen (by norm_num) (mem_realSpan_adjoin.1 v1)))
  have hDown := down2 Z hVMemAmbient fun i k => (Z.gap_le_of_lt i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (frameZeroSet V) (frameZeroSet V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, cartanForm_smul]
    exact (mul_le_pow_add5 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 hQCond) 2) ((a2 _).trans (mul_le_pow_add5 t (i := 2) (by linarith) (hNuQuadBound j) (C.nonneg8 _)))
      (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at hDown
  refine le_trans ?_ (hDown.trans v6)
  rw [domainPairMatrix_eq_quadForm]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((height_bound_of_offdiag ((all_domains D).mem _ _ B.1)).nonneg8 _)
end PureShimura2.SubdataAndModularForms.U
