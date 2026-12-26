/- Reading edition
States that approximation witnesses lift to power-series families with lower triangular
transported matrices, proves it from hypotheses, and combines it with other statements
into a main target.
-/

import P.PureShimura.H.HodgeDecompositionLiftAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.T.TransportPackageFromTopInputs
import P.PureShimura.Q.QuasiperiodicLiftConsequences
import P.PureShimura.L.LevelTwoIntegralityAndApproximationDensity
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 MvPowerSeries
open Lie (isAutomorphismMatrix)
open Ideal (mem_span_singleton)
def powerSeriesLiftStatement : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 23)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, normProduct.Lift a ψ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    isAutomorphismMatrix e.H.L g → approxChartWitness N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.ExponentVector z θ → ∃ y, ∃ k : SquareMatrix e.s.N (LatticeModel.FormalCoordinateData e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      isAutomorphismMatrix e.H.L k ∧ isWeightTriangular e.H e.μ (k * n.map C * I.e.map θ) ∧ TriBits a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem power_series_lift_holds (w : boundedFiberWitnesses) (hOrderAux : PowerSeriesLiftProperties) (auxInput5 : ChartDerivationBasis) (base15 : integralAutomorphismLevelTwo) (h : UnitMinorIndependentOfLift) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (fb : FrobeniusStructureUnique) (cm : CommutationTransferAlongCharts) (lw : FrobeniusMatrixNormalForm) (orbitInput2 : FrobeniusDeformationUnique) (nb : DerivationCompatibility2) (ty : ParallelTransportUnique)
    (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) : powerSeriesLiftStatement := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc base15) <| forAllLargePrimesEnv_mp h <| forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight fb)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cm)) <|
    forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight lw)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight orbitInput2)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight nb)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight (Witness.core_structure_of_uniqueness ty nat hgZero2))) <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ K _ nb _ orbitInput2 _ lw _ cm _ fb _ complexMatrixEmbedding _ h _ base15 N M c a m U φ I l _ => by
  obtain ⟨-, scale2, -, hSigmaBound3, -⟩ := w.2 p e.toLoc
  have ok := ((complexMatrixEmbedding _ a m).2 _ l).1
  obtain ⟨⟨⟨u, hU⟩, -⟩, hFrameCond, hFrameAux, G, approximation_density_holds, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ hTheta20 ⟨α, y, o, t⟩ ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, approximation_density_holds⟩ (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 e.toTaggedSlotIndex) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G approximation_density_holds).1 (lowerTriangular_of_commutesWithCalc u hFrameCond (v2 ▸ isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst scaled_C_zero_add_beta_le_C_zero_aux
  obtain ⟨⟨φ', l'⟩, k'⟩ := complexMatrixEmbedding _ a' m'
  have hLiftCond := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, hPsiCond, pd, -⟩ := hOrderAux p e.s.m e.W e.frobeniusOnValuationRing fact_prime scale2 hSigmaBound3
  replace hPsiCond := hPsiCond ψ pl
  have cc := lift_comp_constantCoeff hOrderAux fact_prime pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd hPsiCond
  obtain ⟨⟨baseMatrix, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd hPsiCond
  obtain ⟨⟨G₀, hBaseMatrix, -⟩, -⟩ := fb _ _ _ hLiftCond _ e.frobeniusOnValuationRing x' scale2 hSigmaBound3
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => gaugeRelation_symm_of_isUnit u (hFrameAux _)) approximation_density_holds (symm13 u g2) ψ θ Gc baseMatrix pd hPsiCond gc ga
  have ae := map_ringHom2 (diagEntryForm ⟨u, hU⟩) θ
  rw [inv_map (isUnit_det2 u)] at c1
  replace c1 := symm13 (nonsing_inv ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (bounded_det2 ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (exists_rat_point_near w _) hSigmaBound3 _ I _ ψ θ Gc pd hPsiCond gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := trans9 c1 c2
  obtain ⟨un, fn⟩ := base15.2.2 N n hn
  have hConstantCoeffAux := upper_mul un (upper_zero_of_automorphism (map_ringHom2 ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, hRadiusAux, ⟨a1, a2, a3⟩, b1, b2, hFirstIndexBound⟩ := properties_of_split_gadget mem_roots_map_of_eval_eq_zero c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e2 f)
  replace hRadiusAux : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (iota_injective2 e.toLoc) hRadiusAux)
  have hCombinedEstimate := trans9 (trans9 (a3 _ ⟨_, l, uniformization_map ga cc⟩) (torus_weightDiagonal_commutes (N := N) (ν := ν) hr)) (symm13 b1.1 (hFirstIndexBound _ ⟨_, l', hBaseMatrix⟩))
  have fg : isWeightTriangular e.H e.μ g := weightLowerTriangular_of_mul_right (isWeightTriangular_mul fn (isWeightTriangular_map (isWeightTriangular_map hFrameCond θ) _)) (isRegular_det_of_upper scale2.1 hConstantCoeffAux) (by
    obtain ⟨r, rfl⟩ := exists_diagonal_of_mem_torus hr.1
    rw [hRadiusAux]; exact isWeightTriangular_mul (inv10 b2 (isUnit_det2 b1.1)) (isWeightTriangular_mul (isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (diagonal_isWeightLowerTriangular _)) a2))
  have hConstantCoeffRel : Intertwining2 e.frobeniusOnValuationRing (G'.map constantCoeff) G₀ g := eq_of_mul_right scale2.1 hConstantCoeffAux (by
    have := commutesWithCalc_map2 c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← hRadiusAux] at hCombinedEstimate
    rw [mul_assoc, hCombinedEstimate, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (exists_rat_point_near w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨hY2, hLiftAux, ⟨G₁, g₁, hMatrixRel⟩, Y, t1, t2⟩, -⟩ := orbitInput2 _ _ _ hLiftCond _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance hBaseMatrix wn (nonsing_inv (diagEntryForm hTheta20))
    (symm13 hTheta20.1 hConstantCoeffRel)
  have pp := Witness.dividedPowerCond_span_prime fact_prime h3 scale2
  have hConstantCoeffY := map_ringHom2 hY2 constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.torsion_card_eq_of_base_change hLiftCond pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (bounded_det2 hConstantCoeffY), t2]; exact isWeightTriangular_mul (inv10 (isWeightTriangular_map hLiftAux _) (bounded_det2 hConstantCoeffY)) (inv10 fg (isUnit_det2 hTheta20.1)))
  rw [(K.ty _ _ _ hLiftCond _ _ _ _ _ pp t1.1).1.unique t1 (K.one2 hLiftCond pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [inv_map (bounded_det2 hY2), t2, nonsing_inv_nonsing_inv _ (isUnit_det2 hTheta20.1)], (nonsing_inv hY2).1,
    isWeightTriangular_mul (isWeightTriangular_mul (inv10 hLiftAux (bounded_det2 hY2)) (isWeightTriangular_map fn _)) (isWeightTriangular_map hFrameCond _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y baseMatrix G₁ _ hLiftCond pl ga g₁ (trans9 c2 (symm13 hY2.1.1 hMatrixRel)) d fun r =>
    DFunLike.congr_fun x1 r ▸ derivation_coeff_zero (exists_rat_point_near w _) auxInput5 θ pd.2.toIsHausdorff d r)
theorem assemble_main_from_lift (w : boundedFiberWitnesses) (hOrderAux : PowerSeriesLiftProperties) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (auxInput5 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) (ga : RootAdjunctionStatement) (base15 : integralAutomorphismLevelTwo) (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique)
    (monoElt : AnnihilatingPolynomialExists) (cartanForm_map_one : approximationDensityStatement) (complement_mul_add : powerSeriesLiftStatement) : TaggedSlotExistence := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc base15) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight (Witness.core_structure_of_uniqueness ty nat hgZero2))) <| forAllLargePrimesEnv_mp monoElt <| forAllLargePrimesEnv_mp cartanForm_map_one <| forAllLargePrimesEnv_mp complement_mul_add <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ complement_mul_add _ cartanForm_map_one _ monoElt _ K _ base15 N M c a m U φ I l nb hLocalCond n hn => by
  obtain ⟨-, scale2, -, hSigmaBound3, -⟩ := w.2 p e.toLoc
  have exists_rat_point_near := exists_rat_point_near w e.toLoc
  have pd := (hOrderAux p e.s.m e.W e.frobeniusOnValuationRing fact_prime scale2 hSigmaBound3).2.2.1
  obtain ⟨a', m', κ, hKappa, hConstructionAux⟩ := cartanForm_map_one N M c a m U φ I l nb hLocalCond n hn
  obtain ⟨hs, complement_mul_add⟩ := complement_mul_add N M c a m U φ I l nb
  obtain ⟨P, p0, monoElt⟩ := monoElt M c a m a' m' N κ
  haveI := (e.approxData.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U exists_rat_point_near hLocalCond (P.map I.x) ((Polynomial.map_ne_zero_iff
    (injective_of_saturated_of_regular (saturated_of_etale_coordinates exists_rat_point_near hLocalCond nb.1 a.intervalProjection2) ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, hRho⟩ := exists_common_refinement exists_rat_point_near quarterMin auxInput5 (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', b1, b2, -, hLiftAux2⟩ := quarterMin p _ a'.R T.S _ fact_prime ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_coordinate_ring_properties a'.intervalProjection2)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := exists_finite_unit_cover exists_rat_point_near e1 (T.up i b1 b2)
  let 𝒮 := fun (V : LocalChart4 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : SquareMatrix e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.ExponentVector z θ ∧ isAutomorphismMatrix e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ TriBits a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    approxChartWitness N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, harm U V π → V.Db → V.Lower2 (𝒮 V π x' Γ) → ∃ g, TaggedSlotIndex N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, hX1_3, scaled_C_zero_add_beta_le_C_zero_aux, hThetaAux, -⟩ := exists_point_of_dense d u
    have st := saturated_of_chart_point exists_rat_point_near e2 d z0 x1
    have inj := injective_of_saturated_of_regular st V.pad pd.1
    obtain ⟨Y, hY⟩ := (upper_mul (upper_map (base15.2.2 N n hn).1 V.j) (upper_zero_of_automorphism (map_ringHom2 (diagEntryForm I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at scaled_C_zero_add_beta_le_C_zero_aux
    have e : (Γ * Y).map θ = (p : LatticeModel.FormalCoordinateData e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, scaled_C_zero_add_beta_le_C_zero_aux, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => mem_varIdeal_pow_of_regular_mul st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at scaled_C_zero_add_beta_le_C_zero_aux
    obtain rfl := Matrix.map_injective inj scaled_C_zero_add_beta_le_C_zero_aux
    refine ⟨of g, m', hKappa, hm, lift_exists (K.hRelation3 _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj hX1_3, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, weightMinor_map]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := exists_derivation_pushforward exists_rat_point_near auxInput5 θ pd.2.toIsHausdorff AuxiliaryHypothesis.partialDeriv (fun i l => by
        rw [x1.2.2, map_add, AuxiliaryHypothesis.partial_deriv_C, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact derivation_relation_of_injective inj k (hThetaAux φ φ' d')
  have hm : ∀ j, harm U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i b1 b2) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := mem_ideal_of_weightedHomogeneous hLocalCond (dense_inter_unit_locus exists_rat_point_near hLocalCond hConstructionAux h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, hTheta20, o⟩, hPointAux⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U exists_rat_point_near z z0).1
    obtain ⟨Y, k, rfl, rfl, hX1_3, hYCond, fl⟩ := complement_mul_add n hn a' m' κ z x₀ g θ hTheta20 o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o hYCond fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => monoElt α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) hYCond fl o.2
    choose v v1 v2 using fun j => ga _ z0 hPointAux θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := hRho _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := hLiftAux2 _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) scale2 exists_rat_point_near.2.2.1
    obtain ⟨preimage, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map preimage = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp preimage, ⟨preimage, k, ⟨((hm j).comp_j_eq preimage).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, hX1_3, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((hPt p _ _ U exists_rat_point_near).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem main_statement_holds3 (w : boundedFiberWitnesses) (rel : FiniteGrowthAlgebra.chevalleyRelationsStatement) (hOrderAux : PowerSeriesLiftProperties) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (auxInput5 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) (ga : RootAdjunctionStatement) (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback)
    (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (orbitInput2 : FrobeniusDeformationUnique) (nb : DerivationCompatibility2) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (inducedMap : GroupStructureAndHeckeTori) (cm : CommutationTransferAlongCharts) (lw : FrobeniusMatrixNormalForm) (monoElt : AnnihilatingPolynomialExists) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (preserves_of_rel : EqualizerImageLower) : TaggedSlotExistence :=
  assemble_main_from_lift w hOrderAux quarterMin e1 e2 auxInput5 hPt ga (integral_automorphism_level_two_holds w rel) ty nat hgZero2 monoElt (approximation_density_holds w (integral_automorphism_level_two_holds w rel) mem_roots_map_of_eval_eq_zero preserves_of_rel inducedMap)
    (power_series_lift_holds w hOrderAux auxInput5 (integral_automorphism_level_two_holds w rel) (unit_minor_independent_of_lift ty complexMatrixEmbedding) complexMatrixEmbedding fb cm lw orbitInput2 nb ty nat hgZero2 mem_roots_map_of_eval_eq_zero)
end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
