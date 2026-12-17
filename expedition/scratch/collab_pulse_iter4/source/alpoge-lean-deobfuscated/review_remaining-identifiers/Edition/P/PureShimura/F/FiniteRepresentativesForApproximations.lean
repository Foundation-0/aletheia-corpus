/- Reading edition
States that finitely many bounded representatives account for every approximation up to
unit factors, proves it, and assembles a further target from this and related statements.
-/

import P.PureShimura.C.CentralizerRepresentativeBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChartLiftingAndCosetStatements
import P.PureShimura.C.CrystallinePairRelationAxioms
import P.PureShimura.L.LevelTwoIntegralityAndApproximationDensity
import P.PureShimura.W.WeightedComparisonOfApproximations
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 MvPolynomial
open Lie (isAutomorphismMatrix)
open Ideal (mem_span_singleton)
def finiteRepresentativesStatement : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 28)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (MatrixGroup e), ↑s ⊆ PeriodData p e.H e.μ e.frobeniusOnValuationRing N ∧ forAllLiftStructures e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, approxChartWitness N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem finite_representatives_holds (w : boundedFiberWitnesses) (base15 : integralAutomorphismLevelTwo) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (fb : FrobeniusStructureUnique) (cn : InitialStructureAndFrobeniusCriterion) (hContinuity2 : FiniteCosetRepresentatives2) (lt : FrobeniusTwistInCosetSet) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) : finiteRepresentativesStatement := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc base15) <| forAllLargePrimesEnv_mp complexMatrixEmbedding <|
    forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight fb)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cn)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc hContinuity2) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc lt) <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ lt _ hContinuity2 _ cn _ fb _ complexMatrixEmbedding _ base15 N => by
  obtain ⟨s, weighted_comparison_holds, s2⟩ := (hContinuity2 N).2
  refine ⟨s, weighted_comparison_holds, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, hLocal, -, hLocalAux, -⟩ := w.2 p e.toLoc
  have ok := ((complexMatrixEmbedding _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, approximation_density_holds, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, hNuBound, ⟨a1, a2, a3⟩, hScaledNOneLe, -⟩ := properties_of_split_gadget mem_roots_map_of_eval_eq_zero c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * diagScale p e.H e.μ N ν e.W * ε) := Matrix.map_injective (iota_injective2 e.toLoc) hNuBound
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.frobeniusOnValuationRing (z.comp I.x) hLocal hLocalAux
  have k := (((cn _ _ _ ok e.W rfl e.frobeniusOnValuationRing U (exists_rat_point_near w _) hLocalAux).2 _ I).2 _ _ z Z hLocal hLocalAux q).1 (lowerTriangular_of_commutesWithCalc a1.1 a2 (diagonal_isWeightLowerTriangular _) (a3 _ ⟨_, l, q⟩))
  have ae := map_ringHom2 (diagEntryForm u) z
  have ar := diagEntryForm (base15.1 r (Submonoid.mem_sup_left hr.1))
  have wn : HasIndexFactorization p e.H e.μ ⊤ (hCofWeight p e.H e.μ e.W) := ⟨1, isLatticeAutomorphism_one, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := exists_diagonal_of_mem_torus hr.1
  have cm : Intertwining2 e.frobeniusOnValuationRing (hCofWeight p e.H e.μ e.W * ex e.H 0 * v.map z) (hCofWeight p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := trans9 (symm13 ae.1.1 (commutesWithCalc_map2 g2 k)) (a3 _ ⟨_, l, uniformization_map approximation_density_holds k⟩)
    rw [v3, Matrix.map_mul, pScaling_map] at this
    rw [TaggedIndex.ex_zero, mul_one]
    refine trans9 this ?_
    rw [Intertwining2, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, hScaledCZero, hMatrixEq⟩ : ∃ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ g, isAutomorphismMatrix e.H.L g ∧ frobTwist e.frobeniusOnValuationRing (hCofWeight p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.frobeniusOnValuationRing N 0 (v.map z) _ _ ⟨hLocal, (exists_rat_point_near w _).2.2.1, hLocalAux, rfl, etaleModP_id⟩ (fun _ h => absurd rfl h) (map_ringHom2 v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact pow_dvd_map z (mem_span_singleton.1 (v2 i j))))
    (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 e.toTaggedSlotIndex) hLocal.1 wn (diagonal_isWeightLowerTriangular _)) ⟨⟨⟨_, diagEntryForm (map_ringHom2 v1 z).1, by rw [TaggedIndex.ex_zero, mul_one]⟩, wn⟩,
      upper_conj_mul ar (diagonal_pow_bounded hν) (bounded_mul4 (diagEntryForm a1) (nonsing_inv ae)), cm⟩
  have it : ∀ N, iterate_shifted_ack_le e.frobeniusOnValuationRing (hCofWeight p e.H e.μ e.W) N = hCofWeight p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [iterate_succ3, pScaling_map, ih, pow_succ']
  have hPowDiagEq : hCofWeight p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * diagScale p e.H e.μ N ν e.W := by
    rw [hCofWeight, diagScale, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (abs_weight_dot_le_one2 e.toTaggedSlotIndex i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [frobTwist, ← iterate_conjugation_comm cm, it, ← mul_assoc, hPowDiagEq] at hMatrixEq
  obtain ⟨n, ⟨n1, g', hGPrimeProp, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (nonsing_inv (diagEntryForm hScaledNOneLe)).1.1.mul (hScaledCZero.1.mul hGPrimeProp), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (bounded_det2 ae), ← mul_assoc _ _ (I.e.map z), hMatrixEq]
  simp only [mul_assoc])
theorem assemble_target_from_representatives (w : boundedFiberWitnesses) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (auxInput5 : ChartDerivationBasis) (un : FrobeniusLiftStatement2) (nb : UniversalChartLiftData) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (hOrderAux : BaseChangeInvariance) (coordForm : QuasiperiodicLiftProperties2) (sp : AdjustedDegreeRigidity) (hFlatRep : henselLiftingStatement)
    (pr : PairConsistencyAtLevelEight) (cartanForm_map_one : weightedComparisonStatement) (complement_mul_add : finiteRepresentativesStatement) : AdjustedDegreeFactorization := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp nb <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <| forAllLargePrimesEnv_mp hOrderAux <| forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp sp <| forAllLargePrimesEnv_mp hFlatRep <| forAllLargePrimesEnv_mp pr <| forAllLargePrimesEnv_mp cartanForm_map_one <| forAllLargePrimesEnv_mp complement_mul_add <|
    forAllLargePrimesEnv_of_forall fun D _ p _ e _ h3 _ complement_mul_add _ cartanForm_map_one _ pr _ hFlatRep _ sp _ coordForm _ hOrderAux _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ nb N M c a m U φ I l hLAux a' m' κ hKappa O _ χ z x' Γ o h => by
  have exists_rat_point_near := exists_rat_point_near w e.toLoc
  obtain ⟨s, s1, s2⟩ := complement_mul_add N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (hFlatRep N M c a m U φ I l hLAux n (s1 n.2) ((pIdeal p O).comap z) (Ideal.comap_isPrime _ _))
    (PureShimura2.IsPrimrecBoundedIndex.span_le_comap z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, hTProp, hIComp⟩ := exists_frobenius_extension_of_charts exists_rat_point_near auxInput5 un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v hIComp using fun n => hIComp n (Finset.mem_univ n)
  by_contra ne
  have hT := ((hOrderAux _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, TaggedSlotIndex N b κ' I n V π y g → ∀ t ∈ V.coefficientSpace, ∀ ξ u, IsUnit u → approxChartWitness N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        exponentialTransportMatrix e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (isUnit_det2 u0), mul_assoc]
      rfl
    exact ⟨_, this, cartanForm_map_one M c a m a' m' b k.1 N κ hKappa κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := exists_factor_of_range e.ι (iota_injective2 _) e.ι.range.subtype fun r => r.2
  have hPairIff : ∀ (b : LevelStructure2 e (3 * M)) (j : e.W →+* T) ξ, pairConsistencyIndicator e b j ξ ↔ normProduct.constantsFactorThroughSubring b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (iota_injective2 _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : LocalChart4 e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), harm U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.coefficientSpace, ∀ ξ u, IsUnit u →
        approxChartWitness N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨minimalActivityWeight, mk', hm, hShAux, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.approxData.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.approxData.fn _ _ minimalActivityWeight
    by_cases hCrossEq : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, hNotCrossEqR⟩ := not_forall.1 hCrossEq
      obtain ⟨r', hCrossNe⟩ := not_forall.1 hNotCrossEqR
      obtain ⟨d, hd⟩ := exists_dvd_pow hTProp.1 hTProp.2.1 (sub_ne_zero.2 hCrossNe)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, hIComp n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ exists_rat_point_near.2.1 _ (levelSet_mul_mem mk' (levelSet_inv_mem h3 hKappa))).1 _ minimalActivityWeight _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have hCoordForm := coordForm M c a m _ minimalActivityWeight N _ _ _ _ _ fa
    have comp_j_eq : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.comp_j_eq, hIComp n]; rfl
    haveI := hTProp.2.1
    obtain ⟨γ, hγ, c', hMem8, η, η', G, G', ζ, hOneLeIOne, hThreeLeTwoPow, hOneLeCo, hKMulCoLe, hFirstCubicLe⟩ := e.approxData.exists_avoiding_lift_maximal M c _ minimalActivityWeight a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ hTProp.1.2 inferInstance
      (fun c' hMem8 x _ _ r _ k => ((nb M c c' hMem8).1 r k).1 x) ((hPairIff _ _ _).1 (pr M c a m _ minimalActivityWeight N _ T _ _ _ _ hTProp.1 hTProp.2.1
        (((hOrderAux _ N a m _ minimalActivityWeight _ _ _ _ _ _).2 hCoordForm.1).1 T (v n)))) ((hPairIff _ _ _).1 (comp_j_eq ▸ pr M c a m a' m' N κ T _ _ _ _ hTProp.1 hTProp.2.1 hT)) hCrossEq
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := hCoordForm.2.2.2.2.2.2 a' m' c' hMem8 γ hγ η G η' G' hOneLeIOne hThreeLeTwoPow T (v n) ζ hTProp.1.2 hOneLeCo
    have hMono := levelSet_mul_mem (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 hγ)) mk'
    have hRelation : TaggedSlotIndex N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', hMono, hm.comp r1, (bounded_mul4 (map_ringHom2 (by
      rw [Units.val_mul, coe_units_inv]; exact bounded_mul4 (diagEntryForm (over_gauge_automorphism_lowerTriangular hThreeLeTwoPow).1) (nonsing_inv (diagEntryForm (over_gauge_automorphism_lowerTriangular hOneLeIOne).1))) _) (map_ringHom2 (diagEntryForm hShAux) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← hIComp n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at hRelation
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) exists_rat_point_near.2.1 _ (levelSet_mul_mem hMono (levelSet_inv_mem h3 hKappa))).2
    obtain ⟨Z, hZDeg, hZEval⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (congruentModAwayFromP (3 * M) (auxWidth p (castMap2 γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : congruentModAwayFromP (3 * M) (auxWidth p (castMap2 γ) * κ' n * κ⁻¹) 1
      · replace cg := congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet hKappa) cg
        rw [mul_assoc, gen_inv_mul h3 hKappa.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', hTProp,
          ⟨m', hKappa, hRelation.2.2.1, hRelation.2.2.2.1, hRelation.2.2.2.2.mono_level cg⟩, r2, hKMulCoLe, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => hTProp.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := exists_dvd_pow hTProp.1 hTProp.2.1 hZDeg
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, hRelation.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((isUnit_of_p_dvd_sub_unit hTProp.1.2 isUnit_one (by rw [← hKMulCoLe]; simpa using p_dvd_map_of_p_dvd ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, cartanForm_map_one, complement_mul_add⟩ := P0 _ _ _ _ _ _ _ hRelation t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ complement_mul_add (isUnit_of_not_p_dvd exists_rat_point_near.2.1 exists_rat_point_near.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← cartanForm_map_one, hZEval cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F hWidthBound periodVector3 cube_apply_eq_zero using W
  obtain ⟨V', τ, ρ, t1, t2, hRhoProp⟩ := exists_common_refinement exists_rat_point_near quarterMin auxInput5 V π hWidthBound .univ
  obtain ⟨t, hZilberPink, hAllStatements⟩ := hRhoProp T _ v hTProp.1.2 periodVector3
  have := constantCoeff_compat exists_rat_point_near hEtaleIdempotent cl a.intervalProjection2 (chart_point_eq_of_close_coords w m) (x := τ.comp I.x) (hLAux.pull t1).1 t hTProp.1 hTProp.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ baseHom2 Γ', approxChartWitness N a' κ ξ baseHom2 Γ' ∧ o = Sum.elim baseHom2 fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.comp_j_eq, ← RingHom.comp_assoc, hZilberPink]
      exact adjusted_divisibility_transfer mem_roots_map_of_eval_eq_zero c m m' hT _ f fun ξ baseHom2 Γ' q => k _ _ ⟨baseHom2, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r hR _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l hLAux a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (cube_apply_eq_zero ⟨n, n1⟩ _).2 _ (((hWidthBound _).comp_j_eq _).symm.trans ((t1.comp_j_eq r).trans hR)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, hAllStatements] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (cube_apply_eq_zero n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact hTProp.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (hTProp.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem target_statement_holds (w : boundedFiberWitnesses) (rel : FiniteGrowthAlgebra.chevalleyRelationsStatement) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (auxInput5 : ChartDerivationBasis) (un : FrobeniusLiftStatement2) (fb : FrobeniusStructureUnique) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (hOrderAux : BaseChangeInvariance)
    (cn : InitialStructureAndFrobeniusCriterion) (hContinuity2 : FiniteCosetRepresentatives2) (lt : FrobeniusTwistInCosetSet) (nb : UniversalChartLiftData) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (coordForm : QuasiperiodicLiftProperties2) (on : TaggedIndexCharacterization) (sp : AdjustedDegreeRigidity) (hFlatRep : henselLiftingStatement) : AdjustedDegreeFactorization :=
  assemble_target_from_representatives w hEtaleIdempotent cl quarterMin auxInput5 un nb mem_roots_map_of_eval_eq_zero hOrderAux coordForm sp hFlatRep (adjusted_implies_pair_consistency2 w hEtaleIdempotent cl quarterMin e1 nb mem_roots_map_of_eval_eq_zero) (weighted_comparison_holds coordForm on) (finite_representatives_holds w (integral_automorphism_level_two_holds w rel) complexMatrixEmbedding fb cn hContinuity2 lt mem_roots_map_of_eval_eq_zero)
end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
