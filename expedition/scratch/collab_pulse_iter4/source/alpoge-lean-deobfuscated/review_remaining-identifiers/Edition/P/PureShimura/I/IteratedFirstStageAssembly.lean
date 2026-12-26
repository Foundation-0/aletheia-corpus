/- Reading edition
Combines many model, reduction and Galois inputs indexed by a growth function to prove the
first stage statement for the iterated growth function.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.A.AuxiliaryRectangleAndGradedStatements
import P.PureShimura.T.ThetaRatioIntegralityAndMainAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.extendLie.ThetaModelValuation
open Matrix PureShimura2.normProduct CompatibleTransport PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open MatrixGroup (AuxiliaryBounds TorsionExponents Is harm)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : Vec2 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
theorem first_stage_iterated_of_inputs {ℱ : ℕ → ℕ} {S : Scheme2} (hGround5 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (pairModel_property : isBoundedMeasurable2.KummerInertiaRootGeneration) (star : isBoundedMeasurable2.vanishingCriterion) (monoElt : isBoundedMeasurable2.ModelProjectionProperties) (binaryEncode : ModPFrobenius.totalVGram) (progression2 : Lattice3.BoundedWeightEigenbasis) (off : renamingAwayTransfer) (heights_statement_holds : FormCharacterization) (a1 : FirstAuxIndex)
    (a3 : EtaleReductionAndChartTransfer) (invariant_integrality_holds : FrobeniusNorm.invariantIntegralityAtPrimes) (hFixed7 : PureShimuraBounds2.M.Level3GaloisActionLift S) (all : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) (full_model_reduction_of_tower : PureShimuraBounds2.M.GoodReductionOutsideModelBound ℱ) (coprime_similitude_spec_holds : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (galois_level_statement_of_inputs : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) (upper_of_model : PureShimuraBounds2.M.ModelValuationUpperSpec ℱ) (a2 : PureShimuraBounds2.M.LevelThreeTransportIndexBounds ℱ S)
    (nm : PureShimuraBounds2.M.BoundedDomainPlaneNorm ℱ S) (exists_twisted_conjugate2 : PureShimuraBounds2.M.BoundedCompatibleGradedLieData ℱ) (scaleChain : PureShimuraBounds2.M.BoundedDomainModelCondition ℱ S) (ack_iterate_bound : PureShimuraBounds2.C.effectiveArithmeticModelExistence ℱ) : PureShimuraBounds2.M.firstStageValue (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R hAdmissible z₀ xs ε li
  have := hGround5.selectCoordinateBlock hAdmissible.1.1
  have := hAdmissible.1.2.1.1
  have hAdmPart := hAdmissible.2.1
  have is := z₀.is
  have rat := xs.embed2
  have hRelation3 := full_model_reduction_of_tower T m R z₀.hasBoundedModelData
  have hZeroData := coprime_similitude_spec_holds D _ 3 T o m R z₀
  have al := fun p hp n v => PureShimuraBounds2.M.valData_apply (all D D R hAdmissible.1 hAdmissible.1) (p := p) hp v n
  have up := upper_of_model T m R z₀.hasBoundedModelData.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have hAdmBound := galois_level_statement_of_inputs D _ 3 R hAdmissible.1 z₀.affineLineGrading (progression2 D _ 𝔱 hAdmPart).1 hAdmissible.2.2.1
  replace hFixed7 := hFixed7 D _ 3 T o m R z₀ rfl
  have hXSat : m.CoordinatesIn (PureShimuraBounds2.M.boundedAlgField R) x := xs.hFirstCoord2
  obtain ⟨s, l, H, ν, 𝒬, E₀, hQSpec, hAdjTrace⟩ := exists_twisted_conjugate2 D R hAdmissible.1
  obtain ⟨R', _, N₀, hRefineBound, _, -, hRLe, ack_iterate_bound⟩ := ack_iterate_bound T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (scaleChain D _ 3 T o m R z₀) hQSpec hAdjTrace
    (nm D _ R rfl hAdmissible.1 3 z₀.affineLineGrading).ζ
  have sh : normalizationMatrix.IsWeightLabelMatch s H (-ν) := ⟨hQSpec.standard_statement.1, hQSpec.standard_statement.2.1, fun i => by rw [hQSpec.standard_statement.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (PureShimuraBounds2.M.boundedAlgField R ≤ PureShimuraBounds2.M.boundedAlgField R' ∧ PureShimuraBounds2.M.boundedAlgField (ℱ R) ≤ PureShimuraBounds2.M.boundedAlgField R') ∧ PureShimuraBounds2.M.boundedAlgField (ℱ R) ≤ PureShimuraBounds2.M.boundedAlgField R' ∧ PureShimuraBounds2.M.boundedAlgField R ≤ PureShimuraBounds2.M.boundedAlgField R' := ⟨⟨PureShimuraBounds2.M.boundedField_mono, PureShimuraBounds2.M.boundedField_mono⟩, PureShimuraBounds2.M.boundedField_mono, PureShimuraBounds2.M.boundedField_mono⟩
  have k₀ : PureShimuraBounds2.M.boundedAlgField R' ≤ PureShimuraBounds2.M.boundedAlgField (ℱ (ℱ R)) := PureShimuraBounds2.M.boundedField_mono
  obtain ⟨W, ψ, sz, t, un, ack_iterate_bound⟩ := ack_iterate_bound
  obtain ⟨f1, f2, hFactorialBound, hConstraint, hSpec, hWeight, hPowLe, hWitnessAux⟩ := ack_iterate_bound id
  obtain ⟨g1, g2, hComp, hCompAux, hSizeBound, hGLe, hDoubleG, hDoubleBound, hGOneProp, hGTwoProp, hTailProp, hIgnore⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.FieldOfDefinition H N₀ := ⟨f1, g1, g2, hComp, hCompAux, hSizeBound, hGLe, hDoubleG, hDoubleBound, hGOneProp, hGTwoProp, hTailProp, h1, h3, f2, hFactorialBound, h2, hConstraint, hSpec, hWeight, hPowLe, hWitnessAux⟩
  clear f1 f2 hFactorialBound hConstraint hSpec hWeight hPowLe hWitnessAux g1 g2 hComp hCompAux hSizeBound hGLe hDoubleG hDoubleBound hGOneProp hGTwoProp hTailProp h1 h2 h3 ack_iterate_bound
  have b := monoElt T D D o 1 _ m ⟨1, absoluteHeight_self⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → Place2 p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans hRLe) n)
      ⟨⟨((PureShimuraBounds2.M.large_primes_valid_act hGround5 R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have hTripleSquareLevel : ∀ d, 0 < d → IsPositiveMultipleOfThree (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨PureShimuraBounds2.M.small_mono3 hQSpec.sz.1 (hGround5.le_apply_self _), hRefineBound, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans hRLe, le.1.1, A, fun p hp n v d hd => ?_, hIgnore, fun p hp n v r m₀ δ hDelta => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, hPSpec, hPBound⟩ := nd p hp n v
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (hTripleSquareLevel d hd.1).1 (hTripleSquareLevel d hd.1).2
    exact ⟨a3 _ _ B (hTripleSquareLevel d hd.1) (valuation_natCast_eq_one_of_not_dvd5 hp v.lt n) L (pairModel_property T m _ p (hRelation3 p hp p1 _ v.lt) B q (u p hp ⟨(hTripleSquareLevel d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      theta_ratio_mem_integralClosure A t heights_statement_holds fun g k => (hZeroData p hp p2 _ v.lt v.lt (al p hp hPSpec v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have hPNotDvdThree : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have hThreeCoprimeP := (hp.coprime_iff_not_dvd.2 hPNotDvdThree).symm
  have intervalProjection2 : ∀ (M : ℕ) B, M.Coprime p → isBoundedMeasurable2.GradingRep (D' := D) o 1 M B → m.logT B → m.EtaleIdentityChart v.V B := fun M B c L q =>
    hDelta.bigraded_power_criterion.intervalProjection2 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, IsPositiveMultipleOfThree M → M.Coprime p → W.EtaleIdentityChart v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuation_natCast_eq_one_of_not_dvd5 hp v.lt n) L (intervalProjection2 M _ c L q)
  have pr : ∀ a ∈ PureShimuraBounds2.M.boundedAlgField R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (exists_int_close_of_frobenius_fixed hp v.lt k (hDelta.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim hPNotDvdThree n, hDelta.countable_algebraicClosure_rat.1, pr⟩, et', fun d c => ⟨et' _ (hTripleSquareLevel d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (hThreeCoprimeP.mul_left (c.pow_left 2)), theta_ratio_mem_integralClosure A t heights_statement_holds fun g => hDelta.bigraded_power_criterion.iso d g c⟩, norm2 A t heights_statement_holds hDelta.bigraded_power_criterion.hRelation3,
    (al p hp hPSpec v).2.1, zeta_statement t monoElt heights_statement_holds A v, witnessRelation t monoElt heights_statement_holds A invariant_integrality_holds hDelta.bigraded_power_criterion.hRelation3 (up p hp hPBound _ v.lt) intervalProjection2, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' hDelta.countable_algebraicClosure_rat.1, fun b _ => upper_companion hDelta.countable_algebraicClosure_rat.2 b⟩
  have := A.fin.1
  have fx := automorphism_fixes_field_of_residues hp.ne_zero hDelta.countable_algebraicClosure_rat.1 pr i
  obtain ⟨baseVal, ⟨u, mk⟩, -⟩ := hAdmBound σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := hDelta.bigraded_power_criterion.monoElt
  have cg : ∀ M : ℕ, M.Coprime p → sameValueAt M (u M) 1 := fun M c => ((hDelta.exists_iterated_contraction.expTower M 0 c).2.1 AlgNumbers σ _ u (fun i i' => by
    simpa only [pointToModel_eq_pr] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (hgIntegrable t monoElt pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, semilinear_of_twist, hPhiProp, co, mv⟩ := hFixed7 σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (hThreeCoprimeP.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => uniform_period_consequence2 A t heights_statement_holds binaryEncode hDelta.bigraded_power_criterion.hRelation3 lv L q baseVal mk (cg _ (hThreeCoprimeP.mul_left c)) semilinear_of_twist mv (fun f h =>
    (star T m _ p hDelta.bigraded_power_criterion.hRelation3 B σ Φ x q (intervalProjection2 M B c L q) semilinear_of_twist (fun a k h => i a h k) hPhiProp co pt rat (mv x x u (by rwa [pointToModel_eq_pr])
      (cg _ (hThreeCoprimeP.mul_left c)) fun k => (fx _ (le.2.2 (hXSat k))).symm) f h).imp_right And.left) pt act⟩
end PureShimura2.extendLie.ThetaModelValuation
