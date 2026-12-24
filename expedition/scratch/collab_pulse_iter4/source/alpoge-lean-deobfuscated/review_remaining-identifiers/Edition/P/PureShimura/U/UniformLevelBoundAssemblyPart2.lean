/- Reading edition
Combines many hypothesized uniform constant bounds and structural statements to prove a
uniform level bound of exponent thirty for the family attached to a scheme datum.
-/

import P.SpecialPoints.U.UniformConstantSchedule

set_option autoImplicit false
open PureShimuraBounds2.UniformConstantBounds (ExistsAckBounded hPos13 add_le_pow_add_succ2 mul_le_pow_add9 pow_le_pow_mul7 le_add_two_pow_one le_add_two_pow_self)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds2.ScaleAtLeast65536 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.Ab
open Matrix PureShimura2.L PureShimura2.HasPermutationExpansion PureShimura2.AdicBranch.M
open Siegel2 (MatrixFamily intToRat SymplecticIndex)
open E (ComplexSubfield)
variable {g : ℕ} {D : Datum2} {C : D.ThetaFamilyData} {y : Vec2 D.n ℝ} {U V : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g} {k k' : ComplexSubfield}
  {O : ValuationSubring ℂ}
theorem uniform_level_bound_assembly (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (base : Siegel2.ThetaBaseExistence) (a1 : Siegel2.NormalizedThetaGaloisExistence) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (overflow_le_bucket_capacity : F.SpecialLieStructure)
    (minLie : F.MinimalLieDomainProperties) (t1 : StabilizerFixesCentralizerModLevel) {S : Scheme2} (pl : CoordinateDenominatorBound) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (ge : PrimeToPTorsionGeneration S) {D : Datum2} {U₀ : RationalSubspace D.n} {c₀ maxDegree2 hCompat7 eq_zero_of_mem_cartan_of_central cF R₁ : ℕ}
    (hSurj12 : PureShimuraBounds2.UniformConstantBounds.binaryDegreeConst D c₀) (re : PureShimuraBounds2.UniformConstantBounds.binaryHeightConst D maxDegree2) (hExtStab : PureShimuraBounds2.UniformConstantBounds.periodWitnessBound S D hCompat7) (tor : PureShimuraBounds2.UniformConstantBounds.subspaceFirstConst S D U₀ eq_zero_of_mem_cartan_of_central) (fl : PureShimuraBounds2.UniformConstantBounds.subspaceSecondConst S D U₀ cF)
    (aeval_mul_of_eigen : ∀ g ≤ maxDegree2, hPos13 R₁ (PureShimuraBounds2.UniformConstantBounds.binaryStatementConst S D g)) (sp : ∀ g ≤ R₁, hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.binaryPolyConst g)) (lc : ∀ g ≤ R₁, hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.killingInitialConst D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : hCompat7 ≤ R₀) (_ : eq_zero_of_mem_cartan_of_central ≤ R₀) (_ : cF ≤ R₀) (_ : (killingMatrix2 D.L ℤ).det.natAbs ≤ R₀) : ExistsAckBounded 30 R₀ (PureShimuraBounds2.UniformConstantBounds.subspaceFourthConst S D U₀) := by
  classical
  choose! alpha_coroot A₀ aeval_mul_of_eigen using aeval_mul_of_eigen
  choose! cS S₀ sp using sp
  choose! lcDegree L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ PureShimuraBounds2.A 20 R₀, ∀ p ≤ maxDegree2, ∀ q ≤ alpha_coroot p, ((lcDegree q).factorial + (eq_zero_of_mem_cartan_of_central + eq_zero_of_mem_cartan_of_central + (1 + alpha_coroot p +
      (cF + 2) * alpha_coroot p + (q + q + 1) + 2) * cS q + (alpha_coroot p).factorial + ((killingMatrix2 D.L ℤ).det.natAbs + hCompat7))) * lcDegree q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (overflow_le_bucket_capacity D U y d.2.1.1).1
  have hFindSpec := Nat.find_spec ex
  have hFindMinimal := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at hFindSpec hFindMinimal
  have hTwoLeRankAddEta : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, hFindSpec, Control.fin hTwoLeRankAddEta hFindSpec.1 ?_⟩
  obtain ⟨g₀, hGZeroSpec, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, aeval_mul_of_eigen⟩ := aeval_mul_of_eigen g₀ hGZeroSpec y k U N ρ₀ τ₀ i₀ r i u₀ r1 hFindSpec
  obtain ⟨N', n1, hNPrimeSpec⟩ := hExtStab y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, hRoutingBound2⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, hTPrimeLower, hTPrimeUpper, -, hRoutingBoundPrime⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace aeval_mul_of_eigen : ∀ σ ∈ hgLe2 k', ∃ u v, (S.C D).GaloisCompatibleData σ y y u ∧ Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ CongruenceCompatible U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := exists_padic_rep_of_fixed_field (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (aeval_mul_of_eigen σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have hOverExtension : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (aeval_mul_of_eigen σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, hDomainSpec⟩ := hSurj12 y i.1
  have lm : V ⊔ U ≤ D.partner y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (hgLe2 k')) (k₁ : ComplexSubfield), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight2 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : Place2 l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeight2 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        SubFamily U ρ τ k₂ b → DualityCondition D.L P.O (((lcDegree g).factorial * (t * t' * b * (alpha_coroot g₀).factorial * ((killingMatrix2 D.L ℤ).det.natAbs * N') : ℕ)) ^ lcDegree g)
          (degreeBlock U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨b1, -, b2, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ DiagonalTorsion D.L P.O t₁ (degreeBlock (traceOrthogonalCenter y)) (hSignSq (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(hRoutingBoundPrime l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (hRoutingBound2 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := exists_finite_index_subgroup_dualityCondition l1 routing_lower_bound hAuxInput13 t1 P i le d u.re (Nat.factorial_ne_zero _) hm aeval_mul_of_eigen
      (fun N => exists_field_trivial_level l1 routing_lower_bound base a1 hThetaAux24 c2 f1 (hOverExtension _ le_rfl f)) (lc g (g1.trans (A₀ _ hGZeroSpec)) P.O) ⟨⟨(hDomainSpec V U d).1, (hDomainSpec V U d).2.1, b1,
        inf_le_left.trans (by rw [← d.2.2.1, degreeBlock_sup])⟩, ⟨fun a m b q => span_normalizes_of_le_centralizer inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, degreeBlock_sup, degreeBlock_sup, ← sup_assoc]), span_normalizes_of_le_centralizer d.2.2.2.1⟩, s2, b2⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b hExtension hBSpec hDeltaLe hTensorSpec => h4 k₂ b _ hExtension hBSpec hDeltaLe hTensorSpec (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', hKTwoSpec, hKTwoAux⟩ := exists_bounded_cutoff_field f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace hKTwoAux := hKTwoAux.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at hKTwoAux
  obtain ⟨b, b1, b2⟩ := sp g (g1.trans (A₀ _ hGZeroSpec)) k₂ τ _ (hOverExtension _ le' hKTwoSpec.1) (endoRange_isFlat l1 u.re) (endoRange_le_partner overflow_le_bucket_capacity u ((minLie D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace b1 := b1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hKTwoAux 2) _)
  have hInitialBound := b2.1.1
  have d0 := (Int.natAbs_pos (a := (killingMatrix2 D.L ℤ).det)).2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by rw [killingMatrix_eq_map_intCast ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have hXLeMul := le_mul_of_one_le_right (zero_le_two.trans hTwoLeRankAddEta) o
  have hTwoLeMul := hTwoLeRankAddEta.trans hXLeMul
  have hPrimeFactorsPowBound : Control _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans hTwoLeRankAddEta)).trans_eq (pow_one _).symm)
  have bp : ∀ a, Control _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ hPrimeFactorsPowBound.pow a :).of_dist_le2 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → Control _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans hTwoLeRankAddEta) hXLeMul _)
  refine le_trans (Control.of_dist_le2 (((Control.constantLift hTwoLeMul _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).of_dist_le2 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le hTPrimeUpper)).of_dist_le2 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).eq_zero_of_zsmul_eq_zero hTwoLeMul).pow _)).of_dist_le2 dg).mul (bp _)).eq_zero_of_zsmul_eq_zero hTwoLeMul).pow _ |>.of_dist_le2 b1)).mul
        (Control.constantLift hTwoLeMul _) |>.mul ((Control.constantLift hTwoLeMul _).mul (up hNPrimeSpec)))).pow _) (hFindMinimal _ (local_spec_transfer hFindSpec (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans hTwoLeMul) (hE g₀ hGZeroSpec g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨hKTwoSpec.1, fun σ s => Subgroup.mem_iInf.1 (hKTwoSpec.2 σ s) _⟩ b1 b2⟩
end PureShimura2.BinaryPolynomial2.Ab
end
end
