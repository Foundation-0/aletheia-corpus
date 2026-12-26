/- Reading edition
Registers linear-approach instances for unfolded special constants and combines weighted
tensor estimates for transported subfamilies to prove the adic lifting statement with an
explicit polynomial bound in the dimension.
-/

import P.PureShimura.E.EmbeddingTransferOfIntegralStructures
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.S.SubdatumReductionAndCommutingSpans
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachWeighted {Sₜ stepCount2} {IndexType : Type} {weight6 : IndexType → ℝ} {n : IndexType → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) stepCount2 := instApprox
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachTensor {Sₜ stepCount2} {IndexType : Type} {weight6 : IndexType → ℝ} {n : IndexType → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) stepCount2 := instApprox
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachE2_2 {Sₜ stepCount2} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.e2 n)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.e2 n)) stepCount2 := instApprox
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachExpTwoPiI {Sₜ stepCount2} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.hIdem4 n)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.hIdem4 n)) stepCount2 := instApprox
set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix NumberField PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.GaloisTransferData PureShimura2.ModularFunctionBounds.SameWeightHeightLe Submodule
open scaleFactor5.SpanProjection (basePoint_mem)
open E.Estimates31 (ad_mulVec_of_mem mem_centralizer_iff3)
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector FrameworkConditions)
open NormedSpace (exp)
open scoped N.NilpotentOrbitDegeneration
variable {D' D E : Datum2} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* SquareMatrix D'.n ℚ} {ρ : K →+* SquareMatrix D.n ℚ}
  {ω : K →+* SquareMatrix E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : SquareMatrix D'.n ℚ} {g : SquareMatrix E.n ℚ}
theorem weighted_tensor_power_bound_transfer (w : ReductionTheoryBounds) (z : IntegralKernelBasisBounds) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 12) PureShimuraBounds2.WeightedTensor.Condition fun c => ∀ (D' E : Datum2) ι X W y, withinBounds n W D' → withinBounds n W E → AdmissibleExtension D' E ι 1 X → PureShimura2.W.SubFamily D' W y →
    PureShimura2.W.SubFamily E (W ^ c) (reindexRat ι y) := by
  obtain ⟨c, p⟩ := exists_fixed_commuting_span w z n
  obtain ⟨d, q⟩ := subfamily_of_commuting_span2 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, hSCondition⟩ := p D' W y (queryKey 1) o' s (mem_congruence_eq_one_add (M := 3) (one_mem _)).1 (denomBound_mono (denomBound_intCast _) (one_le_two.trans o.2.2.2))
    (by simp [reindexRat, queryKey])
  obtain ⟨A, rfl⟩ := exists_int_matrix_of_integral b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((realMatrix (height_mul2 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (realMatrix (height_mul2 A)).mulVecLin).ge (mem_map_of_mem hSCondition))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (castVec_mulVec2 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← domainPairMatrix_eq_quadForm] at t ⊢
    refine (le_mul_of_one_le_left (domainPairMatrix_nonneg m _) (Nat.one_le_cast.2 (hNormLeR o'.2.1))).trans ((pairForm_scaled_transport o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (mul_le_pow_add5 o.eq_zero_of_zsmul_eq_zero (natCast_le_pow2 o.1 o.eq_zero_of_zsmul_eq_zero) t (domainPairMatrix_nonneg s.1.1 _)).trans (pow_le_pow_of_le6 o.eq_zero_of_zsmul_eq_zero (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (realMatrix_ad_intertwine b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : isIrreducibleDatum D') (r' : Set.range ρ' = boundedIntegralGeneratorData D')
include s r'
variable (q : Set.range ω = boundedIntegralGeneratorData E) (b : AdmissibleExtension D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem adic_lift_of_core_statements (w : ReductionTheoryBounds) (z : IntegralKernelBasisBounds) (saturation5 : PullbackFormTransfer) : SubdataAndModularForms.UniformDescentOfSections := fun n => by
  classical
  obtain ⟨c, sp⟩ := weighted_tensor_power_bound_transfer w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, AdmissibleExtension D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (hNormLeR s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, hChartBounds2, hKAddTwo, hLower, hFirstTerm⟩ := kerFixedField s
  obtain ⟨K', _, _, -, ρ', r', hChartBounds, -⟩ := kerFixedField s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, hNormLeR s'⟩⟩
  have hInvFunLeftInverse := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 e3 hEstimate12 hRelBound hBounded19 using fun j : K' →+* K => E.Estimates31.exists_reduction_data s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, hInvFunLeftInverse, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, hInvFunLeftInverse _, and_self]
  replace hRelBound : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, hInvFunLeftInverse _] using hRelBound j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := card_ringHom_le_finrank2 K' K
  have hNatAbsLe : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have hPowLeScaledPow : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (killingMatrix2 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (hChartBounds.trans (l'.trans l)))), Int.natAbs_pos.2 hLower,
    (hNatAbsLe b₀.2.2.2.2.1).trans ((u1 _ _).trans (hPowLeScaledPow X)), Nat.div_pos l' (hNormLeR s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := exists_ring_hom_conj s' r' r b
    obtain ⟨η, i, rfl, t⟩ := etaOfScale s' r' (hEstimate12 j) (e2 j) (hRelBound j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, localShiftPoint (fun x => (hBounded19 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := coordWeight d x
    obtain ⟨A, f⟩ := hFirstTerm _ ((killingMatrix2 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (map_comp_mulVec2 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have hAbsDetLe : ∀ B, |(killingMatrix2 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((e3 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (hKAddTwo.trans ((Nat.pow_le_pow_left (hNatAbsLe b₀.2.2.2.2.1) _).trans (up (hChartBounds2.trans l)))) (hNatAbsLe k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (hAbsDetLe 0).trans (Nat.cast_le.2 (hPowLeScaledPow X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (saturation5 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (grading_rep s' r' (hEstimate12 j) (e2 j) (hRelBound j) (hBounded19 j) a.pos.2.1 a.pos.2.2.1) (a.coordForm i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, hGCondition⟩, hGWitness⟩, hLeafBound⟩ := leftLeaf s' r' (hEstimate12 j) (e2 j) (hRelBound j) (hBounded19 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, denomBound_mono hGCondition (le_trans (by omega) (hPowLeScaledPow _))⟩, hGWitness⟩, ?_, mono27 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, hAbsDetLe B, by omega⟩ (e2 j) (mono27 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change realMatrix l₁ *ᵥ realMatrix (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← ratMatrixToReal_mul, hLeafBound, ratMatrixToReal_mul, ← mulVec_mulVec]
  exact congrArg _ e
end PureShimura2.BinaryField
