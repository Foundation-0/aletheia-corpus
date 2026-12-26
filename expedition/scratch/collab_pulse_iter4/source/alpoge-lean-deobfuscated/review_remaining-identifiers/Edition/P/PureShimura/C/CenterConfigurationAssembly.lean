/- Reading edition
Shows that points transported along bounded inclusions gain spread polynomially in the
inclusion height, then uses this to prove the explicit center configuration statement.
-/

import P.PureShimura.R.ReductionSectionIntertwining
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.U.UniformDomainPairBounds
import P.PureShimura.N.NumericalDomainAndReductionBounds
import P.PureShimura.C.CentralizerLiftHeightBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GaloisTransferData
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily)
variable {D₀ D : Datum2} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : SquareMatrix D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
section
variable (a : adjointProjector D e) (S : Sc D₀ D (e * realMatrix ι) e s)
include S
include a
end
theorem exists_spread_gain_along_inclusion (num : NumericalDomainBounds) (lieCenter : BoundedGeneratorAlgebraField) (s₀ : isIrreducibleDatum D₀) {y : Vec2 D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.pointwiseTest y).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ D ι X, isIrreducibleDatum D →
    D.n ≤ n → AdmissibleExtension D₀ D ι X X → IsReduced2 D ((X + 2) ^ c) (reindexRat ι y) := by
  obtain ⟨c, lieCenter⟩ := lieCenter n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K, k⟩ := PureShimuraBounds2.WeightedTensor.EqualityExpansion.uniform_domain_pair_basis_bound D₀ y
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := lieCenter D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, cartanForm_map_one, hq⟩ := denomBound_exists_scaled_lift b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, matrixCentralizer a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ Transfer4.queryKey ω *ᵥ ι *ᵥ matrixCentralizer (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (matrixCentralizer a ᵥ* killingMatrix2 D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (matrixCentralizer a ᵥ* killingMatrix2 D.L ℚ))) fun ω w x => by
      change (matrixCentralizer a ᵥ* killingMatrix2 D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = matrixCentralizer (Pi.single i 1) from funext fun j => by simp [matrixCentralizer, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, hvSpec⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← hvSpec]
    simpa [matrixCentralizer, Transfer4.queryKey, sq_le_mul_self, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have hNumBound := ((num D l _ m _ m).2.2.2.2.2.2.2 (countable_algebraicClosure_rat (matrixCentralizer a)) (ω.map Int.cast *ᵥ countable_algebraicClosure_rat (matrixCentralizer v))).2
  rw [show countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ ω.map Int.cast *ᵥ countable_algebraicClosure_rat (matrixCentralizer v) = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, mulVec, dotProduct]] at hNumBound
  have hHeightBound : hPolar D (reindexRat ι y) (countable_algebraicClosure_rat (matrixCentralizer v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := pairForm_scaled_transport s₀ s₁ b y (countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (hNormLeR s₀)
    have p0 := domainPairMatrix_nonneg m (realMatrix ι *ᵥ countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1)))
    have t2 : hPolar D (reindexRat ι y) (realMatrix ι *ᵥ countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) (k i) (domainPairMatrix_nonneg hy _) n.cast_nonneg))
    rw [hvSpec, ratCast_smul, ← realMatrix_mulVec_cast, hPolar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast scale_le_level_bound _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (hNumBound.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left hHeightBound (by positivity)).trans_eq ?_)) (domainPairMatrix_nonneg m _)
  push_cast; ring
theorem center_configuration_holds (num : NumericalDomainBounds) (lieCenter : BoundedGeneratorAlgebraField) : CenterConfigurationExplicitStatement := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.chartData2.1
  obtain ⟨c₁, h1⟩ := exists_spread_gain_along_inclusion num lieCenter s₀ C.chartData2.2.2.2 n
  choose c hcBound6 hc using fun i => (centralizer_lift_height_bound s₀ (C.inv i).2.2.1).ex
  obtain ⟨c₂, l₂⟩ : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.transport2 D₀ y₀ t₀) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun c₂ : ℕ => ∀ i, c i ≤ c₂ := .intro (Finset.univ.sup c)
    (b := ⟨fun R s => Finset.sup_le fun i _ => (hcBound6 i).le R ⟨s.1.1, s.2.2 i⟩⟩) fun i => Finset.le_sup (Finset.mem_univ i)
  clear hcBound6
  refine ⟨c₁ + c₂ + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := transportModel s₀ s₁ b
  have h := realMatrix_mul_ad_eq_ad_mul (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have hConjCommute : ∀ i, realMatrix (t i) * realMatrix ι = realMatrix ι * realMatrix (t₀ i) := fun i => by rw [← ratMatrixToReal_mul, (E i).1, ratMatrixToReal_mul]
  have st : ∀ i j, s j * realMatrix (t i) = realMatrix (t₀ i) * s j := fun i j =>
    section_intertwine (p j) (S j) (hConjCommute i) (fun _ => slot_commute_rat (E i).2) fun _ => slot_commute_rat (C.inv i).2.2.1
  have fx : ∀ i v, reindexRat (t₀ i) v = v → reindexRat (t i) (reindexRat ι v) = reindexRat ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (hConjCommute i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, spreadGain_mono (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨baseVec, w₀, q⟩ := C.chartData2.2.1
    obtain ⟨ω, w, z⟩ := exists_centralizer_transport s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).hOrderAux, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (ad_intertwine2 (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : SquareMatrix D.n ℚ}, (∀ ω ∈ boundedIntegralGeneratorData D, ω * A = A * ω) → (∀ ω ∈ boundedIntegralGeneratorData D, ω * B = B * ω) → ∀ ω ∈ boundedIntegralGeneratorData D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := unique_of_compatible b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : harm D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ adLinear D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ adLinear D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (slotOf w).ad, (slotOf w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (unique_of_compatible b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.chartData2.2.2.2
  have hFxSpec := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (realMatrix (t i)) (realMatrix (t i)) := ⟨by rw [← ratMatrixToReal_mul, t2, realMatrix_one], fun x => by
      induction (mem_realSpan_top : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, hm, ratMatrixToReal_mul]
      | zero => simp [ad_zero]
      | add x z _ _ a b => rw [mulVec_add, ad_add, ad_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, ad_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.EquivariantBasisChanges D (t i) := ⟨scaleParameter.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.hermitianDomain2 (a := reindexRat ι y₀) ((congrArg (· ∈ D.X) hFxSpec).mpr m) (mem_periods_of_mem_domain m) ((component_eq_domain m).ge o)⟩
  refine ⟨io, t2, hFxSpec, ?_, ?_⟩
  · obtain ⟨P, p1, p2, hNdThird, hNdFourth⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := exists_orthogonal_projector_decomposition D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (span_mem_slot p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, hNdThird])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (hNormLeR s₁).ne'))).1
    have hPermExpansion := hOrderAux (S j')
    refine ⟨e j', mem_span_rational_commutant (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := hNdFourth (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨hWidthBound, hTwoMulDistLe, hTernaryWeights⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← hPermExpansion, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [killing_eq_trace_ad_mul, ← hWidthBound, ← (S j').hOrderAux, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at hTwoMulDistLe
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, hPermExpansion] at A
        exact (killing_eq_trace_ad_mul _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using hTwoMulDistLe))
      · rintro _ ⟨v, rfl⟩ hMem
        refine ⟨_, hTernaryWeights (reindexRat ι _) ⟨realMatrix ι *ᵥ v, ?_⟩ (fx i _ hMem), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (ad_intertwine2 (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').hOrderAux, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, mul_inv_cancel2 a1, mul_one]
  obtain ⟨t', cartanForm_map_one, hIsFormula, hRestSpec⟩ := hc i D ι X X b
  obtain rfl := unique_of_compatible b hIsFormula (E i).2 (cartanForm_map_one.trans (E i).1.symm)
  refine ⟨basisChange_mul (basisChange_mul a1 io) (basisChange_inv a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, mul_inv_cancel2 a1],
    denomBound_mono (denomBound_mul (denomBound_mul a2 hRestSpec) (denomBound_inv a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + c₂ := (l₂ i).trans le_add_self
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end PureShimura2.ModularFunctionBounds.GaloisTransferData
