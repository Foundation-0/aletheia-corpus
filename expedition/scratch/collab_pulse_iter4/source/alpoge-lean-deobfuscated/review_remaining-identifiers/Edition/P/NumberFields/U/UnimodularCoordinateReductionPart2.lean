/- Reading edition
Reuses the representation of right invertible integer maps by unimodular matrices, their
surjective reductions modulo q and frame transport, to establish the coordinate change
statement.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

private theorem exists_matrix_of_rightInvertible {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : IsRightInvertible φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hSingleExpansion : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hSingleExpansion]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem transformed_weight_eq_sum_mul {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : IsRowFormPullback φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [tripleForm, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem isFrame_of_mul {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (ResidueClosureWittVectors p)) (N : Matrix 𝒜 𝒜' (ResidueClosureWittVectors p)) (h : IsFrame2 (M * N)) : IsFrame2 M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IsFrame2 at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem map_int_cast_mul_eq_one2 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hMapMul := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hMapMul
  rw [← hMapMul, h]
  simp

private def zmodMulVecHom (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem intervalProjection_surjective (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (zmodMulVecHom q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, map_int_cast_mul_eq_one2 h, Matrix.one_mulVec]

private theorem intervalProjection_intCast (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    zmodMulVecHom q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [zmodMulVecHom, Matrix.mulVec, dotProduct]

private theorem intervalProjection_apply (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : zmodMulVecHom q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [zmodMulVecHom, Matrix.mulVec, dotProduct]

private theorem reduced_matrix_eq_mul {A : LocalExpansionData} (P : A.pairConsistencyIndicator) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.CoordPolynomial} {w' : σ → 𝒜' → A.CoordPolynomial} (h : IsRowFormPullback φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → ResidueClosureWittVectors P.1) := by
  ext α l'
  simp [Matrix.mul_apply, transformed_weight_eq_sum_mul h hL α l', map_sum]

theorem coordinate_change_holds : RepresentationTransportReduction := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hIncident, -, -, -, -, -, -, incidentLineFiber, hMove, hHomog, -, -, hExtensionStep,
    hOffDiag6, -, hDistBound24, -, -, -, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hReductionEquivariant : ∀ (g : finiteRenamingGroup) (x : A.M.F), A.reduceFiltration P (g • x) = g • A.reduceFiltration P x :=
    fun g x => LocalExpansionData.reduce_action P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (hDistBound24 _ Z E p' p hE hp')
    have h2 : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
      simpa using (LocalExpansionData.lipschitz_reduce P).dist_le_mul y' y
    linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) (S.point2 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFiltration P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.reduceFiltration P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [LocalExpansionData.reduce_smul, hc.spanningFamily.smul _ _ _ _ hE.1 hF, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFiltration P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.reduceFiltration P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.reduceFiltration P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.spanningFamily.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := dist_box_le_add_dist (A.reduceFiltration P y) (A.reduceFiltration P y') u v
    linarith [dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' hDataZ hoff hReduced14
    obtain ⟨L, R, hLeft14, hL⟩ := exists_matrix_of_rightInvertible hReduced14.1
    have hW := reduced_matrix_eq_mul P hReduced14 hL
    have hF' : IsFrameAtPrime P w' := by
      refine isFrame_of_mul _ (R.map (Int.cast : ℤ → ResidueClosureWittVectors P.1)) ?_
      rw [hW, Matrix.mul_assoc, map_int_cast_mul_eq_one2 hLeft14, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hRenamed => ?_⟩
    have hq : ∀ ω, zmodMulVecHom _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (map_mem2 φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [intervalProjection_intCast]
      ext β
      simp [map_mem2, hL]
    have h1 := hHomog _ Z' E' (p - p') (map_mem2 φ Z') (zmodMulVecHom _ L) hRenamed (intervalProjection_surjective _ hLeft14) hq
    have h2 := incidentLineFiber _ _ _ _ _ _ h1 (hOffDiag6 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hMove _ _ _ _ h2 (fun α => (hDataZ α).rename2 g) g⁻¹
    have hInvActionCancel : renameFamily2 g⁻¹ (renameFamily2 g Z) = Z := by
      rw [← hIncident, inv_mul_cancel]
      rfl
    rw [hInvActionCancel] at h3
    have h4 : dist (A.reduceFiltration P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => zmodMulVecHom _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact intervalProjection_apply _ L _ α
    have hRenameInvCancel : (fun α => PrimeCoordinates.rename2 g (PrimeCoordinates.rename2 g⁻¹
        (fun ω => zmodMulVecHom ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => zmodMulVecHom _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => zmodMulVecHom ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : PrimeCoordinates.Uniform2 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [intervalProjection_apply] using h1.1
    change dist (A.reduceFiltration P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.spanningFamily.pull E' L _ a hRenamed.1 hU hF, ← hΦ, ← hRenameInvCancel, ← hc.spanningFamily.hEquivariant _ _ a g h3.1 hF,
      hReductionEquivariant, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hDataZ ⟨E₀, hESpec⟩ hoff hReduced14 hs
    obtain ⟨L, R, hLeft14, hL⟩ := exists_matrix_of_rightInvertible hReduced14.1
    have hW := reduced_matrix_eq_mul P hReduced14 hL
    have hF' : IsFrameAtPrime P w' := isFrame_of_mul _ (L.map (Int.cast : ℤ → ResidueClosureWittVectors P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hRenamed => ?_⟩
    have hq : ∀ ω, zmodMulVecHom _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (map_mem2 φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [intervalProjection_intCast]
      ext β
      simp [map_mem2, hL]
    have h1 := hHomog _ Z E₀ p (map_mem2 φ Z) (zmodMulVecHom _ L) hESpec (intervalProjection_surjective _ hLeft14) hq
    have h2 := hMove _ _ _ _ h1 (fun β => (PrimeCoordinates.Loc.stack hDataZ).comp fun v => φ v β) g
    have h3 := incidentLineFiber _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => zmodMulVecHom _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact intervalProjection_apply _ L _ α
    have hU : PrimeCoordinates.Uniform2 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [intervalProjection_apply] using h1.1
    have hMovedDist : dist (A.reduceFiltration P (g • y))
        (S.ξ P.1 (fun α => PrimeCoordinates.rename2 g fun ω => zmodMulVecHom _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.spanningFamily.hEquivariant _ _ a g h1.1 hF', hΦ, hc.spanningFamily.pull E₀ L _ a hESpec.1 hU hF', ← hW, hReductionEquivariant,
        _root_.dist_smul]
      exact hR E₀ hESpec
    have hModEstimate := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hRenamed.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hRenamed.2
    have hLogPrimePowLe : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.logP2 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(PrimeCoordinates.H fun ω =>
        PrimeCoordinates.rename2 g (fun ω => zmodMulVecHom _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.logP2)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hExtensionStep _ Z' _ E' (p + p') p'' h3 hRenamed hs α
      have hSumMulLe := mul_le_mul_of_nonneg_left hLogPrimePowLe (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hWeightedSumLe := hModEstimate.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.reduceFiltration P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hMovedDist hWeightedSumLe
      _ = _ := by
        rw [IntervalDimensionModel.entropyErrorBound]
        ring

end ArithmeticCore.NumberFields.SlopeEstimates
