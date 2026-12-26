/- Reading edition
Recovers homogeneous invariant numerators from lifted products and bounds denominators of
differential rows of word length at most three using a common lift.
-/

import P.SpecialPoints.D.DifferentialLiftsAndJacobianFormula

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.DifferentialLifts
open Matrix Finset Filter Topology PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents Is)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {T : AuxiliaryBounds} {o : TorsionExponents T D} {C : D.ThetaFamilyData} {m : T.termModel} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (hIgnore : hasSplitHeight μ o m ψ)
local notation "complexScalarMap" => algebraMap ℂ (DifferentialFieldModel.M μ)
include hm hIgnore

theorem valuation_condition_algebraic_iff (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) {u : T.R} (hMemGamma : u ∈ T.fixedPoints m.Γ) {j : ℕ} (du : T.extendedDegree j u) {U : μ.M} (hu : HasCompatibleGaloisLift μ (sectionEval o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.IsPullback2 (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ polynomialGrowthLiftSubring μ) :
    ∃ Φ ∈ T.fixedPoints m.Γ, T.extendedDegree j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, hGRest⟩ := h
  have coordForm : D.IsAutomorphicForm 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (isBoundedMeasurable2.exists_denomIso_of_mem_congruence k)
    have hGMemGamma : g ∈ m.Γ := (hm.level2 g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (discrete_value_height_bounds_holds T).2.1 g
    obtain ⟨π, p, -⟩ := hIgnore.pull g π₀ p₀
    obtain ⟨J, hj⟩ := HasCompatibleGaloisLift.ex μ (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn (ratMatrixToComplex (o.mat g)))
    have pl : ∀ {f a}, HasCompatibleGaloisLift μ f a → HasCompatibleGaloisLift μ (fun y => f (realMatrix (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (mat_equivariant_basis_change o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (eval_section_transform g du hy).symm.trans (by rw [hMemGamma g⁻¹ (inv_mem hGMemGamma)])
    have v := (pl hGRest y hy).2
    rw [map_mul, e, fx g hGMemGamma π p, mul_right_comm, (hGRest.mul (hj.pow _) y hy).2] at v
    have a1 : act2 γ y = realMatrix (o.mat g) *ᵥ y := by rw [hg]; exact (isBoundedMeasurable2.mulVec_castInt_eq γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = ratMatrixToComplex (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.coordForm 3 j G three_pos).1 coordForm
  obtain ⟨j', A, B, dA, hBSpec, q⟩ := (T.mem_const_range_iff _).1 ⟨f, rfl⟩
  by_cases hBEqZero : B = 0
  · exact ⟨0, fun _ _ => map_zero _, homogeneous_of_zero j, by rw [q, hBEqZero, map_zero, div_zero, zero_mul]⟩
  have hIotaBNeZero : T.ι B ≠ 0 := (map_ne_zero_iff _ iota_injective).2 hBEqZero
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ hIotaBNeZero
  obtain ⟨A', hA⟩ := HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (j := j') dA)
  obtain ⟨B', hB⟩ := HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (j := j') hBSpec)
  have fr := rescaleUnit hIgnore (j := j') dA hBSpec q' hA hB
  obtain ⟨r, hr⟩ := dual_apply_sum_mul_eval T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := pr_mem_domain2 o x
    obtain ⟨s, hs⟩ := exists_unit_sectionEval_pr_eq o x
    have v := (hGRest.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.mul6 hA _ hy).2, hs (homogeneous_mul2 du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * sectionEval o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (homogeneous_mul2 (hg i).1 (j' := j') hBSpec), sectionEval_mul, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ hIotaBNeZero ?_⟩
  · obtain ⟨β, b, e⟩ := hIgnore.level2 γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem exists_scaled_derivations (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (powAct : jacobianPowerRepresentation) {n : ℕ} (a : complementDigitSum m n) (c : matrixSubring2.FiniteCoords μ n) {x : T.X} (horizontalPoints : a.Support2 x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ polynomialGrowthLiftSubring μ, HasCompatibleGaloisLift μ (sectionEval o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (FinitenessStatement.chart_dim_eq_complexDimension K).symm)
  obtain ⟨t, -, ht⟩ := powAct T D o C m hm K a.hn
  choose Z hDataZ using fun i : Fin (K.N + 1) => HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (m.hOneLeZ2 (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have hIndexProp := ModPFrobenius.P.homogeneous_degree_of_index (m := m) a.I
  obtain ⟨J, hJSpec⟩ := HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o hIndexProp)
  have hZMem : ∀ i, Z i ∈ polynomialGrowthLiftSubring μ := fun i => ⟨_, sectionEval_mem_growth_class o (m.hOneLeZ2 _), hDataZ i⟩
  have hJMem : J ∈ polynomialGrowthLiftSubring μ := ⟨_, sectionEval_mem_growth_class o hIndexProp, hJSpec⟩
  have e : J = complexScalarMap t * differentialDeterminant Z ^ T.k := hJSpec.eq ((HasCompatibleGaloisLift.const t).mul ((HasCompatibleGaloisLift.local_constancy_of_analytic_ring hDataZ).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => horizontalPoints (by rw [z, zero_mul, map_zero])
  have hZSucc : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (rescaleUnit hIgnore (m.hOneLeZ2 (a.I (b.cast a.hn).succ)) (m.hOneLeZ2 (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 z0)]) (hDataZ b.succ) (hDataZ 0)).symm
  have hMulMem19 := mul_mem (hZMem 0) hJMem
  have t1 : ∀ b, PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [PowerOfTwoConstraints, pow_one, mul_comm, ← mul_assoc, ← hZSucc]; exact mul_mem (hZMem _) hJMem
  have t2 := fun x b => (t1 b).shiftDerivation (μ.ξ x) hMulMem19 (deriv_mem_growth_lifts hFinMod x)
  have hDetNeZero := (isUnit_det_of_left_inverse (derivation_coordinate_mul_eq_one c)).ne_zero
  have d1 : PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : differentialDeterminant Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [differentialDeterminant, derivationMatrix_det_factor (fun p => μ.ξ (K.Bᵀ p)) Z _ hZSucc, mul_inv_cancel_right₀ hDetNeZero]
    rw [hk, pow_succ] at e
    rw [PowerOfTwoConstraints, pow_one, e, ← mul_assoc (complexScalarMap t), ← mul_assoc (Z 0), mul_assoc _ (differentialDeterminant Z), w]
    exact mul_mem (mul_mem (hZMem 0) (mul_mem (constant_mem_growth_lifts t) (pow_mem (jacobian_det_mem_growth_lifts hFinMod hZMem) k))) (pow_mem (hZMem 0) _)
  have hDeltaConstraint : ∀ b p, PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (derivation_coordinate_mul_eq_one c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (PowerOfTwoConstraints.adjoin_eq_ev hMulMem19 (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have hRowConstraint : ∀ (w : List (Fin K.N)) b k, PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono hMulMem19 (by simp)
    | cons i w ih =>
      show PowerOfTwoConstraints _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact PowerOfTwoConstraints.sum2 fun p _ => ((hDeltaConstraint i p).mul (ih.shiftDerivation (μ.ξ _) hMulMem19 (deriv_mem_growth_lifts hFinMod _))).mono hMulMem19 (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, hMulMem19, HasCompatibleGaloisLift.mul6 (F := m.z (a.I 0)) (hDataZ 0) hJSpec, fun w b k l => (hRowConstraint w b k).mono hMulMem19
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm hIgnore

theorem assemble_differential_row_bounds (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (ge : PureShimura2.matrixSubring2.PrimeToPTorsionGeneration) (ta : SemisimpleTorsionApproximation) (powAct : jacobianPowerRepresentation) (hInvLeft3 : realizedFrameIdentities) (F : ℕ → ℕ) (inducedMap : MonotoneWithAckermannLowerBound F) : ShortRowPairingAndTransformRepresentations F := by
  have hMainClaim : forCompatibleChartFrames fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : isChartPlace L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ polynomialGrowthLiftSubring μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (killingMatrix2 D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (killingMatrix2 D.L μ.M)⁻¹ i j ∈ polynomialGrowthLiftSubring μ) ∧
      (∀ w b k, w.length ≤ 3 → PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) U n (c.row w b k)) ∧
      (∀ l (H : Transfer4.WeightedLieData s.N l) ν 𝒬, TaggedSlotIndex s H ν 𝒬 → ∃ τ, EquationsCompatible τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, PowerOfTwoConstraints (polynomialGrowthLiftSubring μ) U e z → ∃ f, ψ f = z ∧ Corresponds (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c scaleChain adjugateTracePairing hIgnore ⟨x, horizontalPoints⟩ hc hFlatRep
    obtain ⟨L, ε, h1, -⟩ := (discrete_value_height_bounds_holds T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L hIgnore hc hFlatRep horizontalPoints hL s E₀ adjugateTracePairing
    obtain ⟨U, hMulMem19, hU, hEntryBound22⟩ := exists_scaled_derivations hm hIgnore hFinMod powAct a c horizontalPoints fun b => (hc b).1
    have rowSchedule := pow_bound_le_counting_bound scaleChain.2.1.1.1 (a.hn.trans_le scaleChain.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, hMulMem19, ⟨rowSchedule.1.trans (inducedMap.le R), rowSchedule.2.trans (inducedMap.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, hEntryBound22,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh adjugateTracePairing T o m K μ ψ a c x L P 𝓔 hIgnore hFlatRep horizontalPoints hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (hInvLeft3 D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := killingMatrix2 D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact constant_mem_growth_lifts z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := homogeneous_mul2 (ModPFrobenius.P.homogeneous_degree_of_index (m := m) a.I) (m.hOneLeZ2 (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, hPhiSpec⟩ := valuation_condition_algebraic_iff hm hIgnore cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, z_mem_invariants _ γ k, m.hJMem5 _ γ k]) (extended_degree_pow d e) (hU.pow3 e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact automorphism_fixes_image hIgnore discrete_value_height_bounds_holds k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact hPhiSpec⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c scaleChain adjugateTracePairing hIgnore horizontalPoints hc hFlatRep w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c scaleChain adjugateTracePairing hIgnore horizontalPoints hc hFlatRep l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, hMulMem19, rowSchedule, re, hφ, hG, hκ, hEntryBound22, hτ, fin⟩ := hMainClaim T D o C m hm R s E₀ K μ ψ a c scaleChain adjugateTracePairing hIgnore horizontalPoints hc hFlatRep
  · refine fin _ ?_ _ rowSchedule.2 (PowerOfTwoConstraints.dot_product_mul_vec (fun k => hEntryBound22 w b k l) hκ fun k => hEntryBound22 w' b' k l')
    have := (PowerOfTwoConstraints.dot_product_mul_vec (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.jets w b) (y := ψ.comp L.subtype ∘ P.jets w' b')
      (fun i => .of_mem (hφ (P.jets w b i))) hG fun i => .of_mem (hφ (P.jets w' b' i))).mem_of_one
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, realized_jet_row_eq re, realized_jet_row_eq re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.toTaggedSlotIndex
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.jets (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (realized_jet_row_eq re _ _).symm
  refine (fin _ ?_ _ (by simpa using rowSchedule.1) (PowerOfTwoConstraints.hbStep hMulMem19 (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (PowerOfTwoConstraints.mul_supported (B := (of fun i => c.row (w i) (b i))ᵀ) (PowerOfTwoConstraints.mul_supported (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .of_mem (constant_mem_growth_lifts (E₀ i j))) fun i j => .of_mem (hκ i j))
      fun k i => hEntryBound22 (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (PowerOfTwoConstraints.hbStep (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (PowerOfTwoConstraints.mul_supported (B := (of fun i => ψ.comp L.subtype ∘ P.jets (w i) (b i))ᵀ)
    (fun i j => .of_mem (hG i j)) fun k i => .of_mem (hφ (P.jets (w i) (b i) k))) (τ Q) le_rfl e).mem_of_one
  show (hbStep _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), substPoly_mul (Int.castRingHom μ.M), ← hτ Q hQ, ← substPoly_mul, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end PureShimuraBounds2.C.DifferentialLifts
