/- Reading edition
Shows vanishing of vectors killed by all weight minus one exponential coordinates,
adaptedness at the zero translation, and elementary power bounds used to control height
exponents of conjugating data.
-/

import P.PureShimura.F.FrameImageCharacterization
import P.PureShimura.B.BoundedAlgebraicArithmeticAndJets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.GradientModel
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.L PureShimura2.TangentSymplecticCorrespondence.Q Filter Topology
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Lie (isAutomorphismMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : TaggedSlotIndex} {E : Frame2 s D} {q c : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ} {Z a z : Vec2 s.s.N ℂ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l}
  {U : RationalSubspace D.n} {t : Vec2 D.n ℤ} {N M : ℕ} {θ : SquareMatrix D.n ℚ} {K : IntermediateField ℚ ℂ} {g : normProduct.GlobalChartModel C s.s K N} {ξ : g.R →+* ℂ}
open W (IsBoundedAlgebraic)
open AuxiliaryHypothesis (uniformGaloisWitnessDegree_mono add_bound2 bounded_alg_neg bounded_alg_of_bounded_int)

theorem mem_of_fixes (ch : PureShimura2.N.BoundedFrobeniusPrime) (p : productCoeff s E 0 y) (e : E *ᵥ permutationTags y = scaledGradingVec s)
    (h : ∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) : a = 0 := by
  have G := hRelation3 s
  have h : ∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → adjointProjector s.H s.μ ℂ *ᵥ ex s.H Z *ᵥ a = 0 := fun Z l => funext fun i => by
    rw [adjointProjector, mulVec_diagonal]; split_ifs with b <;> simp [h Z l i, *]
  have lo : ∀ v, ActiveKeysBounded s.H s.μ ⊤ (adjointProjector s.H s.μ ℂ *ᵥ v) := fun v => supported_of_projector_mulVec (by rw [mulVec_mulVec, SubmoduleModel]) fun _ _ => trivial
  have pm : ∀ v : Vec2 s.s.N ℂ, IsIrreducibleClosed s.H {w | w ⬝ᵥ s.μ ≤ -1} v → adjointProjector s.H s.μ ℂ *ᵥ v = v := fun v b => projector_mulVec_of_supported (Λ := ⊤) fun i e =>
    ⟨le_antisymm (b i e) (abs_le.1 (G.w i)).1, trivial⟩
  have du : ∀ u, (∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ u = 0) → ad s.H.L ℂ u * adjointProjector s.H s.μ ℂ = 0 ∧
      adjointProjector s.H (-s.μ) ℂ * ad s.H.L ℂ u = 0 := fun u b => by
    have c : ad s.H.L ℂ u * adjointProjector s.H s.μ ℂ = 0 := Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ad_mul_vec_antisymm, b _ (lo _), neg_zero, zero_mulVec]
    exact ⟨c, transpose_eq_zero.1 (((isUnit_iff_isUnit_det _).2 G.k).mul_left_eq_zero.1 (by
      rw [transpose_mul, mul_assoc, adjointProjector_transpose_killing, ← mul_assoc, ad_transpose_killing, neg_mul, mul_assoc, c, mul_zero, neg_zero]))⟩
  have hDifferenceEq : weightDiagonal2 s.H s.μ ℂ = adjointProjector s.H (-s.μ) ℂ - adjointProjector s.H s.μ ℂ := by
    rw [weightDiagonal2, adjointProjector, adjointProjector, diagonal_sub]
    refine congrArg _ (funext fun i => ?_)
    have := abs_le.1 (G.w i)
    rcases (by omega : s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1) with b | b | b <;> simp [b]
  have h0 := h 0 fun _ b => (b rfl).elim
  rw [exp_zero2, one_mulVec] at h0
  have h1 : ∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → adjointProjector s.H s.μ ℂ *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 ∧ ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => by
    have b := h Z l
    have b' := h _ (activeKeys_neg2 l)
    rw [← pm _ ((TaggedIndex.lo l).modularAction ((TaggedIndex.lo l).modularAction (T := {w | w ⬝ᵥ s.μ ≤ 1}) (U := {w | w ⬝ᵥ s.μ ≤ 0}) (x := a) (fun i _ => (abs_le.1 (G.w i)).2)
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 1) => (add_dotProduct u v s.μ).trans_le (by omega))
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 0) => (add_dotProduct u v s.μ).trans_le (by omega))]
    simp only [ex, ad_neg, neg_sq, add_mulVec, mulVec_add, one_mulVec, h0, neg_mulVec, mulVec_neg, smul_mulVec, mulVec_smul,
      Ring.inverse_eq_inv'] at b b'
    rw [pow_two, ← mulVec_mulVec] at b b'
    exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • (b - b'), by linear_combination (norm := module) b + b'⟩
  have h2 : ∀ Z', ActiveKeysBounded s.H s.μ ⊤ Z' → ∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z' *ᵥ a = 0 := fun Z' l' Z l => by
    have b := (h1 _ (activeKeysBounded_add l l')).2
    rw [ad_add, add_mulVec, add_mulVec, mulVec_add, mulVec_add, (h1 Z l).2, (h1 Z' l').2, L.base_scale_input Z' Z, G.exists_fourth_roots l' l, ad_zero, zero_mulVec] at b
    linear_combination (norm := module) (2 : ℂ)⁻¹ • b
  have h3 : adjointProjector s.H (-s.μ) ℂ *ᵥ a = 0 := G.traceOrthogonal fun v => by
    obtain ⟨b, b'⟩ := du _ (h2 _ (lo v))
    have := killing_eq_trace_ad_mul (L := s.H.L) (ad s.H.L ℂ (adjointProjector s.H s.μ ℂ *ᵥ v) *ᵥ a) G.h
    rw [G.ad_gradingElement, hDifferenceEq, mul_sub, b, sub_zero, trace_mul_comm, b', trace_zero, ad_mul_vec_antisymm, neg_dotProduct, killing_ad_mulVec_left, neg_neg, ad_mul_vec_antisymm, G.ad_gradingElement, hDifferenceEq,
      sub_mulVec, h0, sub_zero, mulVec_neg, dotProduct_neg, neg_eq_zero, killing_symm, mulVec_mulVec, ← adjointProjector_transpose_killing, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, SubmoduleModel] at this
    rwa [killing_symm]
  have a0 : IsIrreducibleClosed s.H {w | w ⬝ᵥ s.μ = 0} a := fun i b => by
    have := congrFun (show weightDiagonal2 s.H s.μ ℂ *ᵥ a = 0 by rw [hDifferenceEq, sub_mulVec, h0, h3, sub_zero]) i
    simpa [weightDiagonal2, mulVec_diagonal, b] using this
  have h4 : ∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => (pm _ ((TaggedIndex.lo l).modularAction a0
    fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ = 0) => (add_dotProduct u v s.μ).trans_le (by omega))).symm.trans (h1 Z l).1
  obtain ⟨S, u⟩ := (productCoeff_zero_iff2.1 p).2.1
  refine (u.e_mul_s_mul a).symm.trans ((u.ker _).2 fun x m => ?_)
  obtain ⟨l, b⟩ := chart2 ch p e m
  generalize E *ᵥ D.co y x = Z at l b
  have b := supported_of_projector_mulVec (Λ := ⊤) (upper_iff_projection_fixed.1 (productCoeff_zero_iff2.1 (productCoeff_exp_neg_mul_iff.2 b)).2.2) fun _ _ => trivial
  have b : ad s.H.L ℂ a *ᵥ (scaledGradingVec s - (ex s.H (-Z) * E) *ᵥ permutationTags x) = 0 := by
    rw [← projector_mulVec_of_supported (μ := -s.μ) (Λ := ⊤) fun i e => ⟨a0.ad.modularAction (U := {w | w ⬝ᵥ (-s.μ) = -1}) (T := {w | w ⬝ᵥ (-s.μ) = -1}) (fun i e => (b i e).1)
      (fun u (b : _ = _) v (c : _ = _) => show _ = _ by rw [add_dotProduct, c, dotProduct_neg, b]; rfl) i e, trivial⟩, mulVec_mulVec,
      (du a h4).2, zero_mulVec]
  rw [mulVec_sub, scaledGradingVec, mulVec_smul, ad_mul_vec_antisymm, G.ad_gradingElement, hDifferenceEq, sub_mulVec, h0, h3, sub_zero, neg_zero, smul_zero, zero_sub, neg_eq_zero,
    ← mulVec_mulVec, ← show ex s.H (-Z) *ᵥ a = a by simp [ex, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h4 _ (activeKeys_neg2 l)],
    ← harm.monoElt (G.exp_isLatticeAutomorphism (activeKeys_neg2 l)).1.2, (mulVec_injective_of_isUnit (G.exp_isLatticeAutomorphism (activeKeys_neg2 l)).1.1).eq_iff' (mulVec_zero _)] at b
  rw [Datum2.complexAdjoint, u.as, ad_mul_vec_antisymm, b, neg_zero, mulVec_zero]
theorem adapted_at_zero_translation (p : productCoeff s E 0 y) : IsAdaptedChartData s ⊤ 0 y ⊤ E := by
  have z : matrixCentralizer (0 : Vec2 D.n ℤ) = 0 := funext fun _ => Int.cast_zero
  obtain ⟨S, u⟩ := (productCoeff_zero_iff2.1 p).2.1
  refine ⟨⟨⟨p.1, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩, trivial, fun _ _ => by rw [z, ad_zero, zero_mulVec], fun a _ h b _ => h b trivial, 0,
    trivial, fun _ _ => trivial⟩, p, Set.ext fun v => ⟨fun _ _ _ => trivial, fun _ => ⟨_, ⟨by
      rw [show (fun i => ((0 : Vec2 D.n ℤ) i : ℂ)) = 0 from funext fun _ => Int.cast_zero, ad_zero, zero_mulVec], fun x _ => ?_⟩, u.e_mul_s_mul v⟩⟩⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ _)]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, L.mem_realSpan_top, funext fun j => by
    simp only [permutationTags, Pi.single_apply]; split_ifs <;> simp⟩)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
theorem le_pow_of_le_pow_of_le2 (u : a ≤ X ^ i) (l : i ≤ j) : a ≤ X ^ j := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem add_le_pow_succ_add2 (u : a ≤ X ^ i) (v : b ≤ X ^ j) : a + b ≤ X ^ (i + j + 1) := by
  have := le_pow_of_le_pow_of_le2 h u (Nat.le_add_right i j)
  have := le_pow_of_le_pow_of_le2 h v (Nat.le_add_left j i)
  rw [pow_succ]; nlinarith [pow_pos (show 0 < X by linarith) (i + j)]
omit h in
theorem pow_mem_of_mem2 (a0 : 0 ≤ a) (u : a ≤ X ^ i) : a ^ j ≤ X ^ (i * j) := pow_mul X i j ▸ pow_le_pow_left₀ a0 u j
end
theorem exists_pos_pow_bound (c₁ c₂ c₃ : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => le_pow_of_le_pow_of_le2 h (pow_mem_of_mem2 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (add_le_pow_succ_add2 h (u.trans_eq (pow_one X).symm) (add_le_pow_succ_add2 h (add_le_pow_succ_add2 h (v.trans_eq (pow_one X).symm) w) (pow_mem_of_mem2 (by positivity)
      (add_le_pow_succ_add2 h (add_le_pow_succ_add2 h (v.trans_eq (pow_one X).symm) (add_le_pow_succ_add2 h (add_le_pow_succ_add2 h (pow_mem_of_mem2 n.cast_nonneg w) (pow_mem_of_mem2 n.cast_nonneg w)) (pow_mem_of_mem2 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem exists_weightTriangular_series_denominator_bound {S : Scheme2} (joint_consequence_of_inputs : GeometricPointStabilizers.DoubleCoverWithSmallBoundary S) (uniform_bound_of_inputs : GeometricPointStabilizers.uniformRestrictedStabilizerBound) (hSupport32 : ChartFillsSpecialLocus) (hEightBlockHom : AlgebraicSeriesCoeffHeightBound) (fl : ConjugatePairSeriesRelation) (embedding6 : LiftCoeffHeightBound) (cr : SubdataAndModularForms.hasBoundedRepresentationData D)
    (g : normProduct.GlobalChartModel (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : ∃ c₂ : ℕ, ∀ ξ y (E : Frame2 s D) k η U t Λ
    (q c : SquareMatrix s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.On2 ξ y E → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → IsAdaptedChartData s U t y Λ (q * E) → D.PrimePowerOrbitLocalSpec U B → isAutomorphismMatrix s.H.L q → isWeightTriangular s.H s.μ q →
    IsBoundedIsogeny D D n θ → translateWitt θ y = y → E * ratMatrixToComplex θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : Vec2 s.s.N (MvPowerSeries (Fin (negOneWeightCard s Λ)) ℂ), ActiveKeysBounded s.H s.μ ⊤ W ∧ ActiveKeysBounded s.H s.μ ⊤ W' ∧ ActiveKeysBounded s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      isWeightTriangular s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ isWeightTriangular s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 (X ^ c₂) ((W i).coeff ν) ∧ HasBoundedDenominator2 (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, joint_consequence_of_inputs⟩ := joint_consequence_of_inputs D cr
  obtain ⟨c₂, uniform_bound_of_inputs⟩ := uniform_bound_of_inputs D cr
  obtain ⟨c₄, c0, nu⟩ := exists_pos_pow_bound c₁ c₂ c₃
  choose ce hEightBlockHom using fun d => hEightBlockHom d 3
  choose powAct embedding6 using fun d => embedding6 D _ s K N g d 3 fd
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * powAct d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de cartanForm_map_one complement_mul_add hk f e x1 hXAux hXBound => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on cartanForm_map_one complement_mul_add hk f e
  obtain ⟨hWidthBound, periodVector3, -⟩ := hSupport32 D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := theta_ne_zero_and_coord_ratio on
  have hNonneg41 := ho.1
  have hK6 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hTwoLeX2 : 2 ≤ X := by linarith
  have hXLePow : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n hTwoLeX2 (add_nonneg hK6 hNonneg41) x1 hXAux hXBound
  have p := hk.1
  have joint_consequence_of_inputs := joint_consequence_of_inputs y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← periodVector3] at joint_consequence_of_inputs
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 ((X ^ c₄) ^ (ce (negOneWeightCard s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (negOneWeightCard s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, hPSpec, hPAux, hPConclusion⟩ := joint_consequence_of_inputs (fun i => .X (J (finSuccEquiv _ i))) hi ho (compatible_of_admissible A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (admissible_mul_inv hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := absoluteHeight_iff.1 hk; ⟨A, B, a, b⟩⟩ (uniform_bound_of_inputs y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := hPConclusion _ (hWidthBound ⟨_, activeKeys_smul l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, Formula (d := negOneWeightCard s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine uniformGaloisWitnessDegree_mono (hEightBlockHom _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (hTwoLeX2.trans hXLePow) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans hPSpec).trans nu)
      (fun μ => ?_) (fun i => uniformGaloisWitnessDegree_mono ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact PureShimura2.W.CramerKernelSpan.mono (hPAux μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (negOneWeightCard s Λ) + 1)) ^ powAct (negOneWeightCard s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * powAct d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * powAct d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have embedding6 := fun ψ W => embedding6 (negOneWeightCard s Λ) _ ξ ψ W ((hTwoLeX2.trans hXLePow).trans (le_self_pow₀ (by linarith) (ce (negOneWeightCard s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨uniformGaloisWitnessDegree_mono (embedding6 _ _ m (fun j => key (.inl j)) i ν d) b,
    uniformGaloisWitnessDegree_mono (embedding6 _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem huSpec3 {A : Type} [CommRing A] (G : TaggedIndex s.H s.μ A) {k : SquareMatrix s.s.N A} {Z Z' : Vec2 s.s.N A} (a : isLatticeAutomorphism s.H ⊤ k) (l : ActiveKeysBounded s.H s.μ ⊤ Z)
    (l' : ActiveKeysBounded s.H s.μ ⊤ Z') (f : isWeightTriangular s.H s.μ (ex s.H (-Z) * k)) (f' : isWeightTriangular s.H s.μ (ex s.H (-Z') * k)) : Z = Z' := by
  have n : ∀ {Z : Vec2 s.s.N A}, ActiveKeysBounded s.H s.μ ⊤ Z → ActiveKeysBounded s.H s.μ ⊤ (-Z) := fun l i e => l i (neg_ne_zero.1 e)
  have b : ActiveKeysBounded s.H s.μ ⊤ (-Z + Z') := IsIrreducibleClosed.add (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : FiniteGrowthAlgebra.AuxVar2 s.l)}) (n l) l'
  have := G.projector_mulVec_mulVec_h_eq_zero (weightLowerTriangular_of_mul_right (k := ex s.H (-Z + Z')) f' (bounded_det2 (bounded_mul4 (G.exp_isLatticeAutomorphism (n l')) a)).isRegular (by
    rwa [← mul_assoc, ← G.ex_add b (n l'), add_neg_cancel_right]))
  rwa [G.exp_mulVec_gradingElement b, mulVec_add, G.projector_mulVec_h_eq_zero, projector_mulVec_of_supported b, zero_add, neg_add_eq_zero] at this

theorem affineHeight2 (ch : PureShimura2.N.BoundedFrobeniusPrime) : BoundedFieldExtensionReduction := by
  intro S joint_consequence_of_inputs uniform_bound_of_inputs ta _ hSupport32 hGInput gt hEightBlockHom fl embedding6 li D G _ cr
  have hGSpec := G.local_spec_transfer.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ co using fun g => exists_weightTriangular_series_denominator_bound (s := G.toTaggedSlotIndex) joint_consequence_of_inputs uniform_bound_of_inputs hSupport32 hEightBlockHom fl embedding6 cr g hGSpec.fin.2.1 c₁
  obtain ⟨c₃, hImageUpperBound⟩ := (hGSpec.fin.1.image c₂).bddAbove
  obtain ⟨c₄, li⟩ := li G.toTaggedSlotIndex fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := hGSpec.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := exists_iterated_contraction (productCoeff_zero_of_on (s := G.toTaggedSlotIndex) on)
    have a := (hRelation3 _).neg2.exp_isLatticeAutomorphism l
    exact mem_of_fixes ch (frame_mul_automorphism (productCoeff_zero_of_on on) (nonsing_inv a).1 (inv10 f (bounded_det2 a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (bounded_det2 a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := productCoeff_zero_of_on (s := G.toTaggedSlotIndex) on
  obtain ⟨q, cartanForm_map_one, complement_mul_add, Λ, A⟩ := hGInput D _ E y p U t ge
  have cartanForm_map_one := isLatticeAutomorphism_of_mem_group cartanForm_map_one
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (ad_mulVec_centralizer_eq_zero ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := exceptionRateNNReal T p (ad_mulVec_centralizer_eq_zero ge)
  have hNonneg41 := ho.1
  have hK6 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, hWidthBound, -, hZSpec, periodVector3, hZAux, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de cartanForm_map_one.1 complement_mul_add T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, hYSpec, v3, y2, f2, hYBound, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (adapted_at_zero_translation (frame_mul_automorphism p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have hTwoLeX2 : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 hTwoLeX2 ⊢
  have b := le_pow_of_le_pow_of_le2 hTwoLeX2 le_rfl ((hImageUpperBound ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have hLeSuccPow := hTwoLeX2.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : Vec2 G.s.N (MvPowerSeries (Fin d) ℂ)}, isAutomorphismMatrix G.H.L q → isWeightTriangular G.H G.μ q → ActiveKeysBounded G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → isWeightTriangular G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (hRelation3 G.toTaggedSlotIndex).map (MvPowerSeries.C (σ := Fin d))
    have f := isWeightTriangular_map f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.map_ex, G'.map_ex, show _ ∘ W = 0 from funext w, exp_zero2, mul_one] at f
    exact congrFun (huSpec3 (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (hRelation3 _) (preserving_top_of_ad a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, exp_zero2, one_mul])) i⟩
  have G' := (hRelation3 G.toTaggedSlotIndex).map (MvPowerSeries.C (σ := Fin (negOneWeightCard G.toTaggedSlotIndex ⊤)))
  obtain rfl := huSpec3 G' (bounded_mul4 (map_ringHom2 (preserving_top_of_ad c1) _) (G'.exp_isLatticeAutomorphism v1)) hYSpec v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ hYBound)
  obtain ⟨L, l1, hLSpec⟩ := (li _ Λ q W Z hLeSuccPow cartanForm_map_one.1 hWidthBound hZSpec (c0 cartanForm_map_one.1 complement_mul_add hZSpec periodVector3 f1) hZAux f1 fun i ν d => uniformGaloisWitnessDegree_mono (h1 i ν d).1 b).1
  have hTopConclusion := (li _ ⊤ c V Y hLeSuccPow c1 v1 hYSpec (c0 c1 c2 hYSpec v3 f2) y2 f2 fun i ν d => uniformGaloisWitnessDegree_mono (h2 i ν d).1 b).2 rfl
    fun i ν d => uniformGaloisWitnessDegree_mono (h2 i ν d).2 b
  rw [← pow_mul] at hTopConclusion l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => uniformGaloisWitnessDegree_mono (l1 i j) (le_pow_of_le_pow_of_le2 hTwoLeX2 le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [mem_span_iff2 gt A cartanForm_map_one.1, hc, hLSpec]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine uniformGaloisWitnessDegree_mono (sub_eq_add_neg (c i j) _ ▸ add_bound2 (B' := 0) (hTopConclusion i j) (bounded_alg_neg (bounded_alg_of_bounded_int ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ add_le_pow_succ_add2 hTwoLeX2 le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]

end PureShimura2.TangentSymplecticCorrespondence.GradientModel
