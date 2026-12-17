/- Reading edition
Combines Gram determinant bounds, perturbation bounds, projective embedding data,
coordinate transfer and a vanishing criterion into a single assembled framework statement.
-/

import P.PureShimura.U.UniformBasisDegreeTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations.H
export PureShimura2.FurtherProperties (IsBoundedAlgebraic HasBoundedRepresentative siegelKernelSpanBound IntegralBoundedRelation Condition BoundedSeminormKernelGenerators boundedCoordinateWitness thetaHeightFromCommutingMatrices LinearDescentOfTrivialTorsionFiber ComplexStructureAlgebraicBound JointCoefficientBound TransformationBound IntegralBasisChange BoxColumnHeightBound denominatorBound ThetaSpanInductionStep uniformDegreeBoundStatement StructuralData boundedProjectiveInversePolynomials thetaRatioHeightBound existsGradedFamily boundedHeightBasis)
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
open W (IntegralBoundedRelation BoundedSeminormKernelGenerators)
open Siegel2 (siegelProof thetaConstantAtLevel)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {κ κ' : Type} {β β' : ℝ}
set_option maxHeartbeats 800000 in
theorem tripleUltrafilter (routing_lower_bound : Siegel2.GramDeterminantBounds) (overflow_le_bucket_capacity : F.SpecialLieStructure) (mu : FrobeniusChoiceStatement) (up : CongruenceLiftOfLevel) (hBoundedPoly : BoundedPolynomialForIntegrality) (fg : ProjectiveEmbeddingFromForms) (hDim10 : coordinateDependenceTransfer) (growthBound_scale : boundedPointVanishingCriterion) (bounded_projective_inverse_polynomials : boundedProjectiveInversePolynomials) (re : BoundedSeminormKernelGenerators) :
    ThetaSpanInductionStep := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, rho_inv_mul_rho, hBoundedPoly⟩ := mu g, hBoundedPoly g
  refine ⟨_, Nat.mul_pos m1 rho_inv_mul_rho, fun M M0 d q p b c₁ _ hCOneCond D₀ y₀ t₀ C n => ?_⟩
  choose bound18 re using re
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => bound18 e).bddAbove
  obtain ⟨⟨hUpperAux, up⟩, c₂, hDim10⟩ := up n g q, hDim10 D₀ C.chartData2.1 n
  obtain ⟨⟨cs, _, -, growthBound_scale⟩, cc, _, -, bounded_projective_inverse_polynomials⟩ := growthBound_scale D₀ y₀ t₀ C n, bounded_projective_inverse_polynomials 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : encodedChartWitness fun W => W * (W + 6 * M ^ 2) ^ hUpperAux := by pb
  obtain ⟨a₂, p2⟩ : encodedChartWitness fun W => W ^ c₂ * W ^ a₁ * p ^ n := by pb
  obtain ⟨a₃, hAThreeBound⟩ : encodedChartWitness fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs := by pb
  obtain ⟨a₄, hAFourBound⟩ : encodedChartWitness fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁ := by pb
  obtain ⟨a₅, hAFiveBound⟩ : encodedChartWitness fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc) := by pb
  obtain ⟨a₆, hASixBound⟩ : encodedChartWitness fun W => (W ^ a₂ + W + Fintype.card (Siegel2.LayeredIndex g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n := by pb
  beta_reduce at p1 p2 hAThreeBound hAFourBound hAFiveBound hASixBound
  refine ⟨a₆, (), trivial, fun D ι B t s hn hSCond E r τ 𝒥 Γ k hKCond hKAux L fr bs => ?_⟩
  obtain ⟨hThetaInput, hThetaAux⟩ := hBoundedPoly M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s hKCond hKAux
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s hSCond.2.2.2.2.1 hKCond rfl (6 * M ^ 2) (by positivity)
  have hThetaCoeffSpace : ∀ i, coefficientSpace D (Γ ⊓ Γ₁) 1 (p * 1) (totalVariationDistance D τ M b 𝒥 · i) := fun i => mem_coefficientSpace_iff2.2 ⟨by
      have := hThetaInput 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := hKCond.lieCenter
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := proportional_act_of_mem_stable routing_lower_bound st _ (sg y (mem_fixedSet_one_iff.2 m)).1
    have := hKAux.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (mem_fixedSet_one_iff.2 m)
    rw [totalVariationDistance, totalVariationDistance, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, hCOneCond δ σ _ (sg y (mem_fixedSet_one_iff.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold TransformationBound at fr
  unfold IntegralBasisChange at bs ⊢
  generalize totalVariationDistance D τ M b 𝒥 = θ at hThetaAux hThetaCoeffSpace fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have hPowDiv2 : 2 ≤ W := by omega
  have L₂ : GradingRep D (Γ ⊓ Γ₁) (W ^ a₁) := (subgroupIndex_inf_mul L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W hPowDiv2))⟩
  have ir := exists_torsion_mul_eval_ne_zero overflow_le_bucket_capacity D
  have en := dimension_le.trans hn
  have hThetaBound : ∀ T y, SubFamily D T y → HasBoundedRepresentative ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at this
    exact projectiveAlgBound_mono_coords this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, SubFamily D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (hThetaBound T y x).1))
  have fin : ∀ {m} (φ : Vec2 D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, IsBoundedAlgebraic β (l * θ y i)) → ∀ j,
      IsBoundedAlgebraic (((W ^ a₂ + W + Fintype.card (Siegel2.LayeredIndex g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, reindexRat 1 y = y → SubFamily D T y →
      HasBoundedRepresentative ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, hLCond, l1⟩ := hThetaBound T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (Siegel2.LayeredIndex g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (hASixBound V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k hLCond, fun o => FurtherProperties.P.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [FurtherProperties.P.mono (mul_pow l _ k ▸ FurtherProperties.P.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have hFamilyAux := @weight_zero_const D _ ir L₂.1 (weightSpace_finite_and_finrank_le L₂.1 fun j f => hDim10 D ι B _ _ 0 j f s hn hSCond L₂).1
    rw [z]
    by_cases v : ∃ T y, SubFamily D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => mem_coefficientSpace_iff2.2 ⟨one_mem (relMatrix D), by simp⟩, fun f h =>
        (hFamilyAux (coefficientSpace_of_le h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := hFamilyAux (z ▸ eval_weightedHomogeneous_mem hThetaCoeffSpace (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => mem_coefficientSpace_iff2.2 ⟨(relMatrix D).algebraMap_mem c, by simp⟩, fun f h =>
      (hFamilyAux (coefficientSpace_of_le h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact FurtherProperties.P.mono (FurtherProperties.P.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have hWBound := hAThreeBound W hPowDiv2
  have hMulPowLeWAFour : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (hAFourBound W hPowDiv2)
  have hPowLeWAFour := fun x v => (one_mul _).ge.trans (hMulPowLeWAFour 1 x (by omega) v)
  have hIndependentFamilyBound : ∀ j m (f : Fin m → Vec2 D.n ℝ → ℂ), (∀ i, coefficientSpace D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ domainComplexDimension D := fun j m f u v => (hDim10 D ι B _ _ _ m f s hn hSCond L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (domainComplexDimension D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W hPowDiv2)))
  obtain ⟨m, φ, w, v, hPhiSpec, hWSpec, hVSpec, ⟨yWitness, y₁, hYOne, y2⟩, hZAux⟩ := bounded_projective_inverse_polynomials D ι B t s hn hSCond E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact FurtherProperties.P.mono FurtherProperties.P.one2 (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, rho_inv_mul_rho, hPhiAtY⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (hPowLeWAFour _ (by omega))), rho_inv_mul_rho, fun y e x => ⟨n0 _ y x, projectiveAlgBound_mono_coords (hPhiAtY _ y e x)
        (by norm_cast; exact hPowLeWAFour _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (congruence_preserves_subfamily (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => FurtherProperties.P.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact hMulPowLeWAFour _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ FurtherProperties.P.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (IsBoundedAlgebraic _) (show (σ * (D.idx5 (domainActionMatrix D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.idx5 (domainActionMatrix D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (FurtherProperties.P.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear bounded_projective_inverse_polynomials fr bs hCOneCond mu hBoundedPoly up u hThetaInput hKAux hKCond hDim10 hMulPowLeWAFour p1 p2 hAThreeBound hAFourBound routing_lower_bound L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ hThetaCoeffSpace i) fun j f h => hThetaAux _ 1 j f ⟨le_rfl, by simp⟩ (mem_coefficientSpace_iff2.2 h)
  have c1 : bound18 (domainComplexDimension D) ≤ cr := hr ⟨⟨domainComplexDimension D, by omega⟩, rfl⟩
  choose e e0 _ e1 using fun j => by
    have hOptionCoeffSpace : ∀ o : Option (Siegel2.LayeredIndex g M), coefficientSpace D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [coefficientSpace_of_le (hWSpec.1 j) inf_le_left, hThetaCoeffSpace i]
    exact re (domainComplexDimension D) _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) k.succ_pos (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (eval_weightedHomogeneous_mem hOptionCoeffSpace u).1.1 (eval_weightedHomogeneous_mem hOptionCoeffSpace u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => hIndependentFamilyBound i _ _ fun a => eval_weightedHomogeneous_mem hOptionCoeffSpace (u a),
      {y | (∃ l, HasCompatibleGaloisLift D (W ^ a₃) (t 0) l ∧ reindexRat l y = y) ∧ SubFamily D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, hMulLeftLe⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, hRhoCond, r1⟩ := hZAux l y a1 a2 a3 hMulLeftLe,
          projectiveAlgBound_mono_coords (hThetaBound _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact hPowLeWAFour _ (by omega)) (hThetaBound _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (hAFiveBound W hPowDiv2)
        refine ⟨_, mul_ne_zero hRhoCond (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert FurtherProperties.P.mono (FurtherProperties.P.mul (FurtherProperties.P.pow (r1 (i₀ y)) (k + 1)) (FurtherProperties.P.mul (FurtherProperties.P.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert FurtherProperties.P.mono (FurtherProperties.P.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ yWitness.1.1 (eval_weightedHomogeneous_mem hOptionCoeffSpace u).1.1 (growthBound_scale D ι B t s hn hSCond E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hWBound))
        ⟨asympMonotone_mul yWitness.1 (eval_weightedHomogeneous_mem hOptionCoeffSpace u).1, fun γ a x y c => (congrArg₂ (· * ·) (yWitness.2 γ a.1 x y c) ((eval_weightedHomogeneous_mem hOptionCoeffSpace u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun hMulLeftLe => h y ⟨⟨l, a1, a2⟩, a3, hMulLeftLe⟩))).resolve_left fun x => y2 (x y₁ hYOne)⟩ g1 (g2 Γ B _ _ L (hWSpec.1 j))
  refine ⟨m, (hIndependentFamilyBound _ _ _ (fun j => coefficientSpace_of_le (hWSpec.1 j) inf_le_left) hPhiSpec).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (hASixBound W hPowDiv2)),
    fun y j => e j * φ y j, ⟨fun j => coefficientSpace_smul (hWSpec.1 j) _, fun f h => (hWSpec.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => FurtherProperties.P.mono ((e1 j).2 y c l β h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)

end PureShimura2.ModularFunctionBounds.GradedRelations.H
