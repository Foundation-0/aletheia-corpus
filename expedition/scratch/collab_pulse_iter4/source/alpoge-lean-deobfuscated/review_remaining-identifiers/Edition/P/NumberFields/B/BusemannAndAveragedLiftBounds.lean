/- Reading edition
Uses Busemann distances and block diagonal frames to bound recursive
scales. Witt counts and discriminant valuations then give the model
construction. Adjacent weight sums control the averaged midpoint estimate.
-/

import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.Arithmetic.B.BusemannLowerBoundForBoxSumsPart2
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.G.GeodesicConvexityAndRigidity
import P.NumberFields.A.AdmissibleRescalingClass
import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
import P.Auxiliary.F.FiltrationTruncationGeometry

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace BusemannDistance
theorem centered_box_add {L : Type*} [CompleteValuedLattice L] (u w : Filtration2 L) : (u ⊞₂ w).centerByFirstMoment = u.centerByFirstMoment ⊞₂ w.centerByFirstMoment := by
  symm
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

theorem sq_sub_le_of_mul_bound {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏)
theorem dist_sq_le_of_busemann_bounds {x x' : Filtration2 𝔏} {c : ℝ} (h : v.b x' (v.centeredLift x) - pairing2 x.centerByFirstMoment x'.centerByFirstMoment ≤ c)
    (h' : v.b x (v.centeredLift x') - pairing2 x'.centerByFirstMoment x.centerByFirstMoment ≤ c) :
    dist x.centerByFirstMoment x'.centerByFirstMoment ^ 2 - 6 * c - 4 * (norm2 x.centerByFirstMoment * √c) ≤ dist (v.centeredLift x) (v.centeredLift x') ^ 2 := by
  have short : ∀ y z, dist (v.centeredLift y) (v.centeredLift z) ≤ dist y.centerByFirstMoment z.centerByFirstMoment := fun y z => (v.centeredLift_bounds y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').centerByFirstMoment = x.centerByFirstMoment ⊞₂ (2 : ℝ≥0) • x'.centerByFirstMoment := by
    rw [centered_box_add, Filtration2.centerByFirstMoment_smul]
  have hGramIneq : pairing2 x.centerByFirstMoment x'.centerByFirstMoment + 2 * norm2 x'.centerByFirstMoment ^ 2 ≤ pairing2 x'.centerByFirstMoment (x.centerByFirstMoment ⊞₂ (2 : ℝ≥0) • x'.centerByFirstMoment) := by
    have := inner_add_le_inner_box x'.centerByFirstMoment x.centerByFirstMoment ((2 : ℝ≥0) • x'.centerByFirstMoment)
    rwa [inner_smul_right2, inner_self, inner_comm, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.centeredLift (x ⊞₂ x')) (v.centeredLift x) ≤ norm2 x'.centerByFirstMoment := E.IsAdmissibleZeta.dist_nu_add_le_norm_centered v x x'
  have d₁₂ : dist (v.centeredLift (x ⊞₂ x')) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) ≤ norm2 x'.centerByFirstMoment := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.centerByFirstMoment = x'.centerByFirstMoment ⊞₂ x'.centerByFirstMoment := by
      simpa only [one_smul, one_add_one_eq_two] using (smul_box_smul_same 1 1 x'.centerByFirstMoment).symm
    rw [two, centered_box_add, e]
    simpa only [dist_self, zero_add, dist_self_box] using dist_box_le_add_dist x.centerByFirstMoment x'.centerByFirstMoment x.centerByFirstMoment
        (x'.centerByFirstMoment ⊞₂ x'.centerByFirstMoment)
  have hNormSqLower : norm2 x'.centerByFirstMoment ^ 2 - 2 * (c / 2) ≤
      (dist (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine sq_sub_le_of_mul_bound ?_
    have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v x' (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.inner_le_busemann x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have controlled_approx_of_same_point : dist (v.centeredLift (x ⊞₂ x')) (mid (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_mid_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have hNormSqLowerX : norm2 x.centerByFirstMoment ^ 2 - 2 * (c + norm2 x.centerByFirstMoment * √c) ≤
      dist (v.centeredLift x') (mid (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine sq_sub_le_of_mul_bound ?_
    have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v x (v.centeredLift x') (v.centeredLift (x ⊞₂ x')))).1
    have low := (v.inner_le_busemann x (x ⊞₂ x')).1
    have sup := inner_add_le_inner_box x.centerByFirstMoment x.centerByFirstMoment x'.centerByFirstMoment
    have degree_blockSum_ge := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.centeredLift x') (v.centeredLift (x ⊞₂ x')) _).trans
      (add_le_add le_rfl controlled_approx_of_same_point)) (normOf_nonneg x.centerByFirstMoment)
    rw [centered_box_add] at low
    rw [inner_self] at sup
    rw [inner_comm] at h'
    linarith
  have side : dist (v.centeredLift x') (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      norm2 x.centerByFirstMoment ^ 2 + norm2 x'.centerByFirstMoment ^ 2 + 2 * pairing2 x.centerByFirstMoment x'.centerByFirstMoment := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, inner_smul_right2, NNReal.coe_ofNat]
    linarith
  have cn := dist_mid_sq_le (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) (v.centeredLift x')
  rw [dist_sq_eq_norm_sq_sub_inner, dist_comm]
  linarith
end BusemannDistance

theorem busemann_dist_estimate : CenteredDistanceComparisonReduction := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.inner_le_busemann x x').1)
      (inner_comm x.centerByFirstMoment x'.centerByFirstMoment ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).centerByFirstMoment = mid x.centerByFirstMoment x'.centerByFirstMoment := by
    rw [Filtration2.centerByFirstMoment_smul, BusemannDistance.centered_box_add, mid_eq_half_smul_box, one_div]
  have cellsFromWires : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.centeredLift x) ≤ 1 / 2 * dist x.centerByFirstMoment x'.centerByFirstMoment := by
    refine (v.centeredLift_bounds _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_left_geodesic _ _ cellsFromWires]
  have d₂ : dist (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.centeredLift x') ≤ (1 - 1 / 2) * dist x.centerByFirstMoment x'.centerByFirstMoment := by
    refine (v.centeredLift_bounds _ _).1.trans_eq ?_
    rw [mean, mid, dist_geodesic_right _ _ cellsFromWires]
  have controlled_approx_of_same_point : dist (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.centeredLift x) (v.centeredLift x')) ≤
      √(2 * c + norm2 x.centerByFirstMoment * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_mid_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := BusemannDistance.dist_sq_le_of_busemann_bounds v h h'
    linarith
  have hPairBound := v.geodesicConcave_busemann T (v.centeredLift x) (v.centeredLift x') _ cellsFromWires
  have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v T (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.centeredLift x) (v.centeredLift x')))).1
  have := mul_le_mul_of_nonneg_left controlled_approx_of_same_point (normOf_nonneg T.centerByFirstMoment)
  rw [mid] at distBound2 this
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels HeightElimination
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)

namespace localApproxSumStatement

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem isAdapted_self {τ : Type} (Z : τ → IntegerObservable) : IsAdapted Z Z 0 := by
  simp [IsAdapted, PrimeCoordinates.prob]

theorem blockDiag_restrict_inl [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsRowFormPullback (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (blockDiagWeights w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights]

theorem blockDiag_restrict_inr [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsRowFormPullback (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (blockDiagWeights w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights]

theorem isFrameReduction_blockDiag {A : LocalExpansionData} (P : A.pairConsistencyIndicator) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial)
    (hw : IsFrameAtPrime P w) (hw' : IsFrameAtPrime P w') : IsFrameAtPrime P (blockDiagWeights w w') := by
  unfold IsFrameAtPrime IsFrame2 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ))
    (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, blockDiagWeights]

end localApproxSumStatement

theorem local_approx_sum_holds : DirectSumRepresentationReduction := by
  intro ringType fieldType A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hFibreInterp hZ' h
    h' ht
  have hF := localApproxSumStatement.isFrameReduction_blockDiag P w w' h.1 h'.1
  have hOneApply : ∀ {τ : Type} [Fintype τ] (X : τ → IntegerObservable), renameFamily2 1 X = X :=
    fun X => funext fun _ => PrimeCoordinates.RenamingInvariance.rename_one _
  have hl : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w' ∘ Sum.inl) a y e p := by
    have := (fieldType S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hFibreInterp
      (by rw [hOneApply]; exact localApproxSumStatement.isAdapted_self Z) (localApproxSumStatement.blockDiag_restrict_inl w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w' ∘ Sum.inr) a' y' e' p := by
    have := (fieldType S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [hOneApply]; exact localApproxSumStatement.isAdapted_self Z') (localApproxSumStatement.blockDiag_restrict_inr w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w') (sumWeightVector a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((ringType S P (blockDiagWeights w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w') (sumWeightVector (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((ringType S P (blockDiagWeights w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (fieldType S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : sumWeightVector a (0 : σ' × Fin n → ℝ≥0) + sumWeightVector 0 a' = sumWeightVector a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [sumWeightVector]
  rwa [hw] at hsum

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

namespace ArithmeticCore.NumberFields.SlopeEstimates

private theorem log_floor_exp_half_bounds {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (LiftParameters.floorExpHalf z) ∧
      z - Real.log (LiftParameters.floorExpHalf z) ≤ z / 2 + Real.log 2 := by
  have hm : LiftParameters.floorExpHalf z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ LiftParameters.floorExpHalf z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have hFloorLeExp : (LiftParameters.floorExpHalf z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have hExpLtFloor : Real.exp (z / 2) < LiftParameters.floorExpHalf z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have hLogExp : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) hFloorLeExp
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ LiftParameters.floorExpHalf z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem card_preliminary_le (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (LiftParameters.preliminary_hypotheses x p z).card ≤ 2 ^ p
  | 0, z => by simp [LiftParameters.preliminary_hypotheses]
  | p + 1, z => by
    simp only [LiftParameters.preliminary_hypotheses]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (card_preliminary_le x p _) (card_preliminary_le x p _))

private theorem preliminary_scaled_bounds {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ LiftParameters.preliminary_hypotheses x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [LiftParameters.preliminary_hypotheses, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ LiftParameters.preliminary_hypotheses x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [LiftParameters.preliminary_hypotheses, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_floor_exp_half_bounds hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem preliminary_bounds_holds : RecursiveScaleBounds := by
  intro x p z hx hz
  refine ⟨card_preliminary_le x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := preliminary_scaled_bounds hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end ArithmeticCore.NumberFields.SlopeEstimates

section

open NumberField Module
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates

private theorem sum_padicVal_log_two_le (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem heights_combination_holds : ModelExistenceFromWittCounts := by
  intro hCountingInput A n S₀ ξ hXi hκ cont
  obtain ⟨-, hSelect, -⟩ := hCountingInput A.F
  choose s hs using hSelect
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      additionLawsExistIff := hXi
      W := S₀.W.sigma s
      pmin := S₀.pmin
      logP2 := S₀.logP2
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      kappa_nonneg3 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      depth5 := S₀.depth5
      Db := S₀.Db
      η := S₀.η
      one_le := S₀.one_le
      inv_sq_pos := S₀.inv_sq_pos },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hDiscr := sum_padicVal_log_two_le S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have hLogTwo := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have hValNonneg : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [IntervalDimensionModel.card, LocalExpansionData.dim, logRootDiscriminant]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace AveragedLift
section Weights
variable {n : ℕ} (j : Fin n)
theorem tailSum_adjacent_false (l : ℕ) : tailWeight (fun i => adjacentLevelWeights j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [tailWeight, Finset.sum_eq_single j (fun i _ h => by simp [adjacentLevelWeights, h]) (by simp)]
  simp [adjacentLevelWeights]
theorem sum_shift_indicator {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem tailSum_adjacent_true (l : ℕ) : tailWeight (fun i => adjacentLevelWeights j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [tailWeight, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [adjacentLevelWeights, if_true]; split_ifs <;> rfl, sum_shift_indicator j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem compat7 : InterlacingTails (fun i => adjacentLevelWeights j (false, i)) fun i =>
    adjacentLevelWeights j (true, i) := fun l => by
  simp only [tailSum_adjacent_false, tailSum_adjacent_true]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem lattice_unitDim_pi (κ : ℝ) :
    GrowthScaleModels.weightedLevelMass n κ (fun i => adjacentLevelWeights j (false, i)) - GrowthScaleModels.weightedLevelMass n κ
        (fun i => adjacentLevelWeights j (true, i)) = κ := by
  rw [GrowthScaleModels.weightedLevelMass, GrowthScaleModels.weightedLevelMass, Finset.sum_eq_single j (fun i _ h => by simp [adjacentLevelWeights, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [adjacentLevelWeights, if_true]; split_ifs <;> simp, sum_shift_indicator j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [adjacentLevelWeights]
    ring
  · simp [adjacentLevelWeights, Nat.eq_zero_of_not_pos h]
theorem weighted_bound_adjacent_bounds {A : LocalExpansionData} (S : IntervalDimensionModel A n) :
    S.κ ≤ weightDist S (adjacentLevelWeights j) 0 ^ 2 ∧ weightDist S (adjacentLevelWeights j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (adjacentLevelWeights j q : ℝ)) ^ 2 := by
  have hK6 := S.kappa_nonneg3
  have hGramNonneg : ∀ x y, 0 ≤ blockMinGram Bool n S.κ x y := fun x y => by unfold blockMinGram; split_ifs <;> positivity
  have g1 : ∀ x y, blockMinGram Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold blockMinGram
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ hK6
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (adjacentLevelWeights j x : ℝ) * blockMinGram Bool n S.κ x y * adjacentLevelWeights j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hGramNonneg x y)) (NNReal.coe_nonneg _)
  simp only [weightDist, blockMinGramForm, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (adjacentLevelWeights j x : ℝ) * blockMinGram Bool n S.κ x y * adjacentLevelWeights j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [adjacentLevelWeights, blockMinGram, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left hK6 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (adjacentLevelWeights j x).coe_nonneg (adjacentLevelWeights j y).coe_nonneg)
    linarith
end Weights

def shearedRowWeights {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def exists_rounded_average {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shift_relates_planeHeight {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    IsRowFormPullback (fun v => v + shift N v) (shearedRowWeights w 0) (shearedRowWeights w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [tripleForm, shearedRowWeights, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem planeMatrix_eq_addScaledRows {A : LocalExpansionData} {𝒜 : Type} (P : A.pairConsistencyIndicator) (w : 𝒜 → A.CoordPolynomial) (s : A.CoordPolynomial) :
    (Matrix.of fun α l => P.2 (shearedRowWeights w s α l)) =
      inverseBasisMatrix (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (shearedRowWeights w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [shearedRowWeights, inverseBasisMatrix]
theorem sum_two_then_const {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_weights_eq_two_add_half (K : ℕ) : ∑ v : Fin (K + 2), (exists_rounded_average v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold exists_rounded_average; split_ifs <;> simp, sum_two_then_const]
  ring
theorem averaged_midpoint_lower_bound (cellsFromWires : midpointContractionStatement) {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (hLowerPos : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, norm2 (z v) = r) (hy : ∀ v, norm2 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (exists_rounded_average v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_two_then_const]
    field_simp
    ring
  · have degree_blockSum_ge := dist_triangle (u v) (exists_rounded_average v • y v) (z v)
    have hu := hu v
    unfold exists_rounded_average at degree_blockSum_ge hu
    split_ifs at degree_blockSum_ge hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at degree_blockSum_ge hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) hLowerPos.le
    · have := cellsFromWires (y v) (z v) r e (hz v) (hd v) hLowerPos he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) hLowerPos.le
theorem mul_sub_le_of_radius_bounds {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (hK6 : 0 ≤ k) (e0 : 0 ≤ e) (hLamPos25 : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (hGNonneg12 : 0 ≤ G) (BAddLowerBound : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg hK6 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos hLamPos25)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) hK6
end AveragedLift

end ArithmeticCore.NumberFields.SlopeEstimates

end

end
