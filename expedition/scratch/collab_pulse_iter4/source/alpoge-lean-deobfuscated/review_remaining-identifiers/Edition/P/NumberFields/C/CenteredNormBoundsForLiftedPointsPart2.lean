/- Reading edition
Combines approximation by a scaled model point with a centered norm lower bound under
equal norm and zero first moment hypotheses.
-/

import P.NumberFields.A.AdjacentLevelWeightAveragingLemmasPart2
import P.NumberFields.N.NonexceptionalSUnitStageBoundsPart2
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace AdjacentLevelShearLift
variable {A : LocalExpansionData} {n : ℕ} {S : IntervalDimensionModel A n} {P : A.pairConsistencyIndicator} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.CoordPolynomial} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.CoordPolynomial} {E : PrimePowerApproximation A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.upper_companion P).M.F} {x : (A.upper_companion P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (exists_uniform_multiplier_of_lifts : Uniform2 fun ω α => E α ω) (frame : IsFrameAtPrime P (shearedRowWeights w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1)))
  (hd : ∀ v, dist (y v) (S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) ≤ e) (hu : ∀ v, dist (u v) (exists_rounded_average v • y v) ≤ 2)
  (hx : dist x (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint (P.2 s))) ≤ 1)
include hP exists_uniform_multiplier_of_lifts frame inj unit hd hu hx

theorem dist_averaged_lift_le : dist x ((∑ v : Fin (K + 2), exists_rounded_average v) • S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N exists_rounded_average (P.2 s) exists_uniform_multiplier_of_lifts frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold exists_rounded_average; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← planeMatrix_eq_addScaledRows] at exact
  have hMass := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 (N := fun v => residueProjectivePoint (N v : ZMod P.1)) (ClassWordReduction.residue_point_injective.comp inj) u
    (fun v => exists_rounded_average v • S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) (wittResiduePoint (P.2 s))).1
  have sum : ∑ v, dist (u v) (exists_rounded_average v • S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have degree_blockSum_ge := dist_triangle (u v) (exists_rounded_average v • y v) (exists_rounded_average v • S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E)
      rw [MetricCone.dist_smul_smul] at degree_blockSum_ge
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (exists_rounded_average v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (hMass.trans sum)) exact).trans_eq (by ring))

theorem centered_norm_mul_radius_lower_bound (cellsFromWires : midpointContractionStatement) {r ρ : ℝ} (hLowerPos : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, norm2 (y v) = ρ)
    (hr : ∀ t, norm2 (S.point2 (shearedRowWeights w t) (adjacentLevelWeights j) P E) = r ∧ (S.point2 (shearedRowWeights w t) (adjacentLevelWeights j) P E).firstMoment = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ norm2 x.centerByFirstMoment * r := by
  have hm : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have saturated_of_lift_base := (S.cont P hP).saturated_of_lift_base E _ (adjacentLevelWeights j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) exists_uniform_multiplier_of_lifts frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => compat7 j) inj unit
  simp only [← map_intCast P.2, ← planeMatrix_eq_addScaledRows, lattice_unitDim_pi, Finset.univ_unique, Finset.sum_singleton] at saturated_of_lift_base
  have hSumBound : ∑ v, r * (r - dist (u v) (S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E)) - S.κ ≤
      pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint (P.2 s))) (S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E) :=
    (hr 0).1 ▸ saturated_of_lift_base
  have to_classWord := averaged_midpoint_lower_bound cellsFromWires hLowerPos he (fun v => (hr (N v)).1) hy hd hu
  have controlled_approx_of_same_point := inner_sub_le_norm_mul_dist (S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E)
    (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint (P.2 s))) x
  have cs := (abs_le.1 (abs_inner_le_norm_mul_norm x.centerByFirstMoment (S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E).centerByFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Filtration2.norm_centerByFirstMoment_le hm _).trans_eq (hr s).1) (normOf_nonneg x.centerByFirstMoment)
  rw [Filtration2.inner_centerByFirstMoment hm, (hr s).2, mul_zero, sub_zero, inner_comm] at cs
  rw [(hr s).1, dist_comm, inner_comm] at controlled_approx_of_same_point
  linarith [mul_le_mul_of_nonneg_left hx hLowerPos.le]
end AdjacentLevelShearLift
open AdjacentLevelShearLift

theorem centered_lift_estimate : CenteredLiftEstimateReduction := by
  intro hPrimeDensity house point move hBoxBound hSlope cellsFromWires finish A n L hN 𝒜 _ _ z z' w j u D c ok hHeightGap u0 hu lift Z hCoordFamily
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.CoordPolynomial) = shearedRowWeights w 0 := by
    funext b l
    cases b <;> cases l <;> simp [shearedRowWeights]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, hYBound, hD⟩, rep⟩ := lift Z hCoordFamily
  obtain ⟨K, un⟩ : ∃ K, ParameterConditions L K := ⟨_, parameter_conditions_eight_mul_pow_five hN⟩
  have M := hPrimeDensity L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have hCLe : (c : ℝ) ≤ L.U := by exact_mod_cast ok.left_independent_input_proof
  have hNProp := hN.piBound2.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hMemPi : L.S.StructuralData Z L.π := fun P hP => ((hBoxBound Z _ L.x hCoordFamily).1 L.S ok.hundred_le_lam P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.piBound2.1)⟩
  obtain ⟨N, hNDef⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [hNDef]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), hNDef]
    omega
  have hShiftExists : ∀ v, ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((hBoxBound Z _ L.x hCoordFamily).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.piBound2.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [hHeightGap α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using hShiftExists
  have hTranslate : ∀ v : Fin (K + 2), ∃ y', A.AdmissibleData L.ρ (exists_rounded_average v * A.D y) y' ∧ dist y' (exists_rounded_average v • y) ≤ 2 := fun v => by
    unfold exists_rounded_average
    split_ifs
    · exact ⟨y, ⟨fin, hYBound, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, controlled_approx_of_same_point⟩ := A.exists_scaled_step_approx fin hYBound.bounded2 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, controlled_approx_of_same_point⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj controlled_approx_of_same_point using hTranslate
  obtain ⟨C⟩ := L.S.additionLawsExistIff.saturated_of_lift_base.exists_of_lt_card (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [hNDef, hNDef] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.modularAction _, FiltrationApproximation.isIntegerStep_actOn (obj v).2.1 _⟩
  have hSumD : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.D_modularAction (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_weights_eq_two_add_half]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.CoordPolynomial) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hHouse : HeightElimination.logHouse (u : A.CoordPolynomial) ≤ L.J := by
    have := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right hCLe un.height.1
  have red := hSlope L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (hSumD.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.levelBounds3.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.levelBounds3.1]) fun _ _ h => h
  have to_classWord : ∀ P ∈ L.S.W, L.S.IsFrameApproximationAtPrime P Z (shearedRowWeights w 0) (adjacentLevelWeights j) y (c * L.ε) (100 * L.π) → ∀ E,
      ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFiltration P (g v • y)) (L.S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFiltration P (g v • p v)) (exists_rounded_average v • A.reduceFiltration P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hCoordFamily.1 (off v) (shift_relates_planeHeight w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← LocalExpansionData.reduce_smul, show (exists_rounded_average v • g v • y : A.M.F) = g v • exists_rounded_average v • y from (A.toEquivariantModel.actOn_smul _ _ _).symm]
      refine ((LocalExpansionData.lipschitz_reduce P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact controlled_approx_of_same_point v⟩
  have frames : ∀ P ∈ L.S.W, IsFrameAtPrime P (shearedRowWeights w 0) → ∀ t, IsFrameAtPrime P (shearedRowWeights w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := hMemPi P hP
    have := ((point L.S P _ E hP f hE.1).shearMatrix (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show addRowsWithCoefficients (fun _ : Unit => false) (fun _ => true) (fun _ => t) (shearedRowWeights w 0) = shearedRowWeights w t by
      funext b l; cases b <;> cases l <;> simp [shearedRowWeights, addRowsWithCoefficients]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), exists_rounded_average v := ⟨_, rfl⟩
  have hK : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_weights_eq_two_add_half]
  have hPointwiseEstimate4 : ∀ P ∈ L.S.W, L.S.IsFrameApproximationAtPrime P Z (shearedRowWeights w 0) (adjacentLevelWeights j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : ResidueClosureWittVectors P.1))) ∧ dist (A.reduceFiltration P (C.eval2 u))
        (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.reduceFiltration P (g v • p v)) (wittResiduePoint (P.2 u))) ≤ 1 → ∀ E, ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFiltration P (C.eval2 u)) (k • L.S.point2 (shearedRowWeights w u) (adjacentLevelWeights j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := dist_averaged_lift_le (x := A.reduceFiltration P (C.eval2 u)) (s := (u : A.CoordPolynomial)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (to_classWord P hP h.1 E hE).1 (to_classWord P hP h.1 E hE).2 h.2.2.2
      rw [hK, hk]
      linarith [un.hPointwiseEstimate4.2.2]
  have height : A.D (C.eval2 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.exists_of_lt_card good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.levelBounds3.2.2.2) un.levelBounds3.2.2.1)
    obtain ⟨E, hEBound⟩ := hMemPi P hP
    have hE : ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨hEBound.1, hEBound.2.trans (by linarith)⟩
    have hx := hx.trans un.hPointwiseEstimate4.2.1
    have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.hPointwiseEstimate4.1.le
    have hIndexSpec := weighted_bound_adjacent_bounds j L.S
    obtain ⟨componentScale, lo, small, G₁, G₂⟩ := un.auxiliary_structure_of_components (hRelation3 L.S (adjacentLevelWeights j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right hCLe un.hPointwiseEstimate4.1.le)
      hIndexSpec.1 (hIndexSpec.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.kappa_nonneg3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (adjacentLevelWeights j) (adjacentLevelWeights j)).2
    have hNormSmul : ∀ (a : finiteRenamingGroup) (x : A.M.F), norm2 (a • x) = norm2 x := fun a x =>
      (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (by rw [← inner_self, ← inner_self]; exact A.toEquivariantModel.inner_actOn a x x)
    have hLowerPos := (half_pos componentScale).trans_le lo
    have low := centered_norm_mul_radius_lower_bound hP hE.1 h.1 inj unit (to_classWord P hP h E hE).1 (to_classWord P hP h E hE).2 hx cellsFromWires hLowerPos small
      (fun v => (LocalExpansionData.norm_reduce P _).trans (hNormSmul _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have hCenteredNormEq : norm2 (A.reduceFiltration P (C.eval2 u)).centerByFirstMoment = norm2 (C.eval2 u).centerByFirstMoment := by
      rw [Filtration2.centerByFirstMoment, LocalExpansionData.degree_reduce, ← LocalExpansionData.reduce_translate, LocalExpansionData.norm_reduce, Filtration2.centerByFirstMoment]
    have up : norm2 (C.eval2 u).centerByFirstMoment ≤ k * (hRelation3 L.S (adjacentLevelWeights j) 0 + (c * L.ε + L.ε / 2)) := by
      have degree_blockSum_ge : norm2 (A.reduceFiltration P (C.eval2 u)) ≤ _ + MetricCone.norm2 (k • L.S.point2 (shearedRowWeights w u) (adjacentLevelWeights j) P E) :=
        dist_triangle (A.reduceFiltration P (C.eval2 u)) (k • L.S.point2 (shearedRowWeights w u) (adjacentLevelWeights j) P E) 0
      rw [LocalExpansionData.norm_reduce, normOf_smul, (hr u).1] at degree_blockSum_ge
      linarith [Filtration2.norm_centerByFirstMoment_le hm (C.eval2 u), hPointwiseEstimate4 P hP ⟨h, inj, unit, hx⟩ E hE]
    have hSumNormLe : ∑ v, norm2 (g v • p v).centerByFirstMoment ≤ (2 + K / 2) * norm2 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * norm2 y + 2) fun v _ => ?_).trans_eq ?_
      · have degree_blockSum_ge : norm2 (p v) ≤ _ + MetricCone.norm2 (exists_rounded_average v • y) := dist_triangle (p v) (exists_rounded_average v • y) 0
        rw [normOf_smul] at degree_blockSum_ge
        linarith [Filtration2.norm_centerByFirstMoment_le hm (g v • p v), hNormSmul (g v) (p v), controlled_approx_of_same_point v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
        simp
        ring
    rw [hCenteredNormEq] at low
    have hStructureSpec := L.S.kappa_nonneg3
    have auxiliary_structure_of_components := mul_sub_le_of_radius_bounds (S := ∑ v, norm2 (g v • p v).centerByFirstMoment) (normOf_nonneg _) k.coe_nonneg (by linarith [un.hPointwiseEstimate4.1]) componentScale lo up
      (by linarith [mul_le_mul_of_nonneg_right hSumNormLe hLowerPos.le]) (by positivity) G₁ G₂
    have law := L.S.additionLawsExistIff.saturated_of_lift_base.auxiliary_structure_of_components C u u0 neg
    have := mul_le_mul_of_nonneg_left auxiliary_structure_of_components (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [hK] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', hFinishBound⟩ := finish L hN Z Z id (shearedRowWeights w u) (shearedRowWeights w u) (adjacentLevelWeights j) (C.eval2 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, hK]; positivity) (L.S.additionLawsExistIff.saturated_of_lift_base.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [IntervalDimensionModel.point2, (L.S.cont P hP).spanningFamily.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact hPointwiseEstimate4 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.hPointwiseEstimate4.2.1⟩ E hE⟩) hMemPi hCoordFamily.1
    (le_trans (show prob (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeCoordinates.prob]) hNProp.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at hFinishBound

end ArithmeticCore.NumberFields.SlopeEstimates
