/- Reading edition
Shows that the cusp points 0, 2 and 3 are distinct mod p, and splits the threshold mass
over them into upper and lower parts. Builds branch weights whose pencil-line fibre
interpolations match two weighted support terms.
-/

module

public import P.PrimeCoordinates.D.DigitExpansionsOfPolarFamiliesPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ}

theorem small_nat_cast_ne (h : WindowParameterBounds p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.hScaledBound8)
    (hb.trans_le h.hScaledBound8))

private theorem nat_cast_ne_of_lt_seven (h : WindowParameterBounds p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  small_nat_cast_ne h ha hb hab

theorem card_zeroTwoThree (h : WindowParameterBounds p η l) : (zeroTwoThreePoints p).card = 3 := by
  rw [zeroTwoThreePoints, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast nat_cast_ne_of_lt_seven h (a := 0) (b := 2),
    by exact_mod_cast nat_cast_ne_of_lt_seven h (a := 0) (b := 3), by exact_mod_cast nat_cast_ne_of_lt_seven h (a := 2) (b := 3), rfl⟩

theorem six_not_mem_zeroTwoThree (h : WindowParameterBounds p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ zeroTwoThreePoints p := by
  simp only [zeroTwoThreePoints, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, hCoeEq2⟩ <;> subst hx <;> have := OnePoint.coe_injective hCoeEq2
  · exact (nat_cast_ne_of_lt_seven h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (nat_cast_ne_of_lt_seven h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (nat_cast_ne_of_lt_seven h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem four_ne_zero2 (h : WindowParameterBounds p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast nat_cast_ne_of_lt_seven h (a := 4) (b := 0)

theorem linear_independent_basis_pair {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : CoordSpace p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def zeroTwoThreeMass (p : ℕ) (l : ℝ) : ℝ≥0 := ((zeroTwoThreePoints p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem coe_doubleLowerThreshold (h : WindowParameterBounds p η l) : (doubleLowerThreshold η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.routing_lower_bound]) (by linarith [h.eta_lt_quarter]))

omit [Fact p.Prime] in
theorem coe_upperThreshold (h : WindowParameterBounds p η l) : (upperThreshold η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.routing_lower_bound]) (by linarith [h.hEtaNonneg3]))

theorem residue_eq_upper_add_lower (h : WindowParameterBounds p η l) : zeroTwoThreeMass p l = upperThreshold η l + doubleLowerThreshold η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, coe_doubleLowerThreshold h, coe_upperThreshold h, zeroTwoThreeMass, card_zeroTwoThree h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.routing_lower_bound])]
  ring

structure BranchWeights (p : ℕ) [Fact p.Prime] (η l : ℝ) (leftWeight2 rightWeight3 : ℝ → ℝ≥0) : Prop where
  hp : isAdmissibleWeight p leftWeight2
  hm : isAdmissibleWeight p rightWeight3
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, rightWeight3 μ ≤ doubleLowerThreshold η l ∧ leftWeight2 μ - doubleLowerThreshold η l = energy η l μ
  saturated_of_lift_base : ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (B : TransportedFamily p M) (d d' : CoordSpace p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      fibreInterp p (zeroTwoThreePoints p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (pencilLine p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator leftWeight2) (pencilLine p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator rightWeight3) (pencilLine p d d' (2 : ZMod p))

theorem exists_branchWeights (h : WindowParameterBounds p η l) : ∃ leftWeight2 rightWeight3, BranchWeights p η l leftWeight2 rightWeight3 := by
  obtain ⟨leftWeight2, rightWeight3, hp, hm, hWtSpec, hc⟩ := exists_three_point_weight_split h
  exact ⟨leftWeight2, rightWeight3, hp, hm, fun μ hμ => ⟨(hWtSpec μ hμ).1, (hWtSpec μ hμ).2.1⟩, hc⟩

theorem indicator_mul_window (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ joinShiftedUnit η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ joinShiftedUnit η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ joinShiftedUnit η l <;>
    simp [windowIndicator, hS, hW]

variable {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {S : Set ℝ}

private theorem energy_eq_zero_of_not_mem (h : WindowParameterBounds p η l) {μ : ℝ} (hw : μ ∉ joinShiftedUnit η l) : energy η l μ = 0 := by
  by_contra ne
  exact hw ((h.energy_bound_and_pos_iff μ).2.1 (pos_iff_ne_zero.2 ne))

theorem BranchWeights.scaled_adjoint_product_nonneg (hb : BranchWeights p η l leftWeight2 rightWeight3) (h : WindowParameterBounds p η l) (hA : joinShiftedUnit η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    transitionWeights η l j (zeroTwoThreeMass p l) (S.indicator leftWeight2) i μ - doubleLowerThreshold η l =
        transitionWeights η l j (upperThreshold η l) (energy η l) i μ ∧
      transitionWeights η l j (zeroTwoThreeMass p l) (S.indicator rightWeight3) i μ - doubleLowerThreshold η l =
        transitionWeights η l j (upperThreshold η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : zeroTwoThreeMass p l - doubleLowerThreshold η l = upperThreshold η l := by rw [residue_eq_upper_add_lower h, add_tsub_cancel_right]
  simp only [transitionWeights, Pi.add_apply]
  by_cases hw : μ ∈ joinShiftedUnit η l
  · have hS : μ ∈ S := hA hw
    have hm0 : rightWeight3 μ - doubleLowerThreshold η l = 0 := tsub_eq_zero_of_le hm
    have o : windowIndicator η l μ = 1 := by simp [windowIndicator, hw]
    split_ifs <;> simp_all <;> omega
  · have hSubZero := energy_eq_zero_of_not_mem h hw
    have gp : leftWeight2 μ ≤ doubleLowerThreshold η l := by rw [← tsub_eq_zero_iff_le, hp, hSubZero]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ doubleLowerThreshold η l → S.indicator γ μ - doubleLowerThreshold η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : windowIndicator η l μ = 0 := by simp [windowIndicator, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, hSubZero]

theorem BranchWeights.indicator_energy_mul (hb : BranchWeights p η l leftWeight2 rightWeight3) (h : WindowParameterBounds p η l)
    (hA : joinShiftedUnit η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator leftWeight2 μ * energy η l μ : ℝ) = energy η l μ * energy η l μ + doubleLowerThreshold η l * energy η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ joinShiftedUnit η l
  · have pos : 0 < energy η l μ := (h.energy_bound_and_pos_iff μ).2.2 hw
    have e : leftWeight2 μ = energy η l μ + doubleLowerThreshold η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [energy_eq_zero_of_not_mem h hw]

private theorem isAdmissibleWeight_ite {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (c : Prop) [Decidable c] :
    isAdmissibleWeight p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, isAdmissibleWeight.const 0]

variable [W.IsDense] (D : WeightedSupportSystem W)

omit [W.IsDense] in
private theorem exists_rename_weighted_support_projective (D : WeightedSupportSystem W) {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) :
    ∃ g : RenamingGroup, ∀ γ, isAdmissibleWeight p γ → ∀ v, D.digitPartition γ (projectiveForm e e' v) =
      g • (D.B (.refl ℕ)).F γ (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : Uniform2 (pair2 (coord2 p 0) (coord2 p 1)) :=
    (nondegenerate_coord_family (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (uniform_fibers_equiv (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : rename2 g (coord2 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : rename2 g (coord2 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : tripleForm p (.refl ℕ) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      projectiveForm (coord2 p 0) (coord2 p 1) v := by
    cases v with
    | infty => exact linear_form_single_one _ 1
    | coe s =>
      simp only [pencilLine, projectiveForm, linear_form_add, linear_form_smul, linear_form_single_one, ZMod.natCast_zmod_val]; rfl
  have ne : pencilLine p (Finsupp.single 0 1 : CoordSpace p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [pencilLine]
    | coe s => exact fun h => by simpa [pencilLine] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (nondegenerate_pair_iff.1 (nondegenerate_shear hc v).1).1]
  cases v <;> rfl

private theorem projectiveForm_coe {e e' : SampleDomain → ZMod p} (c : ZMod p) :
    projectiveForm e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [projectiveForm]

theorem BranchWeights.digitPartition (hb : BranchWeights p η l leftWeight2 rightWeight3) (hS : MeasurableSet S)
    {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) :
    fibreInterp p (zeroTwoThreePoints p) (fun v => D.digitPartition (S.indicator fun _ => l.toNNReal) (projectiveForm e e' v))
        (6 : ZMod p) =
      D.digitPartition (S.indicator leftWeight2) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.digitPartition (S.indicator rightWeight3) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : isAdmissibleWeight p (S.indicator fun _ => l.toNNReal) := (isAdmissibleWeight.const _).indicator3 hS
  obtain ⟨g, hg⟩ := exists_rename_weighted_support_projective D he
  have key := hb.saturated_of_lift_base W.M (D.B (.refl ℕ)) _ _
    (linear_independent_basis_pair (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← smul_projective_op, key, smul_box2,
    ← hg _ (hb.hp.indicator3 hS), ← hg _ (hb.hm.indicator3 hS), projectiveForm_coe, projectiveForm_coe]

theorem BranchWeights.dual_core_variant (hb : BranchWeights p η l leftWeight2 rightWeight3) (h : WindowParameterBounds p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 X Y)) :
    c • pairedWindowLift D η l j X Y ⊞₂
        projectiveEndpointSupport D η l j (S.indicator fun _ => l.toNNReal) (zeroTwoThreePoints p) X Y (6 : ZMod p) =
      degree4 D η l j c (S.indicator leftWeight2) (bracket2 1 6 X Y) ⊞₂ degree4 D η l j c (S.indicator rightWeight3) (bracket2 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := nondegenerate_pair_iff.1 hE
  have hPairNondeg : Uniform2 (pair2 (bracket2 1 2 X Y) Y) := nondegenerate_combo_pair one_ne_zero 2 hE
  have eA : bracket2 1 6 X Y = bracket2 4 1 Y (bracket2 1 2 X Y) := funext fun ω => by
    simp only [bracket2, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : Uniform2 (pair2 (bracket2 1 6 X Y) (bracket2 1 2 X Y)) := eA ▸ nondegenerate_combo_pair (four_ne_zero2 h) 1 (nondegenerate_pair_swap hPairNondeg)
  obtain ⟨hA, hB, -⟩ := nondegenerate_pair_iff.1 hAB
  have hAdmCompl : isAdmissibleWeight p (1 - windowIndicator η l) := (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1
  set lo := fun i => if i < j then c • windowIndicator η l else 0 with hlo
  have low : ∀ i, isAdmissibleWeight p (lo i) := fun i => isAdmissibleWeight_ite ((window_indicator_admissible η l).smul c) _
  have hAdmPrefix : ∀ i, isAdmissibleWeight p (if i < j then windowIndicator η l else 0) := fun i =>
    isAdmissibleWeight_ite (window_indicator_admissible η l) _
  have hScaledEq : c • pairedWindowLift D η l j X Y =
      weighted_digit_sum_mem D (j + 1) lo (bracket2 1 6 X Y) ⊞₂ weighted_digit_sum_mem D (j + 1) lo (bracket2 1 2 X Y) := by
    rw [pairedWindowLift, windowDigitSum, weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) hX,
      weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) hY, smul_box,
      ← (weighted_digit_sum_linear_and_gram (D := D) hAdmPrefix hAdmPrefix c hX).2.1, ← (weighted_digit_sum_linear_and_gram (D := D) hAdmPrefix hAdmPrefix c hY).2.1]
    have e : (c • fun i => if i < j then windowIndicator η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, weighted_digit_sum_combo_eq D low low (fun _ _ _ => le_rfl) (nondegenerate_pair_swap hPairNondeg) (four_ne_zero2 h) 1,
      box_comm (weighted_digit_sum_mem D (j + 1) lo Y),
      weighted_digit_sum_combo_eq D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, isAdmissibleWeight p γ → ∀ i, isAdmissibleWeight p (if i = 0 then γ * (1 - windowIndicator η l) else 0) :=
    fun hγ _ => isAdmissibleWeight_ite (hγ.mul hAdmCompl) _
  have hAdmSingle : ∀ {γ}, isAdmissibleWeight p γ → ∀ i, isAdmissibleWeight p (if i = j then γ * windowIndicator η l else 0) :=
    fun hγ _ => isAdmissibleWeight_ite (hγ.mul (window_indicator_admissible η l)) _
  have e : ∀ γ, transitionWeights η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) +
      fun i => if i = j then γ * windowIndicator η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.indicator3 hS
  have hm := hb.hm.indicator3 hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (slotCompression p i ∘ X) ω + c' * (slotCompression p i ∘ Y) ω) = slotCompression p i ∘ bracket2 1 c' X Y :=
    fun c' i hi => (slot_digitLinearCombo 1 c' X Y hi).symm
  rw [degree4, degree4, e, e, (weighted_digit_sum_add_split D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (hAdmSingle hp i))
      (fun i => (q0 hm i).add (hAdmSingle hm i)) hAB).1, (weighted_digit_sum_add_split D (q0 hp) (q0 hm) (hAdmSingle hp) (hAdmSingle hm) hAB).1,
    weightedDigitSum_single D j.succ_pos _ hA, weightedDigitSum_single D j.succ_pos _ hB,
    weightedDigitSum_single D j.lt_succ_self _ hA, weightedDigitSum_single D j.lt_succ_self _ hB, hScaledEq, projectiveEndpointSupport,
    (indicator_mul_window S _).1, (indicator_mul_window S _).2,
    hb.digitPartition D (S := S \ joinShiftedUnit η l) (hS.diff measurableSet_Ioo) (nondegenerate_slot_pair hE j.succ_pos),
    hb.digitPartition D (S := S ∩ joinShiftedUnit η l) (hS.inter measurableSet_Ioo) (nondegenerate_slot_pair hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (indicator_mul_window S leftWeight2).1, (indicator_mul_window S leftWeight2).2, (indicator_mul_window S rightWeight3).1,
    (indicator_mul_window S rightWeight3).2]

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
