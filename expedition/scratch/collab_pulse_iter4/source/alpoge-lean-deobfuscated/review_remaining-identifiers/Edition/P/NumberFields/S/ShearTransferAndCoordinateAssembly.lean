/- Reading edition
Uses slot separation, tagged scale bounds and adaptedness to control
shear displacement. Proves stabilizer invariance for the sheared
points and derives lower bounds on weighted degrees and step values.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints scaledCoordWeight)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem base_slots_separated_by_points (hR : LayeredChainIndexLaws K dep τ) :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) fun β => (Sum.inr (β, true) : LayeredIndex K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injective8 h), fun β β' => ?_⟩
  change chainIndex K dep β (scaledCeiling K τ (G.SignedDigitExpansion.slot β)) ≠ _
  exact hR.hChainNeInr β β' _

omit [DecidableEq ι] in
private theorem weight_rows_eq_of_slot_eq (hR : LayeredChainIndexLaws K dep τ) (ω : ι → ℝ≥0) (β : SignedDigitExpansion dep)
    (h : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)) :
    (fun j => (initialWeight2 K dep τ + extendedEndpointWeight K dep τ ω) (base_proof K dep τ (β, false), j)) =
      fun j => (initialWeight2 K dep τ + extendedEndpointWeight K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : extendedEndpointWeight K dep τ ω (base_proof K dep τ (β, false), j) = 0 := (hR.weightSpec3 ω).1 (β, false) j
  change initialWeight2 K dep τ (base_proof K dep τ (β, false), j) + extendedEndpointWeight K dep τ ω (base_proof K dep τ (β, false), j) =
    0 + exceptionRateNNReal K dep τ ω ((β, true), j)
  rw [h₁, hR.hTauSlot β j]
  simp [exceptionRateNNReal, h]

theorem tower_point_shear_reduction : shearDisplacementBoundReduction := by
  intro hInitialBound8 firstConsequence hStageInput slopeControlStep preAux A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := hInitialBound8 K dep τ hK hS
  have L := firstConsequence K hK R.Z (K.indexedBlockRow (LayeredIndex K dep))
  have hSeparate2 := (hStageInput K).1 (LayeredIndex K dep)
  have hloc := R.hCoordFamily.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have hSixLeQPow : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  set top : SignedDigitExpansion dep → LayeredIndex K dep := fun β => base_proof K dep τ (β, false)
  set bot : SignedDigitExpansion dep → LayeredIndex K dep := fun β => Sum.inr (β, true)
  have hsep : SeparatedByPoints top bot := base_slots_separated_by_points hR
  have hTopBotBits : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have hBaseNetwork : K.WittRepresentable R.Z (K.indexedBlockRow _) (initialWeight2 K dep τ + extendedEndpointWeight K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.invLogPow 60 + K.invLogPow 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.hBaseWitness (R.hNetworkFamily ω) h2
  have hModifiedNetwork : K.WittRepresentable R.Z (addRowsWithCoefficients top bot (fun _ => (0 : A.CoordPolynomial)) (K.indexedBlockRow _)) (initialWeight2 K dep τ + extendedEndpointWeight K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.invLogPow 60 + K.invLogPow 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.shearMatrix top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 hBaseNetwork
  have hSeparatedCoords := (hSeparate2.shearMatrix top bot (fun β => z (G.SignedDigitExpansion.slot β)) hsep).2.2 hTopBotBits fun _ => 0
  have hPiComparison : IsAdapted (renameFamily2 g R.Z) (map_mem2 (zShear K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := firstConsequence K hK R.Z (addRowsWithCoefficients top bot (fun _ => (0 : A.CoordPolynomial)) (K.indexedBlockRow (LayeredIndex K dep)))
  have hCarry := L₀.carry R.Z (zShear K dep τ z) _ g _ _ _ 99 1 _ hloc hPiComparison hSeparatedCoords hModifiedNetwork
  have hTranslatedNetwork : K.WittRepresentable R.Z (K.indexedBlockRow _) (initialWeight2 K dep τ + extendedEndpointWeight K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.invLogPow 60 + K.invLogPow 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.shearMatrix top bot _ _ _ _ _ _ hsep fun β => ?_).1 hCarry
    by_cases h : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => tailWeight f l) (weight_rows_eq_of_slot_eq hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, ValueContext.val]
  have hTenPiBound : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((slopeControlStep K hK).2 R.Z (budget K dep) R.hCoordFamily hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := preAux K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ hTenPiBound hTranslatedNetwork hBaseNetwork (by norm_num) (by norm_num) hSixLeQPow
  have one_le := hK.one_le_invLogPow (i := 60) (by norm_num)
  have hActionDistLe : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.invLogPow 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.towerSpan q m ω) (R.towerSpan q m ω) ≤ m * (7 * K.invLogPow 60) := by
    unfold ReductionData4.towerSpan
    rw [← (A.placeData_actOn q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 IntegrableChain.o).1]
    refine ((A.bracket2 q).center_dist_le _ _).trans ?_
    rw [EquivariantModel.actOn_smul, ← EquivariantModel.smul_eq_actOn, MetricCone.dist_smul_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hActionDistLe (Nat.cast_nonneg m)
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hMulLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.xs2.1])
  have hfin : K.L * (7 * K.invLogPow 60) ≤ K.invLogPow 10 * K.J := by
    have e₁ := hK.hundred_mul_invLogPow_le (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.errorBound_pos 73
    have e₃ := ValueContext.Admissible6.L_mul_invLogPow (K := K) 60
    have hIndexJ := hK.j_pos
    calc K.L * (7 * K.invLogPow 60) = 7 * (K.invLogPow 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.invLogPow 73 * K.J := by nlinarith
      _ ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right e₁ hIndexJ.le
  calc Real.log (q : ℕ) * dist (g • R.towerSpan q m ω) (R.towerSpan q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.invLogPow 60)) := mul_le_mul_of_nonneg_left hν hLogQNonneg
    _ = (m * Real.log (q : ℕ)) * (7 * K.invLogPow 60) := by ring
    _ ≤ K.L * (7 * K.invLogPow 60) := mul_le_mul_of_nonneg_right hMulLogLeL (by linarith)
    _ ≤ K.invLogPow 10 * K.J := hfin

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem tagged_scale_log_bounds (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) (hR : LayeredChainIndexLaws K dep τ)
    {R : ReductionData4 K dep τ} {q : Nat.Primes} {m : ℕ} (hg : Good R q m) (l : ι) :
    τ l * K.J ≤ (m * scaledCeiling K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * scaledCeiling K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.tagBounds l
  have hcast : ((m * scaledCeiling K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (scaledCeiling K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have hFirstBound19 := hN.xs2.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.hundred_mul_pow_le_pow (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.Q_pow_thirteen_mul_L
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.Q_pow_mul_div_pow K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.hundred_mul_div_pow_le hN.j_pos.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 60).le
  have hLNonneg : 0 ≤ K.L := hN.L_pos.le
  have hTauNonneg : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hTauLeOne : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRowCountNonneg : (0 : ℝ) ≤ scaledCeiling K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (scaledCeiling K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hBNonneg : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have hLSubANonneg : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hRowCountNonneg, mul_le_mul_of_nonneg_right h3 hLSubANonneg,
      mul_le_of_le_one_left hBNonneg hTauLeOne]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) hTauLeOne
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRowCountNonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hLNonneg,
      mul_le_mul_of_nonneg_right hp hLNonneg]

omit [DecidableEq ι] in
private theorem base_slots_separated_by_points2 (hR : LayeredChainIndexLaws K dep τ) :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) fun β => (Sum.inr (β, true) : LayeredIndex K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injective8 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injective8
    (show base_proof K dep τ (β, false) = base_proof K dep τ (β', true) from h))).2

private theorem abs_coeff_mul_exp_le_exp_budget (hN : K.Admissible6) (hR : LayeredChainIndexLaws K dep τ) {R : ReductionData4 K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Good R q m) {z : ι → K.C → ℤ}
    (hz : HasScaledCoefficientBound K q (fun l => m * scaledCeiling K τ l) 2 z) (β : SignedDigitExpansion dep) (I : K.C) :
    |(z (G.SignedDigitExpansion.slot β) I : ℝ)| * Real.exp (budget K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.hXAux) ≤
      Real.exp (budget K dep (base_proof K dep τ (β, false))) := by
  have hX : budget K dep (Sum.inr (β, true)) = K.hXAux := rfl
  have hW : budget K dep (base_proof K dep τ (β, false)) = K.offset26 + (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L :=
    hR.hLevelStep3 β _ (hR.tagBounds _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have hFirstBound19 := hN.xs2.1
  have hzs := hN.xs2.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) := Nat.cast_nonneg _
  have hQPowLe : ((q : ℕ) : ℝ) ^ (m * scaledCeiling K τ (G.SignedDigitExpansion.slot β)) ≤
      Real.exp ((scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.SignedDigitExpansion.slot β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * scaledCeiling K τ (G.SignedDigitExpansion.slot β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.SignedDigitExpansion.slot β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.hXAux := by linarith [Real.add_one_le_exp K.hXAux]
  calc |(z (G.SignedDigitExpansion.slot β) I : ℝ)| * Real.exp (K.hXAux + 2 * K.x * K.r + K.hXAux)
      ≤ Real.exp K.hXAux * (Real.exp ((scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.hXAux + 2 * K.x * K.r + K.hXAux) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hQPowLe (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.hXAux + (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.hXAux + 2 * K.x * K.r + K.hXAux)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.offset26 + (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem adapted_rename_one_front_slot_zero (hN : K.Admissible6) (Z : LayeredIndex K dep × K.C → IntegerObservable) :
    IsAdapted (renameFamily2 1 Z) (map_mem2 (zShear K dep τ 0) Z) K.π := by
  have e1 : renameFamily2 1 Z = Z := rfl
  have e2 : map_mem2 (zShear K dep τ 0) Z = Z := by
    funext x ω
    simp [map_mem2, zShear, addEmptyColumnMultiples]
  rw [e1, e2]
  simp [IsAdapted, AuxiliaryTheory.PrimeCoordinates.prob, hN.piBound2.1.le]

private theorem adapted_transfer_to_paired_shear (hCompat44 : ShearOperatorLaws K dep τ) {R : ReductionData4 K dep τ} {g : finiteRenamingGroup}
    {z : ι → K.C → ℤ} {p : ℝ} (h : IsAdapted (renameFamily2 g R.Z) (map_mem2 (zShear K dep τ z) R.Z) p) :
    IsAdapted (renameFamily2 g R.F) (map_mem2 (pairedCoordinateShear K dep z) R.F) p := by
  have hProdMapEstimate := ArithmeticCore.E.witt_coordinate_laws.2.2.2.2.1 _ _ _ h
    (fun (α : IsPlaneNorm dep × K.C) v => v (Prod.map (base_proof K dep τ) id α))
  have e : map_mem2 (pairedCoordinateShear K dep z) R.F =
      fun α ω => map_mem2 (zShear K dep τ z) R.Z (Prod.map (base_proof K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (hCompat44.mapComm2 z fun x => R.Z x ω) α).symm
  rw [e]
  exact hProdMapEstimate

theorem exponent_and_renaming_reduction : exponentBoundsReduction := by
  intro hScalingInput hBoundInput hAuxInput A n ι _ _ K dep τ hN hS R q m hg
  have hR := hScalingInput K dep τ hN hS
  have hCompat44 := hBoundInput K dep τ hN hS
  refine ⟨fun l => tagged_scale_log_bounds hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : finiteRenamingGroup, HasScaledCoefficientBound K q (fun l => m * scaledCeiling K τ l) 2 z →
      IsAdapted (renameFamily2 g R.Z) (map_mem2 (zShear K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : HasScaledCoefficientBound K q (fun l => m * scaledCeiling K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hAuxInput K hN).2 R.Z (budget K dep) R.hCoordFamily hR.card.1).2.2
        (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.SignedDigitExpansion.slot β)) (base_slots_separated_by_points2 hR) (abs_coeff_mul_exp_le_exp_budget hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold IsAdapted at hg' ⊢
      exact hg'.trans (by linarith [hN.piBound2.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : IsAdapted (renameFamily2 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (map_mem2 (zShear K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact adapted_rename_one_front_slot_zero hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, adapted_transfer_to_paired_shear hCompat44 key⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

theorem shear_transfer_laws : stabilizerLawsReduction := by
  intro hBaseInput hSeparate2 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hBaseInput K.S P (shearedCoordinateRows K dep z) E hP (((hSeparate2 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.upper_companion P).act.hom h).app Unit ((K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E).step b) =
      (K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E).step b
    rw [← EquivariantModel.actOn_step, ← EquivariantModel.smul_eq_actOn, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.upper_companion P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SubmoduleModel.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.upper_companion P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SubmoduleModel.Hom.app_inf, ihx, ihy]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem expansion_weighted_stage_reduction : weightedDegreeLowerBoundReduction := by
  intro hBaseTransfer hInitialBound8 hInitialConsequence hFiltrationLaws _ slopeControlStep preAux A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hAStep := a.auxiliary_structure_of_components N s t y hN hst hrp
  have hmid : K.TowerSandwichBounds y := (hFiltrationLaws K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hRep := (hBaseTransfer K.S a.F).rep _ _ y _ _ _ hrp.2
  have hScaledRep : K.S.HasModApproxInvariantApprox a.F y (N * K.invLogPow 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hRep
    exact hRep
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hIndexJ := hK.j_pos
  have hLamLowerBound := hK.eventually_one_le_lam
  have hErr10Pos := hK.errorBound_pos 10
  have hErr40Pos := hK.errorBound_pos 40
  have hErr50Pos := hK.errorBound_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.invLogPow 50 := mul_nonneg (Nat.cast_nonneg N) hErr50Pos.le
  have htop := a.top y (N * K.invLogPow 50) hmid he0 hScaledRep
  unfold LocalExpansionData.localFiltrationValue at htop
  have hStageBound := ((slopeControlStep K hK).2 a.F a.finiteBlockFiltration a.hCoordFamily (hInitialBound8 K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_mul_pow_le_pow_nat (show 10 <        59 by norm_num)
  have hGramBound6 := (preAux K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hStageBound hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : norm2 y.centerByFirstMoment ≤ N * (9 / 10 * K.Q * K.lam) + N * K.invLogPow 50 := by
    have hw := ((hInitialConsequence K dep τ hK hS).weightBound11 N s t hst).1
    have := (abs_le.1 hGramBound6).2
    linarith
  have hQe : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_invLogPow_succ 9
  have hPowMulEq : (K.Q : ℝ) ^ 11 * K.invLogPow 50 = K.invLogPow 39 := hK.Q_pow_mul_invLogPow (by norm_num)
  have hInvLogLeLam : K.invLogPow 50 ≤ K.lam := by
    have := hK.errorBound_antitone (show 0 ≤ 50 by norm_num)
    rwa [ValueContext.Admissible6.invLogPow_zero] at this
  have hHundred10 := hK.hundred_mul_invLogPow_le (show 9 < 10 by norm_num)
  have hHundred39 := hK.hundred_mul_invLogPow_le (show 9 < 39 by norm_num)
  have hHundred40 := hK.hundred_mul_invLogPow_le (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hIndexJ.le) (zero_le_one.trans hLamLowerBound)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hLamLowerBound
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hIndexJ.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.invLogPow 10 * K.J * norm2 y.centerByFirstMoment ≤
      K.invLogPow 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.invLogPow 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg hErr10Pos.le hIndexJ.le)
  have a2 : K.invLogPow 10 * K.J * (N * K.invLogPow 50) ≤ K.invLogPow 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.invLogPow 10 * K.J * (N * K.invLogPow 50) = (K.invLogPow 10 * K.J * N) * K.invLogPow 50 := by ring
      _ ≤ (K.invLogPow 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hInvLogLeLam (mul_nonneg (mul_nonneg hErr10Pos.le hIndexJ.le) (Nat.cast_nonneg N))
      _ = K.invLogPow 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.invLogPow 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.invLogPow 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have hProdEq : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.invLogPow 50) =
      K.invLogPow 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hPowMulEq]; ring
  have hMulLe40 : K.invLogPow 40 * K.J ≤ K.invLogPow 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 hErr40Pos.le
  have hMul10Le := mul_le_mul_of_nonneg_right hHundred10 hP0
  have hMul39Le := mul_le_mul_of_nonneg_right hHundred39 hP0
  have hMul40Le := mul_le_mul_of_nonneg_right hHundred40 hP0
  have hMul9Nonneg := mul_nonneg (hK.errorBound_pos 9).le hP0
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem coordinate_bound_assembly : stepValueLowerBoundReduction := by
  intro shift_compat hCoordBounds hShiftedRoot A n ι _ _ K dep τ a hK _ w x b hx hGramBound6 hD
  have hCoordK := hCoordBounds K hK
  have hRootK := hShiftedRoot K hK a.F (K.indexedBlockRow (IsPlaneNorm dep))
  have SL := shift_compat K.S a.F
  obtain ⟨hLCondition, hL2, hLPos2, hLBound2⟩ := hK.ceil_invLogPow_bounds
  set L : ℕ := ⌈K.invLogPow 4⌉₊
  have hx1 : K.HasScaledBounds 1 x := hx.1
  obtain ⟨hfin, hxProp, hxRest⟩ := hx1
  obtain ⟨⟨hrf, hrAux, hrSpec⟩, hrn, -, c, hc1, hcBound, hEstimate⟩ :=
    K.S.additionLawsExistIff.twist.parameter_bounds a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.volume3 hfin hxProp hLPos2
  set r := GrowthScaleModels.UnitIntervalModel.outerFold ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hRAtTwo : K.HasScaledBounds 2 r := by
    unfold ValueContext.HasScaledBounds
    refine ⟨hrf, hrAux.mono (by omega), ?_⟩
    have h0 := hK.D_pos2
    push_cast at hxRest ⊢
    linarith
  have hTwoLeQPowTen : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.Q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have hrMid : K.TowerSandwichBounds r := hCoordK.mid 2 r hRAtTwo hTwoLeQPowTen
  have hFrame := hRootK.shift_compat w x (K.invLogPow 60) 100 1 hx
  have hComp := SL.comp x (K.invLogPow 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (UnitIntervalModel.foldBelow ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (UnitIntervalModel.admissible_fold _ _) (UnitIntervalModel.lipschitz_fold _ _) hFrame
  have hπ := hK.piBound2.1
  have hμ := hK.mu_nonneg
  have hKTen := hK.one_le_lam_pow 10
  have hSTen : K.S.HasModApproxInvariantApprox a.F r (K.invLogPow 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ hComp le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.invLogPow 60) hrMid (hK.errorBound_pos 60).le hSTen
  have hIndexJ := hK.j_pos
  have hLamLowerBound := hK.eventually_one_le_lam
  have hLamJNonneg : 0 ≤ K.lam * K.J := by positivity
  have hQMulInvLogTen : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_invLogPow_succ 9
  have hQPowMulInvLog : (K.Q : ℝ) ^ 11 * K.invLogPow 60 = K.invLogPow 49 := hK.Q_pow_mul_invLogPow (a := 11) (i := 49) (j := 60) rfl
  have hInvLogFourSq : K.invLogPow 4 * K.invLogPow 4 = K.invLogPow 8 * K.lam := ValueContext.Admissible6.invLogPow_mul_invLogPow (K := K) 4 4
  have hInvLogFortyLeNine := hK.hundred_mul_invLogPow_le (i := 9) (j := 40) (by norm_num)
  have hInvLogFortyNineLeNine := hK.hundred_mul_invLogPow_le (i := 9) (j := 49) (by norm_num)
  have hInvLogNineLeEight := hK.hundred_mul_invLogPow_le (i := 8) (j := 9) (by norm_num)
  have hInvLogFourPos := hK.errorBound_pos 4
  have hInvLogTenPos := hK.errorBound_pos 10
  have hInvLogFortyPos := hK.errorBound_pos 40
  have t1 : K.invLogPow 10 * K.J * norm2 r.centerByFirstMoment ≤ K.invLogPow 9 * (K.lam * K.J) := by
    calc K.invLogPow 10 * K.J * norm2 r.centerByFirstMoment ≤ K.invLogPow 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans hGramBound6) (by positivity)
      _ = (K.Q * K.invLogPow 10) * (K.lam * K.J) := by ring
      _ = K.invLogPow 9 * (K.lam * K.J) := by rw [hQMulInvLogTen]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.invLogPow 60 = K.invLogPow 49 * (K.lam * K.J) := by
    rw [← hQPowMulInvLog]; ring
  have hInvLogFortyJLe : K.invLogPow 40 * K.J ≤ K.invLogPow 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hLamLowerBound (mul_nonneg hInvLogFortyPos.le hIndexJ.le)
    nlinarith
  have hInvLogSum : K.invLogPow 49 * (K.lam * K.J) + K.invLogPow 40 * (K.lam * K.J) ≤ K.invLogPow 9 * (K.lam * K.J) := by
    nlinarith
  have hFourMul : 4 * (K.invLogPow 9 * (K.lam * K.J)) ≤ K.invLogPow 8 * (K.lam * K.J) := by nlinarith
  have hDiffLe : -A.localFiltrationValue a.q a.Λ r + A.localFiltrationValue a.q a.Λ x ≤ K.invLogPow 8 * (K.lam * K.J) := by
    have hD' : A.localFiltrationValue a.q a.Λ x ≤ 2 * (K.invLogPow 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hcBound
    linarith [Int.floor_le b]
  · by_contra! hlt
    have hLPos : (0 : ℝ) < L := by exact_mod_cast hLPos2
    have h1 : (L : ℝ) * A.constrainedValue a.q a.Λ (x.step c) < (L : ℝ) * (-(K.invLogPow 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt hLPos
    have h2 : (L : ℝ) * (-(K.invLogPow 4 * K.J)) ≤ K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLCondition (by nlinarith)
    have h3 : K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) = -(K.invLogPow 8 * (K.lam * K.J)) := by
      rw [show K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) = -((K.invLogPow 4 * K.invLogPow 4) * K.J) by ring, hInvLogFourSq]; ring
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
