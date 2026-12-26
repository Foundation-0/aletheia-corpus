/- Reading edition
Proves that lattice expressions evaluate to their geometric counterparts and that reducing
integer shifts modulo pⁿ preserves constraint spaces and relative dimension gains when
depths are bounded by n.
-/

import P.Arithmetic.I.InfiniteDepthLatticeModel
import P.Arithmetic.S.ScaledWittDimensionComparison
import P.CoordinateModels.G.GaussianGeometricPointFromFiltrations
import P.CoordinateModels.A.AffineWeightedWittSystemData
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (GaussianFiltrationData shearFrame pairedLevelWeights shearedFiltration coordLevel weightedGaussianCoordSum coordSum SampleSpace finsetIndicator coordinatesOverSlots StripData GeometricPoint2 measurable_coordSum)

namespace ScaleEvaluation

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L) {F : B → Set Ω}

theorem cell_bi_inter_eq_inf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellUniv
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cellInter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem cell_bi_union_eq_sup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cellUnion _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem le_cell_forall_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_bi_inter_eq_inf C hF]
  simp

theorem cell_exists_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_bi_union_eq_sup C hF]
  simp
end Finite

section Approximation3
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : SampleSpace B)

theorem eval_single_single_eq_lower_unit : weightedGaussianCoordSum (Pi.single β 1) (Pi.single β 1) ω = coordSum ω β := by
  simp [weightedGaussianCoordSum, coordSum, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem eval_zero_single_eq_snd : weightedGaussianCoordSum 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [weightedGaussianCoordSum, Pi.single_apply, apply_ite NNReal.toReal]

theorem ratio_scalar_zero_one_eq_sum_snd : weightedGaussianCoordSum 0 1 ω = ∑ β, (ω β).2 := by
  simp [weightedGaussianCoordSum]

theorem measurable_set_le_lower_unit (a : ℝ) : MeasurableSet {ω : SampleSpace B | a ≤ coordSum ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_coordSum)
theorem measurable_set_snd_nonneg : MeasurableSet {ω : SampleSpace B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end Approximation3

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_of_positive_depths (hι : Nonempty ι) (hCoordinateDependence : ∀ l, 0 < dep l) : Nonempty (SignedDigitExpansion dep) :=
  ⟨⟨(hι.some, 0), hCoordinateDependence hι.some⟩⟩

theorem count_eq_card_filtered_digits (T : Finset ι) : coordinateCountOverSlots dep T = (coordinatesOverSlots dep T).card := by
  unfold coordinateCountOverSlots coordinatesOverSlots SignedDigitExpansion.slot
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem le_M_eval_iff {L : Type} [Lattice L] (s : InfiniteDepthScaling) {V : Type} [Zero V] (f : StageDatum dep V → L)
    (hB : Nonempty (SignedDigitExpansion dep)) (S : L) :
    S ≤ (InfiniteDepthScaling.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (InfiniteDepthScaling.slotCell dep s β).eval f := by
  have hmem : ∀ β : SignedDigitExpansion dep, β ∈ (Finset.univ : Finset (SignedDigitExpansion dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold InfiniteDepthScaling.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [LatticeExpression.le_infList_eval_iff]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : GrowthScaleModels.PrimePowerCombination W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem survives_eq_of_val (y : ι → ZMod (p ^ n)) (E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) :
    survives dep y E = shearFrame (fun β : SignedDigitExpansion dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem wt_eq_pairedLevelWeights (s t : SignedDigitExpansion dep → ℝ≥0) : wt dep (n := n) s t = pairedLevelWeights n (coordLevel dep) s t := rfl

variable {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (σ : ℝ)

include d in
theorem frame_step_eq_geometric_step (x : StageDatum dep (ι → ZMod (p ^ n))) : stageSubspace ζ E σ x =
    d.toGeometricPoint.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold stageSubspace
  rw [survives_eq_of_val, wt_eq_pairedLevelWeights]
  rfl

theorem stage_subspace_zero_eq_cell (s t : SignedDigitExpansion dep → ℝ≥0) (c : ℝ) :
    stageSubspace ζ E σ ⟨0, s, t, c⟩ = d.toGeometricPoint.C.cell {ω | c * σ ≤ weightedGaussianCoordSum s t ω} := by
  rw [frame_step_eq_geometric_step d, ← d.toGeometricPoint.zero_eq_cell]
  congr 1
  funext β
  simp

theorem stage_subspace_eq_cell_le_lower_unit (β : SignedDigitExpansion dep) (α : ℝ) :
    stageSubspace ζ E σ (InfiniteDepthScaling.volume3 dep β α) = d.toGeometricPoint.C.cell {ω | α * σ ≤ coordSum ω β} := by
  simp only [InfiniteDepthScaling.volume3, stage_subspace_zero_eq_cell d, eval_single_single_eq_lower_unit]

theorem stage_subspace_single_eq_cell_nonneg (β : SignedDigitExpansion dep) :
    stageSubspace ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.toGeometricPoint.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [stage_subspace_zero_eq_cell d, eval_zero_single_eq_snd, zero_mul]

variable {σ} {s : InfiniteDepthScaling} {P : StripData} (hB : Nonempty (SignedDigitExpansion dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem eval_M_eq_geometric_M : (InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ) = d.toGeometricPoint.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall_iff d.toGeometricPoint.C (S := S) fun β => (measurable_set_le_lower_unit (B := SignedDigitExpansion dep) β P.A).inter (measurable_set_snd_nonneg β)
  simp only [d.toGeometricPoint.C.cellInter _ _ (measurable_set_le_lower_unit _ _) (measurable_set_snd_nonneg _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [le_M_eval_iff s _ hB]
  simp only [InfiniteDepthScaling.slotCell, LatticeExpression.eval_inf, LatticeExpression.eval_atom, le_inf_iff, stage_subspace_eq_cell_le_lower_unit d, stage_subspace_single_eq_cell_nonneg d, hA]

include hB hA hN hΔ
theorem eval_lower_eq_geometric_lower : (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ) = d.toGeometricPoint.exceptionalCell P := by
  have hMeasExists : MeasurableSet {ω : SampleSpace (SignedDigitExpansion dep) | ∃ β, P.A + P.Δ ≤ coordSum ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_set_le_lower_unit β _
  have hMeasSum : MeasurableSet {ω : SampleSpace (SignedDigitExpansion dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : stageSubspace ζ E σ (InfiniteDepthScaling.cut2 dep s 1 1) = d.toGeometricPoint.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [InfiniteDepthScaling.cut2, stage_subspace_zero_eq_cell d, one_mul, hN]
    congr 1
    ext ω
    simp [weightedGaussianCoordSum]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [InfiniteDepthScaling.CoordPolynomial, LatticeExpression.eval_inf, eval_M_eq_geometric_M d hB hA, GeometricPoint2.exceptionalCell, StripData.exceptionalRegion,
    d.toGeometricPoint.C.cellInter _ _ P.measurableSet_lower_region (hMeasExists.union hMeasSum), d.toGeometricPoint.C.cellUnion _ _ hMeasExists hMeasSum]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_exists_le_iff d.toGeometricPoint.C fun β => measurable_set_le_lower_unit (B := SignedDigitExpansion dep) β (P.A + P.Δ)).symm)
  simp only [LatticeExpression.supList_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, LatticeExpression.eval_atom,
    stage_subspace_eq_cell_le_lower_unit d, cut, scale]

theorem eval_shift_constraint (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (InfiniteDepthScaling.S dep s (.t z T θ)).eval (stageSubspace ζ E σ) =
      d.toGeometricPoint.M P ⊓ d.toGeometricPoint.Y (fun β => ((z β.1.1).val : ℤ)) (finsetIndicator (coordinatesOverSlots dep T)) 0
        ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.toGeometricPoint.exceptionalCell P := by
  have weight : (fun β : SignedDigitExpansion dep => if SignedDigitExpansion.slot β ∈ T then (1 : ℝ≥0) else 0) = finsetIndicator (coordinatesOverSlots dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [finsetIndicator, coordinatesOverSlots, SignedDigitExpansion.slot, h]
  have scale : (coordinateCountOverSlots dep T * s.A - θ * s.N) * σ = (coordinatesOverSlots dep T).card * P.A - θ * P.N := by
    rw [count_eq_card_filtered_digits, hA, hN]; ring
  simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_M_eq_geometric_M d hB hA, eval_lower_eq_geometric_lower d hB hA hN hΔ, frame_step_eq_geometric_step d,
    InfiniteDepthScaling.slotSubsetStageDatum, weight, scale]

theorem eval_weight_constraint (ω : ι → ℝ≥0) (γ : ℝ) :
    (InfiniteDepthScaling.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (stageSubspace ζ E σ) =
      d.toGeometricPoint.M P ⊓ d.toGeometricPoint.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.toGeometricPoint.exceptionalCell P := by
  simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_M_eq_geometric_M d hB hA, eval_lower_eq_geometric_lower d hB hA hN hΔ, InfiniteDepthScaling.cut2,
    stage_subspace_zero_eq_cell d, d.toGeometricPoint.zero_eq_cell, SignedDigitExpansion.slot, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zmod_val_cast_modEq {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem translatedWeight_val_reduce (hCoordinateDependence : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    CoordinateModels.WittPolynomials.translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) w θ =
      CoordinateModels.WittPolynomials.translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
        (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  CoordinateModels.WittPolynomials.vanishing_eq_of_truncate_eq fun l _ =>
    CoordinateModels.WittPolynomials.truncate_integer_family_of_mod_eq (zmod_val_cast_modEq (hCoordinateDependence l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem constraint_space_val_reduce (hCoordinateDependence : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : Constraint ι V) :
    constraintSpace p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = constraintSpace p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (CoordinateModels.WittPolynomials.truncatedAnnihilator p dep _ N)
      (CoordinateModels.WittPolynomials.vanishing_eq_of_truncate_eq fun l _ =>
        CoordinateModels.WittPolynomials.truncate_integer_family_of_mod_eq (zmod_val_cast_modEq (hCoordinateDependence l) _))
  | c ω γ => rfl

theorem relative_dimension_gain_val_reduce (hCoordinateDependence : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : LatticeExpression (Constraint ι V)) :
    relativeDimensionGain p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = relativeDimensionGain p dep N y x x' := by
  have e : constraintSpace p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = constraintSpace p dep N y :=
    funext (constraint_space_val_reduce p dep N hCoordinateDependence y)
  rw [relativeDimensionGain, relativeDimensionGain, e]
end Mirror

end ScaleEvaluation

theorem scale_eval_compat_holds : ScaleEvalCompatibility :=
  ⟨fun d => ScaleEvaluation.eval_M_eq_geometric_M d, fun d => ScaleEvaluation.eval_lower_eq_geometric_lower d, fun d => ScaleEvaluation.eval_shift_constraint d,
    fun d => ScaleEvaluation.eval_weight_constraint d, ScaleEvaluation.translatedWeight_val_reduce⟩
end ArithmeticCore.G
