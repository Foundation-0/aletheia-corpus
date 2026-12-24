/- Reading edition
Shows the pencil matrix with entries 6 and 2 is invertible modulo prime powers, produces a
base generator matching standard input coordinates, and establishes the saturated
filtration properties of the shifted lift.
-/

module

public import P.AuxiliaryBounds.S.ShearSwapGeneratorsAndRouteSlots
public import P.AuxiliaryBounds.B.BranchWeightsOnZeroTwoThreePoints
public import P.AuxiliaryBounds.P.PencilFibreInterpolationLifts

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (finsetBoxSum_pair controlled_approx_symm controlled_trans)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (ConjugationLimitExt supportFiberLimit_zero shift_eq_of_le_partition)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ}

theorem slot_compression_zero_val_cast (c : ZMod p) : slotCompression p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [slotCompression, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem slot_compression_zero_one : slotCompression p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, slot_compression_zero_val_cast]
theorem reduce_coeffs_add (a b : PrimePowerCoordSpace p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b := by
  exact Finsupp.ext fun l => digit_zero_add (a l) (b l)
theorem reduce_coeffs_smul (c : ZMod (p ^ (j + 1))) (a : PrimePowerCoordSpace p j) : reduceCoeffs (c • a) = slotCompression p 0 c • reduceCoeffs a := by
  exact Finsupp.ext fun l => digit_zero_mul c (a l)
theorem independent_survives (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduceCoeffs (basisImage g a), reduceCoeffs (basisImage g b)] := by
  obtain ⟨linearAction, -, hb, -⟩ := exists_surjective_group_reduction (p := p) (n := j)
  have := (linearIndependent_single_pair (p := p) h).map' (linearAction g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduce_coeffs_basis]
theorem reduce_coeffs_survives_ne_zero (g : LinearGroup p j) (a : ℕ) : reduceCoeffs (basisImage g a) ≠ 0 := by
  simpa using (independent_survives g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem even_form_determined_by_pair_of_mem {g : LinearGroup p j} {a b : ℕ} {x : PrimePowerCoordSpace p j} (h : x ∈ SubFamily g {a, b}) :
    determinedBy (evenForm x) (pair2 (evenForm (basisImage g a)) (evenForm (basisImage g b))) := by
  simp only [SubFamily, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : evenForm (basisImage g a) ω = evenForm (basisImage g a) ω' := congrArg Prod.fst e
  have e₂ : evenForm (basisImage g b) ω = evenForm (basisImage g b) ω' := congrArg Prod.snd e
  simp only [evenForm, linear_form_add, linear_form_smul] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev residueLift3 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def baseMatrix2 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, residueLift3 j (6 : ZMod p); 1, residueLift3 j (2 : ZMod p)]
theorem is_unit_lift_six_sub_lift_two (h : WindowBounds p η l) : IsUnit (residueLift3 j (6 : ZMod p) - residueLift3 j (2 : ZMod p)) := by
  rw [isUnit_iff_digit_zero_ne_zero]
  intro z
  have e := digit_zero_add (p := p) (residueLift3 j (6 : ZMod p) - residueLift3 j (2 : ZMod p)) (residueLift3 j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, slot_compression_zero_val_cast, slot_compression_zero_val_cast] at e
  exact four_ne_zero2 h (by linear_combination e)
theorem is_unit_base_matrix (h : WindowBounds p η l) : IsUnit (baseMatrix2 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, baseMatrix2, Matrix.det_fin_two_of]
  convert (is_unit_lift_six_sub_lift_two (j := j) h).neg using 1
  ring
structure Base (g : LinearGroup p j) : Prop where
  hSix8 : basisImage g 0 + residueLift3 j (6 : ZMod p) • basisImage g 1 = basisVector 0
  two : basisImage g 0 + residueLift3 j (2 : ZMod p) • basisImage g 1 = basisVector 1
  sp : SubFamily g {0, 1} = SubFamily 1 {0, 1}

theorem exists_base (h : WindowBounds p η l) : ∃ g : LinearGroup p j, Base g := by
  obtain ⟨u, hu⟩ := is_unit_lift_six_sub_lift_two (j := j) h
  set sixCoeff := residueLift3 j (6 : ZMod p)
  set c2 := residueLift3 j (2 : ZMod p)
  obtain ⟨Y, hYEqScaledDiff⟩ : ∃ Y : PrimePowerCoordSpace p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (basisVector 0 - basisVector 1) := ⟨_, rfl⟩
  have hY : (sixCoeff - c2) • Y = basisVector 0 - basisVector 1 := by rw [hYEqScaledDiff, smul_smul, ← hu, Units.mul_inv, one_smul]
  have hBasisSubAddCancel := sub_add_cancel (basisVector 0 : PrimePowerCoordSpace p j) (sixCoeff • Y)
  have e2 : basisVector 0 - sixCoeff • Y + c2 • Y = basisVector 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![reduceCoeffs (basisVector 0 - sixCoeff • Y + sixCoeff • Y), reduceCoeffs (basisVector 0 - sixCoeff • Y + c2 • Y)] := by
    rw [hBasisSubAddCancel, e2, reduce_coeffs_basis, reduce_coeffs_basis]; exact linearIndependent_single_pair zero_ne_one
  rw [reduce_coeffs_add, reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_smul, slot_compression_zero_val_cast, slot_compression_zero_val_cast] at w
  obtain ⟨g, hSurvivesZero, g1⟩ := LinearCombinations.exists_basis_images_of_independent_reductions (a := basisVector 0 - sixCoeff • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : basisVector 0 ∈ SubFamily (1 : LinearGroup p j) {0, 1} := survives_mem_subFamily 1 (by simp)
  have e1 : basisVector 1 ∈ SubFamily (1 : LinearGroup p j) {0, 1} := survives_mem_subFamily 1 (by simp)
  have hYMem : Y ∈ SubFamily (1 : LinearGroup p j) {0, 1} := hYEqScaledDiff ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have hSurvivesSumEqBasis : basisImage g 0 + sixCoeff • basisImage g 1 = basisVector 0 := by rw [hSurvivesZero, g1]; exact hBasisSubAddCancel
  have s2 : basisImage g 0 + c2 • basisImage g 1 = basisVector 1 := by rw [hSurvivesZero, g1]; exact e2
  have m : ∀ c, basisImage g 0 + c • basisImage g 1 ∈ SubFamily g {0, 1} := fun c =>
    add_mem (survives_mem_subFamily g (by simp)) (Submodule.smul_mem _ c (survives_mem_subFamily g (by simp)))
  refine ⟨g, hSurvivesSumEqBasis, s2, subFamily_eq_of_mutual_mem ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨hSurvivesZero ▸ sub_mem e0 (Submodule.smul_mem _ _ hYMem), g1 ▸ hYMem⟩
  · exact ⟨by show basisVector 0 ∈ SubFamily g {0, 1}; rw [← hSurvivesSumEqBasis]; exact m _,
      by show basisVector 1 ∈ SubFamily g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : LinearGroup p j} (hg : Base g)
include hg
theorem input_coord_zero_eq_linear_combo_six : evenBasisForm p j 0 = fun ω => evenForm (basisImage g 0) ω + residueLift3 j (6 : ZMod p) * evenForm (basisImage g 1) ω := by
  funext ω
  show evenForm (basisVector 0) ω = _
  rw [← hg.hSix8]
  simp only [evenForm, linear_form_add, linear_form_smul]
theorem input_coord_one_eq_linear_combo_two : evenBasisForm p j 1 = fun ω => evenForm (basisImage g 0) ω + residueLift3 j (2 : ZMod p) * evenForm (basisImage g 1) ω := by
  funext ω
  show evenForm (basisVector 1) ω = _
  rw [← hg.two]
  simp only [evenForm, linear_form_add, linear_form_smul]
theorem stepIntegral_eq_zero : ratio_scalar_descends (baseMatrix2 p j 0) ![evenForm (basisImage g 0), evenForm (basisImage g 1)] = evenBasisForm p j 0 := by
  rw [hg.input_coord_zero_eq_linear_combo_six]
  funext ω
  simp [ratio_scalar_descends, baseMatrix2, Fin.sum_univ_two]
theorem base_matrix_second_row_eq_input_coord_one : ratio_scalar_descends (baseMatrix2 p j 1) ![evenForm (basisImage g 0), evenForm (basisImage g 1)] = evenBasisForm p j 1 := by
  rw [hg.input_coord_one_eq_linear_combo_two]
  funext ω
  simp [ratio_scalar_descends, baseMatrix2, Fin.sum_univ_two]
theorem of_determined : determinedBy (pair2 (evenForm (basisImage g 0)) (evenForm (basisImage g 1))) (evenBasisPair p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), basisImage g l ∈ SubFamily (1 : LinearGroup p j) {0, 1} := fun l hl =>
    hg.sp ▸ survives_mem_subFamily g hl
  intro ω ω' e
  exact Prod.ext (even_form_determined_by_pair_of_mem (m 0 (by simp)) ω ω' e) (even_form_determined_by_pair_of_mem (m 1 (by simp)) ω ω' e)
theorem pencil_line_six_eq_single_zero : pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg reduceCoeffs hg.hSix8
  have d : slotCompression p 0 (residueLift3 j (6 : ZMod p)) = 6 := slot_compression_zero_val_cast _
  rw [reduce_coeffs_add, reduce_coeffs_smul, d, reduce_coeffs_basis] at e
  exact e
theorem pencil_line_two_eq_single_one : pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg reduceCoeffs hg.two
  have d : slotCompression p 0 (residueLift3 j (2 : ZMod p)) = 2 := slot_compression_zero_val_cast _
  rw [reduce_coeffs_add, reduce_coeffs_smul, d, reduce_coeffs_basis] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem nondegenerate_pair_swap_assoc2 {a : SampleDomain → Γ} {b : SampleDomain → Δ} {c : SampleDomain → Θ} (h : Uniform2 (pair2 (pair2 a b) c)) :
    Uniform2 (pair2 b (pair2 a c)) := by
  exact nondegenerate_comp_bijective h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem box_sum_add_eq_of_partition_bound [W.IsDense] [AddCommGroup Γ] {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • partitionValue W E) {L A : SampleDomain → Γ} {Y : SampleDomain → Δ} (h : Uniform2 (pair2 (pair2 L Y) A))
    {y : W.M.F}
    (hN : InFixedPolar y) (hy : Invariant2 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • partitionValue W A = (y ⊞₂ x L) ⊞₂ ϱ • partitionValue W A := by
  obtain ⟨hLeftPairNondeg, hFiltered, i⟩ := nondegenerate_pair_iff.1 h
  have hL := (nondegenerate_pair_iff.1 hLeftPairNondeg).1
  have hLIndepA : Indep L A := i.mono (fst_factors_through_pair L Y) fun _ _ e => e
  have iY := (nondegenerate_pair_iff.1 (nondegenerate_pair_swap_assoc2 h)).2.2
  have hScaledPair : Invariant2 (pair2 L A) (ϱ • partitionValue W A) :=
    ((stabilizer_fixed_closed_subcone A).1.smul ϱ _ (partitionElement_fixedByStabilizer hFiltered.1)).mono (snd_factors_through_pair L A)
  rw [← (dist_box_and_assoc_of_indep iY hN hy ((hx.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left (nondegenerate_pair_iff.2
      ⟨hL, hFiltered, hLIndepA⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) hScaledPair).2,
    ← (dist_box_and_assoc_of_indep iY hN hy ((hx.perm_apply_eq_of_fixes_torsion hL).mono (fst_factors_through_pair L A)) hScaledPair).2,
    (shift_eq_of_le_partition hx hle hL hLIndepA fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem smul_shifted_step_box_partition_eq_self [W.IsDense] {x y : (SampleDomain → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (lx : Le x fun E => ϱ • partitionValue W E) (ly : Le y fun E => ϱ • partitionValue W E)
    {E₁ E₂ A : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 (pair2 E₁ E₂) A)) {τ : RenamingGroup}
    (t₁ : rename2 τ E₁ = fun ω => E₁ ω + A ω) (t₂ : rename2 τ E₂ = E₂) (tA : rename2 τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (component2 x y E₁ E₂ v ⊞₂ ϱ • partitionValue W A) = component2 x y E₁ E₂ v ⊞₂ ϱ • partitionValue W A := by
  obtain ⟨u, hFiltered, i⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨l, c, -⟩ := nondegenerate_shear (p := p) u v
  obtain ⟨hLNondeg, hYNondeg, -⟩ := nondegenerate_pair_iff.1 l
  rw [smul_box2, smul_comm τ ϱ, smul_partitionElement τ hFiltered.1, tA, component2, smul_box2, hx.eqv τ _ hLNondeg, hy.eqv τ _ hYNondeg]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact box_sum_add_eq_of_partition_bound hy.eqv ly hE (hx.outputNode _ hLNondeg) (hx.eqv.perm_apply_eq_of_fixes_torsion hLNondeg)
  | coe s =>
    have t : rename2 τ (projectiveForm (p := p) E₁ E₂ s) = fun ω => projectiveForm (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show rename2 τ (projectiveCompanion (p := p) E₁ E₂ s) = _ from t₂, box_comm (x _), box_comm (x _)]
    exact box_sum_add_eq_of_partition_bound hx.eqv lx (nondegenerate_pair_iff.2 ⟨l, hFiltered, i.mono c fun _ _ e => e⟩)
      (hy.outputNode _ hYNondeg) (hy.eqv.perm_apply_eq_of_fixes_torsion hYNondeg)
end Shift

variable {D : WeightedSupportData W} {G : DigitFamily W j}
structure SaturatedFiltration (O : GrowthLiftData D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : Invariant2 (evenBasisPair p j 0 1) u
  eventually_matches_growth_apply : IsEventualGramLift G 1 (constantWeight {0, 1} c) u
  inducedMap : O.inducedMap u = c • (O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) u (degree4 D η l j c a (evenBasisForm p j 0) ⊞₂ degree4 D η l j c a' (evenBasisForm p j 1))
  shift : ∃ τ : RenamingGroup, rename2 τ (evenBasisForm p j 0) = (fun ω => evenBasisForm p j 0 ω + evenBasisForm p j 2 ω) ∧
    rename2 τ (evenBasisForm p j 1) = (fun ω => evenBasisForm p j 1 ω + evenBasisForm p j 2 ω) ∧ rename2 τ (evenBasisForm p j 2) = evenBasisForm p j 2 ∧
    τ • (c • partitionValue W (evenBasisForm p j 2) ⊞₂ u) = c • partitionValue W (evenBasisForm p j 2) ⊞₂ u

theorem nondegenerate_pair_input_var_coord_two : Uniform2 (pair2 (evenBasisPair p j 0 1) (evenBasisForm p j 2)) := by
  exact ((generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one).pair2 (generalPosition_evenBasisForm 2)
    (by simp [pairDigitIndices, evenDigitIndex_inj])).exists_uniform_multiplier_of_lifts
variable [W.IsDense] (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G)
include h hG
theorem box_sum_eq_graph_subgroup_pair (g : LinearGroup p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b) = O.inducedMap (basisLiftSum G g {a, b}) := by
  rw [basisLiftSum, finsetBoxSum_pair hab,
    O.map_box2 h hG (GrowthLiftData.eventually_matches_growth_up h hG g a).mem_hom_iff_intertwines (GrowthLiftData.eventually_matches_growth_up h hG g b).mem_hom_iff_intertwines]
variable {O}
theorem saturated_of_lift_base {lowerWeight2 upperWeight : ℝ → ℝ≥0} (hb : ThresholdWeightSplit p η l lowerWeight2 upperWeight) {S : Set ℝ} (hS : MeasurableSet S)
    {x : DigitFamily W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : LinearGroup p j} (hg : Base g) :
    SaturatedFiltration O (zeroTwoThreeWeight p l) (S.indicator lowerWeight2) (S.indicator upperWeight) (fibreInterp p (zeroTwoThreePoints p)
      (component2 x (fun E => l.toNNReal • G.up (j + 1) E) (evenForm (basisImage g 0)) (evenForm (basisImage g 1))) (6 : ZMod p)) := by
  have hE := nondegenerate_pair_evenLinearForm g zero_ne_one
  have hy := O.lift_smul_up h hG l.toNNReal
  obtain ⟨hInputNondeg, hTwoNondeg, hInputTwoIndep⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_input_var_coord_two (p := p) (j := j))
  have ind := hInputTwoIndep.mono hg.of_determined fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine Invariant2.mono (fun σ hσ => ?_) hg.of_determined
    rw [smul_fibre_interp]
    exact congrArg (fibreInterp p (zeroTwoThreePoints p) · _) (funext fun v =>
      (fixedByStabilizer_pair_box hx.symmetric2.eqv hy.symmetric2.eqv (nondegenerate_shear hE v).1).mono (nondegenerate_shear hE v).2.1 σ hσ)
  ·
    have fib := IsEventualGramLift.eval2 h hG (g := g) (zeroTwoThreePoints p)
      (fun v _ => (hx.shifted_step_matches_growth_and_map h hG g v).1) (6 : ZMod p)
    refine eventually_matches_growth_of_subfamily_eq h hG hg.sp ?_
    convert fib using 1
    rw [constant_weight_pair zero_ne_one, Finset.sum_const, zeroTwoThreeWeight, card_zeroTwoThree h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.map_fibre_interp h hG g (zeroTwoThreePoints p) (6 : ZMod p),
      hb.saturated_of_lift_base _ O.Z _ _ (independent_survives g zero_ne_one) S hS, hg.pencil_line_six_eq_single_zero, hg.pencil_line_two_eq_single_one,
      box_sum_eq_graph_subgroup_pair O h hG g zero_ne_one, transformed_growth_sum_eq_of_span_eq h hG g 1 {0, 1} {0, 1} hg.sp,
      ← box_sum_eq_graph_subgroup_pair O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.fibre_interp_shifted_step_approx_and_polar2 h hG hE (zeroTwoThreePoints p) (card_zeroTwoThree h).ge (six_not_mem_zeroTwoThreePoints h)).1
    rw [hb.smul_pairedWindowLift_box_endpoint D h hS _ hE, familyResidueSum, finsetBoxSum_split_pair] at n₁
    have n₂ := controlledApprox_unit_matrix D (le_trans (by norm_num) h.hSevenLeP4) hE (is_unit_base_matrix (j := j) h)
      (γ := degreeWeight η l j (zeroTwoThreeWeight p l) (S.indicator lowerWeight2))
      (γ' := degreeWeight η l j (zeroTwoThreeWeight p l) (S.indicator upperWeight))
      (fun i => is_admissible_weight_degree_weight (hb.hp.indicator3 hS) i)
      (fun i => is_admissible_weight_degree_weight (hb.hm.indicator3 hS) i)
    rw [hg.stepIntegral_eq_zero, hg.base_matrix_second_row_eq_input_coord_one] at n₂
    simp only [baseMatrix2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      slot_compression_zero_one, slot_compression_zero_val_cast] at n₂
    have hPrefixBoxDecomp : basePairPrefixSum W j = prefixPartitionSum W (j + 1) (evenForm (basisImage g 0)) ⊞₂ prefixPartitionSum W (j + 1) (evenForm (basisImage g 1)) := by
      have e := (family_prefix_sum_matrix_and_expansion (W := W) (nondegenerate_fin_two_of_pair hE) (baseMatrix2 p j) (is_unit_base_matrix (j := j) h)).1
      have row : (fun α => ratio_scalar_descends (baseMatrix2 p j α) ![evenForm (basisImage g 0), evenForm (basisImage g 1)]) =
          ![evenBasisForm p j 0, evenBasisForm p j 1] := by
        funext α
        fin_cases α
        exacts [hg.stepIntegral_eq_zero, hg.base_matrix_second_row_eq_input_coord_one]
      rw [row, familyResidueSum, familyResidueSum, finsetBoxSum_split_pair, finsetBoxSum_split_pair] at e
      exact e
    rw [hPrefixBoxDecomp]
    exact controlled_trans n₁ (controlled_approx_symm n₂)
  ·
    let τ : RenamingGroup := rho2 _ evenEmbedding (shearMatrix p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : PrimePowerCoordSpace p j, rename2 τ (evenForm a) = fun ω => evenForm a ω + (a 0 + a 1) * evenBasisForm p j 2 ω :=
      fun a => by
        rw [rename_even_linear_form, shearMatrix_apply]
        funext ω
        simp only [evenBasisForm, evenForm, linear_form_add, linear_form_smul]
        ring
    have hLevelAux := is_unit_lift_six_sub_lift_two (j := j) h
    have hCoordSumEq := congrArg (fun v : PrimePowerCoordSpace p j => v 0 + v 1) hg.hSix8
    have k₂ := congrArg (fun v : PrimePowerCoordSpace p j => v 0 + v 1) hg.two
    generalize residueLift3 j (6 : ZMod p) = sixCoeff at hCoordSumEq hLevelAux
    generalize residueLift3 j (2 : ZMod p) = c2 at k₂ hLevelAux
    simp at hCoordSumEq k₂
    have S1 : basisImage g 1 0 + basisImage g 1 1 = 0 := hLevelAux.mul_right_eq_zero.1 (by linear_combination hCoordSumEq - k₂)
    have S0 : basisImage g 0 0 + basisImage g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : rename2 τ (evenBasisForm p j 2) = evenBasisForm p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : fibreInterp p (zeroTwoThreePoints p) (fun _ => l.toNNReal • partitionValue W (evenBasisForm p j 2)) (6 : ZMod p) =
        zeroTwoThreeWeight p l • partitionValue W (evenBasisForm p j 2) := by
      let B := coordinateExpansion evenEmbedding (1 : LinearGroup p j) 2
      have top : B.top W = partitionValue W (evenBasisForm p j 2) := (coordinate_expansion_is_even_linear_form 1 2).top
      have := support_fiber_add_smul p ((zeroTwoThreePoints p).map (embed2 p)) (fun _ => (0 : W.M.F))
        (embed2 p ((6 : ZMod p) : OnePoint (ZMod p))) B.of_equiv2 (fun _ _ => (flat_cancels_on_steps B.of_equiv2).zero)
        (fun _ => l.toNNReal)
      rw [supportFiberLimit_zero, zero_box, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [zero_box] at this
      exact this
    have box := hx.fibre_interp_shifted_step_box_of_indep h hG hE (zeroTwoThreePoints p) ind (fun _ => l.toNNReal • partitionValue W (evenBasisForm p j 2))
      (fun _ _ => (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer hTwoNondeg.1)) (6 : ZMod p)
    rw [K] at box
    rw [box_comm (zeroTwoThreeWeight p l • _), ← box, smul_fibre_interp]
    exact congrArg (fibreInterp p (zeroTwoThreePoints p) · _) (funext (smul_shifted_step_box_partition_eq_self hx.symmetric2 hy.symmetric2 hx.le hy.le
      (nondegenerate_pair_iff.2 ⟨hE, hTwoNondeg, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
