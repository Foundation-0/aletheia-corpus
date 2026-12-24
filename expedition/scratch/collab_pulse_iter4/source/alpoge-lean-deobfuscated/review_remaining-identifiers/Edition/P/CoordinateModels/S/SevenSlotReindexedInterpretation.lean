/- Reading edition
Reindexes the seven slot Witt coordinate family as signed digit expansions, transfers
nondegeneracy, and shows evaluating stage subspaces under this reindexing recovers the
interpreted cells of the geometric point.
-/

module

public import P.CoordinateModels.G.GaussianLawOfShearedFiltration
public import P.CoordinateModels.A.AffineWeightedSystemSetup
public import P.CoordinateModels.L.LatticeExpressionsAndStageDataPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : GrowthScaleModels.PrimePowerCombination W n}
  {κ : ℝ}

private def toSevenSlotCoord (n : ℕ) :
    SignedDigitExpansion n → CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)
  | none => CoordinateModels.WittPolynomials.lastSlotCoordinate n
  | some q => CoordinateModels.WittPolynomials.firstSixCoordinate q

private theorem toSevenSlotCoord_val (β : SignedDigitExpansion n) : (toSevenSlotCoord n β).1 = (β.slot, β.depth3) := by
  cases β <;> rfl
private theorem bijective_toSevenSlotCoord (n : ℕ) : Function.Bijective (toSevenSlotCoord n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [toSevenSlotCoord_val, toSevenSlotCoord_val] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [SignedDigitExpansion.slot, SignedDigitExpansion.depth3, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [CoordinateModels.WittPolynomials.sevenSlotDepth] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [CoordinateModels.WittPolynomials.sevenSlotDepth, hl] using hk⟩),
    Subtype.ext (by rw [toSevenSlotCoord_val]; rfl)⟩
theorem exists_sevenSlotCoord_equiv (n : ℕ) :
    ∃ e : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) ≃ SignedDigitExpansion n,
    ∀ β, (e β).slot = β.1.1 ∧ (e β).depth3 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijective_toSevenSlotCoord n)).symm, fun β => ?_⟩
  have h := toSevenSlotCoord_val ((Equiv.ofBijective _ (bijective_toSevenSlotCoord n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (bijective_toSevenSlotCoord n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def sevenSlotEquiv (n : ℕ) : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) ≃ SignedDigitExpansion n :=
  (exists_sevenSlotCoord_equiv n).choose
theorem sevenSlotEquiv_slot (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) :
    (sevenSlotEquiv n β).slot = β.1.1 :=
  ((exists_sevenSlotCoord_equiv n).choose_spec β).1
theorem sevenSlotEquiv_level (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) :
    (sevenSlotEquiv n β).depth3 = β.1.2 :=
  ((exists_sevenSlotCoord_equiv n).choose_spec β).2
def reindexSevenSlotFrame (E : IsPlaneNorm n → SampleDomain → ZMod (p ^ n)) :
    CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) × Bool → SampleDomain → ZMod (p ^ n) :=
  fun q => E (sevenSlotEquiv n q.1, q.2)
private def pairedSevenSlotEquiv (n : ℕ) :
    CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) × Bool ≃ IsPlaneNorm n :=
  (sevenSlotEquiv n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem nondegenerate_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → SampleDomain → ZMod (p ^ n)} (h : Uniform2 fun ω α => E α ω) :
    Uniform2 fun ω α => E (i α) ω :=
  h.comp (uniform_fibers_equiv (i.symm.arrowCongr (Equiv.refl _)))
theorem nondegenerate_reindexSevenSlotFrame {E : IsPlaneNorm n → SampleDomain → ZMod (p ^ n)} (h : Uniform2 fun ω α => E α ω) :
    Uniform2 fun ω α => reindexSevenSlotFrame E α ω :=
  nondegenerate_reindex (pairedSevenSlotEquiv n) h
theorem sevenSlot_level_lt (hn : 0 < n) (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) :
    coordLevel _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold CoordinateModels.WittPolynomials.sevenSlotDepth at h
  split_ifs at h <;> omega
theorem exists_coord_index_of_slot (hn : 0 < n) (l : Fin 7) :
    ∃ β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < CoordinateModels.WittPolynomials.sevenSlotDepth n l
  unfold CoordinateModels.WittPolynomials.sevenSlotDepth
  split_ifs <;> omega
theorem sevenSlot_coords_nonempty (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := exists_coord_index_of_slot hn l
  exact ⟨β, by simp [coordinatesOverSlots, hl]⟩
private theorem slot_count_eq_card (T : Finset (Fin 7)) :
    sevenSlotCoordinateCount n T = (coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).card := by
  unfold sevenSlotCoordinateCount coordinatesOverSlots
  refine Finset.card_equiv (sevenSlotEquiv n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← sevenSlotEquiv_slot ((sevenSlotEquiv n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem le_cell_forall_iff2 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.cell_iInter fun k => hq (e k), le_iInf_iff, he.forall]
private theorem cell_exists_le_iff2 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.cell_iUnion fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section Approximation3
variable (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n))
  (ω : logT (CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)))

private theorem single_comp_sevenSlotEquiv :
    (Pi.single (sevenSlotEquiv n β) 1 : SignedDigitExpansion n → ℝ≥0) ∘ sevenSlotEquiv n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (sevenSlotEquiv n).injective.eq_iff]
private theorem weighted_sum_single_both : ratio_scalar_descends (Pi.single β 1) (Pi.single β 1) ω = lowerUnit ω β := by
  rw [ratio_scalar_descends, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [lowerUnit]
private theorem weighted_sum_single_right : ratio_scalar_descends 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [ratio_scalar_descends, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem weighted_sum_zero_one : ratio_scalar_descends 0 1 ω = ∑ β, (ω β).2 := by
  simp [ratio_scalar_descends]
end Approximation3

variable {E : IsPlaneNorm n → SampleDomain → ZMod (p ^ n)}
  (d : GaussianFiltrationData ζ κ (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (reindexSevenSlotFrame E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem reindex_shift_eq_shearFrame (y : CoordinateFamily (ZMod (p ^ n))) (E : IsPlaneNorm n → SampleDomain → ZMod (p ^ n)) :
    survives y E ∘ pairedSevenSlotEquiv n = shearFrame (fun β => ((y β.1.1).val : ℤ)) (reindexSevenSlotFrame E) := by
  funext ⟨β, b⟩
  cases b <;> simp [survives, shearFrame, reindexSevenSlotFrame, pairedSevenSlotEquiv, sevenSlotEquiv_slot]
include d in
theorem frame_step_eq_geometric_step (x : StageDatum (CoordinateFamily (ZMod (p ^ n))) n) : stageSubspace ζ E σ x =
    d.interp.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ sevenSlotEquiv n) (x.t ∘ sevenSlotEquiv n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (pairedSevenSlotEquiv n).symm.toEmbedding _ (d.nondegenerate_shearFrame _) fun q hq => (hq ⟨pairedSevenSlotEquiv n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← reindex_shift_eq_shearFrame x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, pairedLevelWeights, pairedSevenSlotEquiv, coordLevel, ← sevenSlotEquiv_level]
private theorem zero_shift_step_eq_cell (s t : SignedDigitExpansion n → ℝ≥0) (c : ℝ) :
    stageSubspace ζ E σ ⟨0, s, t, c⟩ = d.interp.C.cell {ω | c * σ ≤ ratio_scalar_descends (s ∘ sevenSlotEquiv n) (t ∘ sevenSlotEquiv n) ω} := by
  rw [frame_step_eq_geometric_step d, ← d.interp.zero_eq_cell]
  congr 1
  funext β
  simp
private theorem volume_step_eq_coord_sum_cell (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n))
    (α : ℝ) :
    stageSubspace ζ E σ (InfiniteDepthScaling.volume3 n (sevenSlotEquiv n β) α) = d.interp.C.cell {ω | α * σ ≤ lowerUnit ω β} := by
  rw [InfiniteDepthScaling.volume3, zero_shift_step_eq_cell d, single_comp_sevenSlotEquiv]
  simp only [weighted_sum_single_both]
private theorem right_single_step_eq_nonneg_cell (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) :
    stageSubspace ζ E σ ⟨0, 0, Pi.single (sevenSlotEquiv n β) 1, 0⟩ = d.interp.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [zero_shift_step_eq_cell d, single_comp_sevenSlotEquiv]
  simp only [Pi.zero_comp, zero_mul, weighted_sum_single_right]
private theorem measurableSet_coord_sum_ge (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n))
    (a : ℝ) :
    MeasurableSet {ω : logT _ | a ≤ lowerUnit ω β} :=
  measurableSet_le measurable_const (by unfold lowerUnit; fun_prop)
private theorem measurableSet_second_nonneg (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) :
    MeasurableSet {ω : logT _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : InfiniteDepthScaling} {P : AuxiliaryEstimateParameters} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem eval_M_eq_geometric_M : (s.M n).eval (stageSubspace ζ E σ) = d.interp.M P := by
  have key : ∀ β, stageSubspace ζ E σ (InfiniteDepthScaling.volume3 n (sevenSlotEquiv n β) s.A) ⊓ stageSubspace ζ E σ
      ⟨0, 0, Pi.single (sevenSlotEquiv n β) 1, 0⟩ =
      d.interp.C.cell {ω | P.A ≤ lowerUnit ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [volume_step_eq_coord_sum_cell d, right_single_step_eq_nonneg_cell d, ← d.interp.C.cellInter _ _ (measurableSet_coord_sum_ge β _) (measurableSet_second_nonneg β), hA]
    rfl
  have := (sevenSlotEquiv n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold GeometricPoint2.M AuxiliaryEstimateParameters.admissibleRegion
  rw [le_cell_forall_iff2 _ ?_]
  · simp only [InfiniteDepthScaling.M, LatticeExpression.le_infList_eval_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, LatticeExpression.eval_inf, LatticeExpression.eval_atom, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((sevenSlotEquiv n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((sevenSlotEquiv n).symm b)
  exact fun β => (measurableSet_coord_sum_ge β _).inter (measurableSet_second_nonneg β)
include hA hN hΔ
theorem eval_lower_eq_geometric_lower : (s.CoordPolynomial n).eval (stageSubspace ζ E σ) = d.interp.CoordPolynomial P := by
  have := (sevenSlotEquiv n).nonempty
  have hCellEq : stageSubspace ζ E σ (s.cut2 n 1 1) = d.interp.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [InfiniteDepthScaling.cut2, zero_shift_step_eq_cell d, hN, one_mul]
    congr 1; ext ω; simp [ratio_scalar_descends]
  have hvol : ∀ β, stageSubspace ζ E σ (InfiniteDepthScaling.volume3 n (sevenSlotEquiv n β) (s.A + s.ε * s.N)) =
      d.interp.C.cell {ω | P.A + P.Δ ≤ lowerUnit ω β} := fun β => by
    rw [volume_step_eq_coord_sum_cell d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [InfiniteDepthScaling.CoordPolynomial, LatticeExpression.eval_inf, eval_M_eq_geometric_M d hA, GeometricPoint2.CoordPolynomial, AuxiliaryEstimateParameters.exceptionalRegion,
    d.interp.C.cellInter _ _ P.measurableSet_lower_region (.union ?_ ?_), d.interp.C.cellUnion _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [LatticeExpression.supList_eval_le_iff, sup_le_iff, cell_exists_le_iff2 _ fun β => measurableSet_coord_sum_ge β (P.A + P.Δ)]
    simp only [LatticeExpression.eval_atom, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      hCellEq, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((sevenSlotEquiv n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => measurableSet_coord_sum_ge β _)
theorem eval_shift_constraint (z : CoordinateFamily (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (stageSubspace ζ E σ) =
    d.interp.M P ⊓ d.interp.Y (fun β => ((z β.1.1).val : ℤ)) (ratIndicator (coordinatesOverSlots _ T)) 0
      ((coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).card * P.A - θ * P.N) ⊔ d.interp.CoordPolynomial P := by
  rw [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_M_eq_geometric_M d hA, eval_lower_eq_geometric_lower d hA hN hΔ,
    InfiniteDepthScaling.slotSubsetStageDatum, frame_step_eq_geometric_step d]
  refine congrArg (d.interp.M P ⊓ · ⊔ d.interp.CoordPolynomial P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [ratIndicator, coordinatesOverSlots, sevenSlotEquiv_slot])
    | (dsimp only; rw [slot_count_eq_card, hA, hN]; ring)
theorem eval_weight_constraint (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (stageSubspace ζ E σ) =
    d.interp.M P ⊓ d.interp.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.interp.CoordPolynomial P := by
  rw [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_M_eq_geometric_M d hA, eval_lower_eq_geometric_lower d hA hN hΔ,
    InfiniteDepthScaling.cut2, frame_step_eq_geometric_step d]
  refine congrArg (d.interp.M P ⊓ · ⊔ d.interp.CoordPolynomial P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [sevenSlotEquiv_slot])
    | (dsimp only; rw [hN]; ring)
end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
