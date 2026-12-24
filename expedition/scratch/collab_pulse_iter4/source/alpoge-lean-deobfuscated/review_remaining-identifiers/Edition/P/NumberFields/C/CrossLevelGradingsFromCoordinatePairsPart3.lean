/- Reading edition
Uses the Boolean embedding into the first two coordinates and the filtration formula for
primitive lines to derive compatible column gradings across levels.
-/

import P.NumberFields.I.IndependentLiftCrossLevelCompatibilityPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace CrossLevelGradingReduction

variable {p : ℕ}

def boolCoordEmbedding : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem boolCoordEmbedding_false : boolCoordEmbedding false = 0 := rfl

@[simp] theorem boolCoordEmbedding_true : boolCoordEmbedding true = 1 := rfl

theorem partition_sum_eq_of_others_top {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • basisVector (boolCoordEmbedding k) : LevelVector p m) = basisVector (boolCoordEmbedding l) := by
  cases l <;> simp

theorem update_basis_coord_form_eq_pair_zero {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => coordForm ι (basisVector (boolCoordEmbedding k) : LevelVector p m)) l
      (coordForm ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • basisVector (boolCoordEmbedding k) : LevelVector p m)) =
      shearedPair (coordForm ι (basisVector 0 : LevelVector p m)) (coordForm ι (basisVector 1 : LevelVector p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [shearedPair, Function.update]

theorem nondegenerate_basis_coord_form_pair [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    Uniform2 (fun ω b => shearedPair (coordForm ι (basisVector 0 : LevelVector p m)) (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) := by
  have h := (coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) 2).comp
    (PrimeCoordinates.uniform_fibers_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [shearedPair, PrimeCoordinates.survives, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem extendedRep_primitive_line_eq_G (S : Scheme2 D) {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : LevelVector p m}
    (hu : IsPrimitive2 u) : S.extendedRep γ lam ι (toFamily2 u) = S.G γ (m + 1) (m + 1) (coordForm ι u) := by
  rw [show toFamily2 u = linearCombo u (m + 1) from (linePoint_full u).symm, S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint hγ hu le_rfl]

end CrossLevelGradingReduction

open CrossLevelGradingReduction in
theorem cross_level_gradings_of_renaming : CrossLevelGradingReduction := by
  intro hOrderBound hz p _ _ W _ D S U lam m hU hI ok o ho ξ hCombined ι targetVar hξ hXi hReductionBound hDepthPos hunif
  classical
  have hShiftNe : ∀ a b, pairIndex p a ι 1 ≠ pairIndex p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := coordForm ι (basisVector 1 : LevelVector p m)
  have hIndepTarget : PrimeCoordinates.Uniform2 targetVar := by
    have := (PrimeCoordinates.nondegenerate_family_iff.1 hunif).1 false
    convert this using 1
    funext ω
    simp [shearedPair]
  obtain ⟨I, hI1, hICond⟩ := hDepthPos
  obtain ⟨h, hConj, hh⟩ := PrimeCoordinates.conj (Z := coordForm ι (basisVector 0 : LevelVector p m)) (Z' := targetVar) (I := insert (pairIndex p m ι 0) I)
    (basis_form_dependsOn_of_mem (Finset.mem_insert_self _ _)) (hICond.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (PrimeCoordinates.Locality.same_law_of_nondegenerate (nondegenerate_of_primitive basisVector_is_basis_image) hIndepTarget)
  have hDisjoint : Disjoint ({pairIndex p m ι 1} : Finset CoordSlot) (insert (pairIndex p m ι 0) I) := by
    simp [hI1, hShiftNe]
  have hX : PrimeCoordinates.rename2 h X = X :=
    PrimeCoordinates.Renaming.rename_eq_of_disjoint hConj hDisjoint.symm (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hNDist, hdn⟩ := hξ.1.2 ι boolCoordEmbedding true (fun k => if k = true then 1 else 0) (by simp)
  rw [update_basis_coord_form_eq_pair_zero] at hN
  have hM := hOrderBound p W (m + 1) (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ _ true N h (nondegenerate_basis_coord_form_pair ι)
    (fun a => (S.scheme_tensor_admissible ok.pf ok.le).hEquivariant _ a h (nondegenerate_basis_coord_form_pair ι)) (fun w a hw => hξ.2.hEquivariant _ w a h (nondegenerate_basis_coord_form_pair ι) hw) hN
  have heq : (fun α => PrimeCoordinates.rename2 h (shearedPair (coordForm ι (basisVector 0 : LevelVector p m)) X 0 α)) = shearedPair targetVar X 0 := by
    funext b ω
    cases b
    · simpa [shearedPair] using congrFun hh ω
    · simpa [shearedPair] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨GradingRep.map (W.hActDim h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hNDist, partition_sum_eq_of_others_top, boolCoordEmbedding_true, extendedRep_primitive_line_eq_G S ok.pf lam ι basisVector_is_basis_image,
      (S.up_symmetric ok.pf le_rfl).eqv h _ (nondegenerate_of_primitive basisVector_is_basis_image)]
    exact congrArg _ hX
  · change h • N.down2 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hConj hDisjoint
  have hIndepLift : PrimeCoordinates.Uniform2 fun ω => PrimeCoordinates.reduce2 p (o + 1) (X ω) := by
    have := (PrimeCoordinates.nondegenerate_family_iff.1 (nondegenerate_coord_reduction hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [shearedPair] using this
  obtain ⟨h', hConjLift, hh'⟩ := PrimeCoordinates.conj (Z := coordForm ι (basisVector 1 : LevelVector p o)) (Z' := fun ω => PrimeCoordinates.reduce2 p (o + 1) (X ω))
    (I := {pairIndex p o ι 1, pairIndex p m ι 1}) (basis_form_dependsOn_of_mem (by simp))
    (fun x y hxy => congrArg (PrimeCoordinates.reduce2 p (o + 1)) (basis_form_dependsOn_of_mem (I := {pairIndex p o ι 1, pairIndex p m ι 1}) (by simp) hxy))
    (PrimeCoordinates.Locality.same_law_of_nondegenerate (nondegenerate_of_primitive basisVector_is_basis_image) hIndepLift)
  have hDisjointPair : Disjoint ({pairIndex p o ι 0} : Finset CoordSlot) {pairIndex p o ι 1, pairIndex p m ι 1} := by
    simp [fun a b => (hShiftNe a b).symm]
  have hFixBaseCoord : PrimeCoordinates.rename2 h' (coordForm ι (basisVector 0 : LevelVector p o)) = coordForm ι (basisVector 0 : LevelVector p o) :=
    PrimeCoordinates.Renaming.rename_eq_of_disjoint hConjLift hDisjointPair.symm (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hNDistFalse, hdnFalse⟩ := hXi.1.2 ι boolCoordEmbedding false (fun k => if k = false then 1 else 0) (by simp)
  rw [update_basis_coord_form_eq_pair_zero] at hN'
  have hM' := hOrderBound p W (o + 1) (S.primePowerCombination (indicatorWeight U) (o + 1)) hCombined _ false N' h' (nondegenerate_basis_coord_form_pair ι)
    (fun a => (S.scheme_tensor_admissible ok.pf ok.le).hEquivariant _ a h' (nondegenerate_basis_coord_form_pair ι))
    (fun w a hw => hXi.2.hEquivariant _ w a h' (nondegenerate_basis_coord_form_pair ι) hw) hN'
  have heq' : (fun α => PrimeCoordinates.rename2 h' (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0 α)) =
      fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair targetVar X 0 b ω) := by
    funext b ω
    cases b
    · simpa [shearedPair] using (congrFun hFixBaseCoord ω).trans (congrFun hReductionBound ω).symm
    · simpa [shearedPair] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨GradingRep.map (W.hActDim h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hNDistFalse, partition_sum_eq_of_others_top, boolCoordEmbedding_false, extendedRep_primitive_line_eq_G S ok.pf lam ι basisVector_is_basis_image,
      (S.up_symmetric ok.pf le_rfl).eqv h' _ (nondegenerate_of_primitive basisVector_is_basis_image), hFixBaseCoord]
  · change h' • N'.down2 = _
    rw [hdnFalse]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hConjLift hDisjointPair

end ArithmeticCore.NumberFields.AuxiliaryEstimates
