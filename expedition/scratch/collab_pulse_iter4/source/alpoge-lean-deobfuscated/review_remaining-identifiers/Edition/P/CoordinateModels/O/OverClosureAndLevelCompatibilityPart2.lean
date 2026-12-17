/- Reading edition
Defines filtrations and operators controlled by a family of blocks under all
dimension-preserving maps, shows closure properties, and proves level compatibility of
weight gradings survives addition, sums, projections and intersections with hyperplanes.
-/

module

public import P.CoordinateModels.C.CoordinateGradingsAndEquivariancePart2
import P.CoordinateModels.P.PrimePowerIdealsAndCyclicSubmodulesPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
def Over (𝒩 : Set (Condition p m)) (x : Ω.F) : Prop :=
  ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapFilt h (X.ζ N))) → n.CancelsOnSteps (mapFilt h x)
def CommutesOver (𝒩 : Set (Condition p m)) (φ : Compatibility Ω) : Prop :=
  ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapFilt h (X.ζ N))) → n.commutesWithCalc (liftEndo Φ φ)
variable {X} {𝒩 otherSet : Set (Condition p m)} {x y : Ω.F} {φ ψ : Compatibility Ω} {c : ℝ}
theorem Over.zeta {N : Condition p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hN => hN N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ hΦ n hN => by
  rw [mapFilt, FiniteRankModel.isoTransfer_add]; exact n.of_equiv2.compatible_box (h M Φ hΦ n hN) (h' M Φ hΦ n hN)
theorem Over.topPath : X.Over 𝒩 0 := fun _ Φ hΦ n _ => by
  rw [mapFilt, FiniteRankModel.isoTransfer_zero, ← MetricCone.zero_smul2 n.up]; exact n.of_equiv2.compatible_smul n.of_equiv2.compatible_left 0
theorem Over.scaleParameter {u : (Compatibility Ω)ˣ} (hu : X.CommutesOver 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (unitAction2 u • x) :=
  fun M Φ hΦ n hN => by rw [mapFilt_unitAction]; exact (hu M Φ hΦ n hN).eval_pairing_cancels (h M Φ hΦ n hN)
theorem CommutesOver.one2 : X.CommutesOver 𝒩 1 := fun _ _ _ _ _ _ => by rw [map_one]; exact .one_right _
theorem CommutesOver.mul (h : X.CommutesOver 𝒩 φ) (h' : X.CommutesOver 𝒩 ψ) : X.CommutesOver 𝒩 (φ * ψ) :=
  fun M Φ hΦ n hN => by rw [map_mul]; exact (h M Φ hΦ n hN).mul (h' M Φ hΦ n hN)
theorem CommutesOver.inv2 {u : (Compatibility Ω)ˣ} (h : X.CommutesOver 𝒩 u.1) : X.CommutesOver 𝒩 u⁻¹.1 :=
  fun M Φ hΦ n hN => GradingRep.commutesWithCalc.inv2 (u := Units.map (liftEndo Φ).toMonoidHom u) (h M Φ hΦ n hN)
theorem CommutesOver.subst_computed_inputs {N : GradingRep Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.down2) (f : ℝ → PrimeFieldClosure p) :
    X.CommutesOver 𝒩 (N.subst_computed_inputs f) := fun M Φ hΦ n hN => by
  rw [N.map_calc hΦ]; exact GradingRep.commutesWithCalc_of_cancels (m := N.map hΦ) (h M Φ hΦ n hN) (h' M Φ hΦ n hN) f
private theorem weight_grading_up_add (k k' : ℕ →₀ ℤ) : (X.leftComponent (k + k')).up = (X.leftComponent k).up ⊞₂ (X.leftComponent k').up := by
  have e : ratio_scalar_descends (k + k') = ratio_scalar_descends k + ratio_scalar_descends k' :=
    funext fun _ => by simp [ratio_scalar_descends, Finsupp.sum_add_index', add_mul]
  unfold TorusOrbits.leftComponent ofL2Function
  dsimp only
  rw [← MeasureLattice.filtration_add, ← MemLp.toLp_add]
  exact congrArg _ (MemLp.toLp_congr _ _ (.of_forall (congrFun e)))
private theorem weight_grading_up_zero : (X.leftComponent 0).up = 0 := by
  have e : ratio_scalar_descends (0 : ℕ →₀ ℤ) = 0 := funext fun _ => by simp [ratio_scalar_descends]
  unfold TorusOrbits.leftComponent ofL2Function
  dsimp only
  rw [MemLp.toLp_congr (X.ratio_admissible 0).mem MemLp.zero (.of_forall (congrFun e)), MemLp.toLp_zero,
    MeasureLattice.apply_zero]
private def weightsOverSubgroup (X : TorusOrbits m Ω κ) (𝒩 : Set (Condition p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.leftComponent k).up ∧ X.Over 𝒩 (X.leftComponent (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, weight_grading_up_zero]; exact ⟨.topPath, .topPath⟩
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, neg_add, weight_grading_up_add, weight_grading_up_add]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem weight_grading_over_of_support {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → toFamily2 (basisVector l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.leftComponent k).up ∧ X.Over 𝒩 (X.leftComponent k).down2 := by
  have hk : k ∈ weightsOverSubgroup X 𝒩 := by
    rw [← Finsupp.sum_single k]
    refine (weightsOverSubgroup X 𝒩).sum_mem fun l hl => ?_
    rw [← Finsupp.smul_single_one]
    obtain ⟨h1, h2⟩ := h l (Finsupp.mem_support_iff.1 hl)
    refine zsmul_mem (?_ : _ ∧ _) _
    rw [X.gradingOf_neg]
    show X.Over 𝒩 (X.coordGrading l).up ∧ X.Over 𝒩 (X.coordGrading l).down2
    rw [X.coordGrading_up, X.coordGrading_down]; exact ⟨.zeta h1, .zeta h2⟩
  exact ⟨hk.1, by simpa [X.gradingOf_neg, GradingRep.neg2] using hk.2⟩

private theorem exists_line_cancellation_grading (X : TorusOrbits m Ω κ) (g : LinearGroup p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M),
      (∀ N ∈ {N | compatibleAt g l N}, n.CancelsOnSteps (mapFilt h (X.ζ N))) ∧
      ∀ {N : Condition p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | compatibleAt g l N} x →
        n.CancelsOnSteps (mapFilt h (x ⊞₂ X.ζ N)) ∧
        mapFilt h (x ⊞₂ X.ζ (N ⊔ linearCombo (PrimeCoordinates.survives g l) j)) = mapFilt h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, hΦ, o, of_equiv2, eval_pairing_cancels⟩ := X.hExistsOpposite g l j hj
  let n : GradingRep M := ⟨_, o, of_equiv2⟩
  have off : ∀ N ∈ {N | compatibleAt g l N}, n.CancelsOnSteps (mapFilt hΦ (X.ζ N)) := fun N hN => eval_pairing_cancels N (.inr hN)
  refine ⟨M, Φ, hΦ, n, off, fun {N x} hN hN' hx =>
    ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ hΦ n off, ?_⟩⟩
  rw [X.zeta_sup_disjoint (.inl hN) (.inl (linePoint_fg _ _)) (CoordinateSplitting.disjoint_linePoint_of_le_hyp hN' j)]
  simp only [mapFilt, FiniteRankModel.isoTransfer_add]
  exact (n.of_equiv2.box_add_assoc (hx M Φ hΦ n off) (off N (.inl ⟨hN, hN'⟩))).symm
section depth5
variable {g : LinearGroup p m} {l j : ℕ} (hj : j ≤ m + 1) {N : Condition p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | compatibleAt g l N} x) (hy : X.Over {N | compatibleAt g l N} y)
include hj hN hN' hx hy
theorem controlled_approx_cancel_line
    (h : ControlledApprox (x ⊞₂ X.ζ (N ⊔ linearCombo (PrimeCoordinates.survives g l) j)) (y ⊞₂ X.ζ (N ⊔ linearCombo (PrimeCoordinates.survives g l) j)) c) :
    ControlledApprox (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, -, e⟩ := exists_line_cancellation_grading X g l hj
  rw [← approx_mapFilt_iff hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (approx_mapFilt_iff hΦ).1 (h.field_point_ext_of_base_change n.of_equiv2 (e hN hN' hx).1 (e hN hN' hy).1)
theorem is_eigen_cancel_line (hφ : X.CommutesOver {N | compatibleAt g l N} φ)
    (h : IsEigen φ (x ⊞₂ X.ζ (N ⊔ linearCombo (PrimeCoordinates.survives g l) j))
      (y ⊞₂ X.ζ (N ⊔ linearCombo (PrimeCoordinates.survives g l) j)) c) :
    IsEigen φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, off, e⟩ := exists_line_cancellation_grading X g l hj
  rw [← eigen_mapFilt_iff hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (eigen_mapFilt_iff hΦ).1
    (h.field_point_ext_of_base_change n.of_equiv2 (e hN hN' hx).1 (e hN hN' hy).1 (GradingRep.commutesWithCalc_iff.1 (hφ M Φ hΦ n off)).2)
end depth5
theorem controlled_approx_cancel_finset_lines (g : LinearGroup p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | compatibleAt g l N} x) (hy : ∀ l ∈ s, X.Over {N | compatibleAt g l N} y)
    (h : ControlledApprox (x ⊞₂ X.ζ (⨆ l ∈ s, linearCombo (PrimeCoordinates.survives g l) (j l)))
      (y ⊞₂ X.ζ (⨆ l ∈ s, linearCombo (PrimeCoordinates.survives g l) (j l))) c) :
    ControlledApprox x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.additionLawsExistIff.bot] using h
  | insert l s hl ih =>
    have hl' := Finset.mem_insert_self l s
    have sub {P : ℕ → Prop} (hP : ∀ a ∈ insert l s, P a) : ∀ a ∈ s, P a :=
      fun a ha => hP a (Finset.mem_insert_of_mem ha)
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (sub hj) (sub hx) (sub hy) (controlled_approx_cancel_line (hj l hl') ?_ ?_ (hx l hl') (hy l hl') h)
    · exact Submodule.fg_biSup _ _ fun a _ => linePoint_fg _ _
    · exact iSup₂_le fun a ha =>
        (CoordinateSplitting.linePoint_le_span _ _).trans (CoordinateSplitting.basisLine_le_hyp_of_ne g fun e => hl (e ▸ ha))

variable (X) in
def levelCompatible (k : ℕ →₀ ℤ) (B : Condition p m) : Prop := PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => X.ζ B
namespace levelCompatible
variable {k k' : ℕ →₀ ℤ} {B B' : Condition p m}
theorem of_homogeneous (h : isTame B) (e : PositivelyHomogeneous k B) : X.levelCompatible k B := PrimeEventualFamily.of_cancels fun _ _ => X.gradingOf_cancels_zeta h e
theorem add (h : X.levelCompatible k B) (h' : X.levelCompatible k' B) : X.levelCompatible (k + k') B := bounded_add h h'
theorem of_scalar (e : ℕ) (h : X.levelCompatible ((p ^ e : ℤ) • k) B) : X.levelCompatible k B := bounded_of_pow_smul e h
theorem map {g : LinearGroup p m} (hg : mapsLevels g k k') (hB : isTame B) (h : X.levelCompatible k B) : X.levelCompatible k' (modularAction g B) := by
  have hActionRelation := X.stable_limitSmul (g := g) h
  simp only [X.limitSmul_gradingOf hg, X.action_smul_zeta g hB] at hActionRelation
  exact hActionRelation
theorem sup2 (hB : isTame B) (hB' : isTame B') (d : Disjoint B B') (h : X.levelCompatible k B) (h' : X.levelCompatible k B') :
    X.levelCompatible k (B ⊔ B') := by
  rw [levelCompatible, X.zeta_sup_disjoint hB hB' d]; exact h.box h'
private theorem swap {A : Condition p m} (n : GradingRep Ω) (hn : n.up = X.ζ A) (hA : isTame A) (hB : isTame B)
    (hB' : isTame B') (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (eval_pairing_cancels : n.CancelsOnSteps (X.ζ B'))
    (up : (X.leftComponent k).CancelsOnSteps n.up)
    (stabilizer_proj_eq_of_cond_indep : n.CancelsOnSteps (X.leftComponent k).up ∧ n.CancelsOnSteps (X.leftComponent k).down2) (h : X.levelCompatible k B) : X.levelCompatible k B' := by
  obtain ⟨c, hc⟩ := h.box (PrimeEventualFamily.of_cancels fun _ _ => up)
  have e : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by
    rw [hn, X.additionLawsExistIff.mod _ _ hB hA, X.additionLawsExistIff.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => GradingRep.PrimeFiltrationFamily.field_point_ext_of_base_change eval_pairing_cancels stabilizer_proj_eq_of_cond_indep.1 stabilizer_proj_eq_of_cond_indep.2 (e ▸ hD i)⟩
private theorem erase_of_sup_coordinate_line {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ toFamily2 (basisVector a))
    (h : X.levelCompatible k (B ⊔ B')) :
    X.levelCompatible (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := CoordinateSplitting.eq_linePoint_of_le_span line
  have e : k + Finsupp.single a (-k a) = k.erase a := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := e ▸ h.add (of_homogeneous (.inl (hB.sup (linePoint_fg _ _)))
    (CoordinateSplitting.homogeneous_single_of_split off line (-k a)))
  have w := weight_grading_over_of_support (X := X) (𝒩 := {N | compatibleAt 1 a N}) (k := k.erase a) fun l hl =>
    CoordinateSplitting.other_basisLine_hyp_compatible fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf hCond => ?_⟩
  simpa only [zero_box] using is_eigen_cancel_line (g := 1) hj hB off .topPath .topPath (.subst_computed_inputs w.1 w.2 f)
    (by rw [zero_box]; exact hD i f hf hCond)
theorem proj (hB : B.FG) (a : ℕ) (h : X.levelCompatible k B) : X.levelCompatible (k.erase a) (B.map (eraseCoord a)) := by
  have line : (toFamily2 (basisVector a) : Condition p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ toFamily2 (basisVector a)) ⊓ hyp 1 a).FG := fg_of_le (hB.sup line) inf_le_left
  have adm : isTame ((B ⊔ toFamily2 (basisVector a)) ⊓ hyp 1 a ⊔ B ⊓ toFamily2 (basisVector a)) :=
    .inl (fg.sup (fg_of_le hB inf_le_left))
  have hc := CoordinateSplitting.isCompl_basisLine_hyp (p := p) (m := m) a
  rw [CoordinateSplitting.map_erase_eq_sup_inf_hyp]
  refine erase_of_sup_coordinate_line fg inf_le_right (B' := B ⊓ toFamily2 (basisVector a)) inf_le_right ?_
  exact swap (X.coordGrading a) (X.coordGrading_up a) (.inl line) (.inl hB) adm (CoordinateSplitting.split_sup_eq_sup hc B)
    (CoordinateSplitting.split_inf_eq_inf hc B)
    (X.gradingOf_cancels_zeta adm (CoordinateSplitting.homogeneous_single_of_split inf_le_right inf_le_right 1)) (X.gradingOf_cancels k _).1
    (X.gradingOf_cancels _ k) h
theorem inf2 (hB : B.FG) (a : ℕ) (h : X.levelCompatible k B) : X.levelCompatible (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := fg_of_le hB inf_le_left
  have adm : isTame (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ toFamily2 (basisVector a)) :=
    .inl (fg.sup (fg_of_le (Submodule.fg_span_singleton _) inf_le_right))
  have hc := (CoordinateSplitting.isCompl_basisLine_hyp (p := p) (m := m) a).symm
  refine erase_of_sup_coordinate_line fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ toFamily2 (basisVector a)) inf_le_right ?_
  refine swap (X.coordGrading a).neg2 (X.coordGrading_down a) (.inr (cofinite_hyp 1 a)) (.inl hB) adm ?_ ?_
    (X.gradingOf_cancels_zeta adm (CoordinateSplitting.homogeneous_single_of_split inf_le_right inf_le_right 1)).symm
    (X.gradingOf_cancels k _).2
    ⟨(X.gradingOf_cancels _ k).1.symm, (X.gradingOf_cancels _ k).2.symm⟩ h
  all_goals rw [sup_comm (B ⊓ hyp 1 a)]
  exacts [CoordinateSplitting.split_sup_eq_sup hc B, CoordinateSplitting.split_inf_eq_inf hc B]
theorem weightedColumnBlocks (h : X.levelCompatible k B) (ι : Type) : PrimeEventualFamily (X.leftComponent k) p fun _ (_ : ι) => X.ζ B :=
  h.comp fun _ _ => ()
end levelCompatible
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
