/- Reading edition
Constructs gradings from finitely supported integer combinations of coordinates and proves
cancellation for homogeneous submodules, equivariance under level transformations, and
compatibility with torus actions.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittCoefficientBoundsPart2
public import P.CoordinateModels.P.PeriodicEigenboundsForGradings
import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
import P.CoordinateModels.S.SupportedCoordinateSubmodulesPart2
import P.Auxiliary.L.LevelSetSquareIntegrability

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates

section Modules
variable {p m : ℕ}
abbrev toFamily2 (v : LevelVector p m) : Condition p m := Submodule.span _ {v}
def levelSet (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : Condition p m := Finsupp.supported _ _ {l | k l = c}
def mapsLevels (g : LinearGroup p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, modularAction g (levelSet p m k c) = levelSet p m k' c
def PositivelyHomogeneous (k : ℕ →₀ ℤ) (N : Condition p m) : Prop := N = ⨆ c, N ⊓ levelSet p m k c
def transvection2 (a : ℕ) (u : LevelVector p m) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem transvection_apply2 (a : ℕ) (u v : LevelVector p m) : transvection2 a u v = v + v a • u.erase a := rfl
theorem transvection_neg_cancel (a : ℕ) (u v : LevelVector p m) : transvection2 a (-u) (transvection2 a u v) = v := by
  simp [transvection_apply2, Finsupp.erase_neg]
def transvectionElem (a : ℕ) (u : LevelVector p m) : LinearGroup p m :=
  ⟨{ transvection2 a u with
      invFun := transvection2 a (-u), left_inv := transvection_neg_cancel a u,
      right_inv := fun v => by simpa using transvection_neg_cancel a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change transvection2 a u _ = _
      simp [transvection_apply2, Finsupp.single_eq_of_ne hl.ne]⟩
theorem transvectionElem_apply (a : ℕ) (u v : LevelVector p m) : (transvectionElem a u).1 v = v + v a • u.erase a := rfl
theorem transvectionElem_add (a : ℕ) (u u' : LevelVector p m) : transvectionElem a (u + u') = transvectionElem a u * transvectionElem a u' :=
  Subtype.ext <| LinearEquiv.ext fun v => by
    simp [transvectionElem_apply, Finsupp.erase_add, smul_add]; abel
theorem transvectionElem_zero (a : ℕ) : transvectionElem a (0 : LevelVector p m) = 1 :=
  Subtype.ext <| LinearEquiv.ext fun v => by simp [transvectionElem_apply]
theorem mem_hyp_one_iff {a : ℕ} {v : LevelVector p m} : v ∈ hyp (1 : LinearGroup p m) a ↔ v a = 0 :=
  SupportedCoordinates.mem_hyp_iff
def eraseCoord (a : ℕ) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def twistedBlock (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : Condition p m :=
  toFamily2 (p ^ i • (basisVector a + s • basisVector b)) ⊔ toFamily2 (p ^ (i + 1) • basisVector b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
def a : LinearGroup p m →* ValPreservingAut (Ω.Sub Unit) := groupAut X.act
theorem action_smul_zeta (g : LinearGroup p m) {N : Condition p m} (h : isTame N) : X.a g • X.ζ N = X.ζ (modularAction g N) :=
  X.hEquivariant g N h
def actGrading (g : LinearGroup p m) (N : GradingRep Ω) : GradingRep Ω := N.map (X.act.hom_preserves_rank g)
theorem action_mul_torus (g : LinearGroup p m) (N : GradingRep Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a g * unitAction2 (N.tor p D t) = unitAction2 ((X.actGrading g N).tor p D t) * X.a g :=
  (groupAut_mul_unitAction _ g _).trans (congrArg (unitAction2 · * X.a g) (Units.ext (N.map_calc _ _)))
theorem stable_limitSmul {g : LinearGroup p m} {N : GradingRep Ω} {y : ℕ → ι → Ω.F} (h : PrimeEventualFamily N p y) :
    PrimeEventualFamily (X.actGrading g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (GradingRep.PrimeFiltrationFamily.map_iff2 _).2 (hD i)
theorem zeta_opposite_of_compl {A A' : Condition p m} (hA : A.FG) (hA' : isCofinite A') (h : IsCompl A A') :
    Filtration2.IsOpposite (X.ζ A) (X.ζ A') :=
  X.additionLawsExistIff.of_equiv2 (.inl hA) (.inr hA') h
def exists_iterated_contraction {A A' : Condition p m} (hA : A.FG) (hA' : isCofinite A') (h : IsCompl A A') : GradingRep Ω :=
  ⟨_, _, X.zeta_opposite_of_compl hA hA' h⟩
theorem complGrading_cancels {A A' N : Condition p m} (hA : A.FG) (hA' : isCofinite A') (h : IsCompl A A') (hN : isTame N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.exists_iterated_contraction hA hA' h).CancelsOnSteps (X.ζ N) :=
  X.additionLawsExistIff.eval_pairing_cancels hA hA' h hN e
theorem zeta_sup_disjoint {N N' : Condition p m} (h : isTame N) (h' : isTame N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' :=
  (X.additionLawsExistIff.zeta_sup_of_disjoint h h' d).symm
private theorem law_eq_of_coord_one {a : ℕ} {v w : LevelVector p m} (hWitness : v a = 1) (hw : w a = 1) :
    (X.ζ (toFamily2 v)).extendedGroupLaw = (X.ζ (toFamily2 w)).extendedGroupLaw :=
  (X.zeta_opposite_of_compl (Submodule.fg_span_singleton v) (SupportedCoordinates.hyp_of_cofinite a)
    (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one hWitness)).symm.extendedGroupLaw.trans
    (X.zeta_opposite_of_compl (Submodule.fg_span_singleton w) (SupportedCoordinates.hyp_of_cofinite a)
      (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one hw)).symm.extendedGroupLaw.symm
theorem law_eq_basis_zero {a : ℕ} {v : LevelVector p m} (h : v a = 1) : (X.ζ (toFamily2 v)).extendedGroupLaw = (X.ζ (toFamily2 (basisVector 0))).extendedGroupLaw := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact X.law_eq_of_coord_one h (by simp)
  exact (X.law_eq_of_coord_one h (w := basisVector 0 + basisVector a) (by simp [Finsupp.single_apply, ha])).trans
    (X.law_eq_of_coord_one (a := 0) (by simp [Finsupp.single_apply, ha, ha.symm]) (by simp))
theorem law_basis_singleton_zero (c : ℝ) : (X.ζ (toFamily2 (basisVector 0))).extendedGroupLaw {c} = 0 :=
  X.additionLawsExistIff.pairSub (.inl (Submodule.fg_span_singleton _)) (fun h0 => by
    have e := X.additionLawsExistIff.normSq_zeta (N := toFamily2 (basisVector 0)) (Submodule.fg_span_singleton _)
    have l : logRelIndex (linearCombo (basisVector 0 : LevelVector p m) (m + 1)) ⊥ = _ := logIndex_primitive_line (basis_isPrimitive 1 0) le_rfl
    simp [linearCombo] at l
    simp [h0, l] at e
    exact e.elim X.additionLawsExistIff.pos.ne' (by positivity)) c
theorem exists_cellDecomposition : ∃ C : MeasureLattice (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (toFamily2 (basisVector l))).step c ∧
      C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c := by
  obtain ⟨C, h, -⟩ := (X.additionLawsExistIff.span_hyp_filtration_relation 1).exists_cellDecomposition
  exact ⟨C, h⟩
def C : MeasureLattice (ℕ → ℝ) (Ω.Sub Unit) := X.exists_cellDecomposition.choose
def _root_.AuxiliaryTheory.CoordinateModels.ratio_scalar_descends (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_ge_coord (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (toFamily2 (basisVector l))).step c :=
  (X.exists_cellDecomposition.choose_spec l c).1
private theorem cell_ge_neg_coord (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.exists_cellDecomposition.choose_spec l c).2
private theorem isL2Measurable_coord (a : ℕ) : IsL2Measurable X.C fun x => x a :=
  ⟨measurable_pi_apply a, MeasureFiltrations.memLp_two_of_cell_eq_step _ (measurable_pi_apply a) (X.cell_ge_coord a)⟩
private theorem sum_zero3 : ratio_scalar_descends 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem ratio_single (a : ℕ) : ratio_scalar_descends (Finsupp.single a 1) = fun x => x a :=
  funext fun x => by simp [ratio_scalar_descends]
private theorem ratio_add (k k' : ℕ →₀ ℤ) : ratio_scalar_descends (k + k') = ratio_scalar_descends k + ratio_scalar_descends k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring
private theorem ratio_smul (c : ℤ) (k : ℕ →₀ ℤ) : ratio_scalar_descends (c • k) = fun x => c * ratio_scalar_descends k x :=
  funext fun x => by simp [ratio_scalar_descends, Finsupp.sum_smul_index, Finsupp.mul_sum, mul_assoc]
private theorem ratio_neg (k : ℕ →₀ ℤ) : ratio_scalar_descends (-k) = -ratio_scalar_descends k :=
  funext fun x => by simp [ratio_scalar_descends, Finsupp.sum_neg_index, Finsupp.sum]
theorem ratio_admissible (k : ℕ →₀ ℤ) : IsL2Measurable X.C (ratio_scalar_descends k) := by
  induction k using Finsupp.induction_linear with
  | zero => rw [sum_zero3]; exact ⟨measurable_zero, .zero⟩
  | add k k' h h' => rw [ratio_add]; exact h.add h'
  | single a c =>
    rw [← Finsupp.smul_single_one, ratio_smul]; exact (ratio_single a ▸ X.isL2Measurable_coord a).mul c
def leftComponent (k : ℕ →₀ ℤ) : GradingRep Ω := ofL2Function (X.ratio_admissible k)
def coordGrading (a : ℕ) : GradingRep Ω := X.leftComponent (Finsupp.single a 1)
private theorem gradingOf_eq {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : ratio_scalar_descends k = f)
    (hf : IsL2Measurable X.C f) : X.leftComponent k = ofL2Function hf := by
  subst e; rfl
private theorem coordGrading_eq_compl (a : ℕ) :
    X.coordGrading a = X.exists_iterated_contraction (Submodule.fg_span_singleton (basisVector a)) (SupportedCoordinates.hyp_of_cofinite a)
      (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one (by simp)) :=
  (X.gradingOf_eq (ratio_single a) (X.isL2Measurable_coord a)).trans (ofL2_eq _ (X.cell_ge_coord a) (X.cell_ge_neg_coord a))
private theorem gradingOf_add (k k' : ℕ →₀ ℤ) :
    (X.leftComponent (k + k')).up = (X.leftComponent k).up ⊞₂ (X.leftComponent k').up ∧
      (X.leftComponent (k + k')).down2 = (X.leftComponent k).down2 ⊞₂ (X.leftComponent k').down2 := by
  have h : (X.ratio_admissible (k + k')).mem.toLp _ =
      (X.ratio_admissible k).mem.toLp _ + (X.ratio_admissible k').mem.toLp _ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, ratio_add]
  exact ⟨(congrArg X.C.level2 h).trans (X.C.filtration_add _ _),
    (congrArg (X.C.level2 <| - ·) h).trans ((congrArg X.C.level2 (neg_add _ _)).trans (X.C.filtration_add _ _))⟩
private theorem gradingOf_zero : (X.leftComponent 0).up = 0 ∧ (X.leftComponent 0).down2 = 0 := by
  have h : (X.ratio_admissible 0).mem.toLp _ = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.2 ((MemLp.coeFn_toLp _).trans (by rw [sum_zero3]))
  exact ⟨(congrArg X.C.level2 h).trans X.C.apply_zero,
    (congrArg (X.C.level2 <| - ·) h).trans ((congrArg X.C.level2 neg_zero).trans X.C.apply_zero)⟩
theorem coordGrading_up (a : ℕ) : (X.coordGrading a).up = X.ζ (toFamily2 (basisVector a)) := congrArg GradingRep.up (X.coordGrading_eq_compl a)
theorem coordGrading_down (a : ℕ) : (X.coordGrading a).down2 = X.ζ (hyp 1 a) := congrArg GradingRep.down2 (X.coordGrading_eq_compl a)
private theorem gradingOf_indicator_aux (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.leftComponent k).up = X.ζ (SupportedCoordinates.co p m s) ∧
      (X.leftComponent k).down2 = X.ζ (SupportedCoordinates.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext fun l => by simp [hk]
    simp [X.gradingOf_zero, X.additionLawsExistIff.bot, X.additionLawsExistIff.top]
  | insert a s ha ih =>
    obtain ⟨u, d⟩ := ih (k := k - Finsupp.single a 1) fun l => by
      simp [hk, Finsupp.single_apply]; split_ifs <;> simp_all
    have w := X.gradingOf_add (k - Finsupp.single a 1) (Finsupp.single a 1)
    have cd :
        Codisjoint (SupportedCoordinates.co p m (s : Set ℕ)ᶜ) (SupportedCoordinates.co p m {a}ᶜ) := by
      rw [codisjoint_iff, ← Finsupp.supported_union, ← Set.compl_inter,
        Set.inter_singleton_eq_empty.2 ha, Set.compl_empty, Finsupp.supported_univ]
    rw [sub_add_cancel, u, d, show X.leftComponent (Finsupp.single a 1) = X.coordGrading a from rfl, coordGrading_up, coordGrading_down, toFamily2,
      SupportedCoordinates.span_basis_eq_supported, SupportedCoordinates.hyp_eq_supported_compl,
      X.additionLawsExistIff.zeta_sup_of_disjoint (.inl (SupportedCoordinates.supported_finset_fg s))
        (.inl (by simpa using SupportedCoordinates.supported_finset_fg {a}))
        (Finsupp.disjoint_supported_supported (Set.disjoint_singleton_right.2 ha)),
      X.additionLawsExistIff.zeta_inf_of_codisjoint (.inr (SupportedCoordinates.supported_of_compl_finite (by simp)))
        (.inr (SupportedCoordinates.supported_of_compl_finite (by simp))) cd,
      ← Finsupp.supported_union, ← Finsupp.supported_inter, ← Set.compl_union, Set.union_singleton,
      ← Finset.coe_insert] at w
    exact w
theorem gradingOf_indicator (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.leftComponent k).up = X.ζ (levelSet p m k 1) ∧ (X.leftComponent k).down2 = X.ζ (levelSet p m k 0) := by
  have e1 : {l | k l = 1} = (s : Set ℕ) := by ext l; by_cases l ∈ s <;> simp [hk, *]
  have e0 : {l | k l = 0} = (s : Set ℕ)ᶜ := by ext l; by_cases l ∈ s <;> simp [hk, *]
  rw [levelSet, levelSet, e1, e0]
  exact X.gradingOf_indicator_aux s hk
theorem base_grading_zero : X.affineLineGrading 0 = X.coordGrading 0 := by
  rw [coordGrading_eq_compl]; exact GradingRep.ext (by simp [TorusOrbits.affineLineGrading, TorusOrbits.exists_iterated_contraction]) rfl
theorem gradingOf_neg (k : ℕ →₀ ℤ) : X.leftComponent (-k) = (X.leftComponent k).neg2 := by
  have h : (X.ratio_admissible (-k)).mem.toLp _ = -(X.ratio_admissible k).mem.toLp _ := by
    rw [← MemLp.toLp_neg, MemLp.toLp_eq_toLp_iff, ratio_neg]
  exact GradingRep.ext (congrArg X.C.level2 h)
    ((congrArg (X.C.level2 <| - ·) h).trans (congrArg X.C.level2 (neg_neg _)))
theorem gradingOf_cancels (k k' : ℕ →₀ ℤ) : (X.leftComponent k).CancelsOnSteps (X.leftComponent k').up ∧ (X.leftComponent k).CancelsOnSteps (X.leftComponent k').down2 :=
  ⟨X.C.filtration_relation _ _, X.C.filtration_relation _ _⟩
private theorem boolIndicator_grading (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((SupportedCoordinates.co p m {l | k l = c}).FG ∧ isCofinite (SupportedCoordinates.co p m {l | k l = c}ᶜ)) ∧
    (X.leftComponent (SupportedCoordinates.indicator2 k c)).up = X.ζ (SupportedCoordinates.co p m {l | k l = c}) ∧
      (X.leftComponent (SupportedCoordinates.indicator2 k c)).down2 = X.ζ (SupportedCoordinates.co p m {l | k l = c}ᶜ) := by
  have fin : {l | k l = c}.Finite :=
    k.finite_support.subset fun l (h : k l = c) => Function.mem_support.2 (h ▸ hc)
  obtain ⟨u, d⟩ := X.gradingOf_indicator_aux fin.toFinset (k := SupportedCoordinates.indicator2 k c) fun l => by
    simp [SupportedCoordinates.bool_indicator_apply k hc]
  rw [fin.coe_toFinset] at u d
  exact ⟨⟨fin.coe_toFinset ▸ SupportedCoordinates.supported_finset_fg _,
    SupportedCoordinates.supported_of_compl_finite (by simpa using fin)⟩, u, d⟩
private def cancellingSubgroup (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.leftComponent k).CancelsOnSteps z}
  zero_mem' := by
    change Filtration2.CancelsOnSteps _ _ z
    rw [X.gradingOf_zero.1, X.gradingOf_zero.2]
    exact fun a => by simp [Filtration2.IsCellSplit]
  add_mem' {k k'} h h' := by
    change Filtration2.CancelsOnSteps _ _ z
    rw [(X.gradingOf_add k k').1, (X.gradingOf_add k k').2]
    exact (X.leftComponent k').of_equiv2.cancels_on_steps_box (X.leftComponent k).of_equiv2 (X.gradingOf_cancels k' k).1 (X.gradingOf_cancels k' k).2 h' h
  neg_mem' {k} h := by
    change (X.leftComponent (-k)).CancelsOnSteps z
    rw [gradingOf_neg]
    exact Filtration2.CancelsOnSteps.symm h
theorem gradingOf_cancels_zeta {k : ℕ →₀ ℤ} {N : Condition p m} (h : isTame N) (e : PositivelyHomogeneous k N) :
    (X.leftComponent k).CancelsOnSteps (X.ζ N) := by
  have mem : ∀ c, SupportedCoordinates.indicator2 k c ∈ X.cancellingSubgroup (X.ζ N) := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [SupportedCoordinates.bool_indicator_zero]; exact zero_mem _
    obtain ⟨⟨fg, cof⟩, u, d⟩ := X.boolIndicator_grading k hc
    change Filtration2.CancelsOnSteps (X.leftComponent _).up (X.leftComponent _).down2 _
    rw [u, d]
    exact X.additionLawsExistIff.eval_pairing_cancels fg cof (SupportedCoordinates.is_compl_supported _) h
      (SupportedCoordinates.eq_level_sup_compl e c)
  rw [← SupportedCoordinates.sum_smul_indicator_eq_self k subset_rfl]
  show _ ∈ X.cancellingSubgroup (X.ζ N)
  exact sum_mem fun c _ => zsmul_mem (mem c) c
theorem gradingOf_compatible (k k' : ℕ →₀ ℤ) (f : ℝ → PrimeFieldClosure p) : (X.leftComponent k).commutesWithCalc ((X.leftComponent k').subst_computed_inputs f) :=
  GradingRep.commutesWithCalc_of_cancels (X.gradingOf_cancels k k').1 (X.gradingOf_cancels k k').2 f
private def equivariantPairs (g : LinearGroup p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.actGrading g (X.leftComponent q.1) = X.leftComponent q.2}
  zero_mem' :=
    GradingRep.ext ((congrArg (X.act.toFiltration3 g) X.gradingOf_zero.1).trans ((X.act.transfer_zero g).trans X.gradingOf_zero.1.symm))
    ((congrArg (X.act.toFiltration3 g) X.gradingOf_zero.2).trans ((X.act.transfer_zero g).trans X.gradingOf_zero.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.actGrading g N = N' → X.act.toFiltration3 g N.up = N'.up := congrArg GradingRep.up
    have down2 : ∀ {N N'}, X.actGrading g N = N' → X.act.toFiltration3 g N.down2 = N'.down2 := congrArg GradingRep.down2
    refine GradingRep.ext ?_ ?_
    · change X.act.toFiltration3 g (X.leftComponent (q.1 + q'.1)).up = (X.leftComponent (q.2 + q'.2)).up
      rw [(X.gradingOf_add _ _).1, (X.gradingOf_add _ _).1, X.act.transfer_add_of_inner_eq, up h, up h']
    · change X.act.toFiltration3 g (X.leftComponent (q.1 + q'.1)).down2 = (X.leftComponent (q.2 + q'.2)).down2
      rw [(X.gradingOf_add _ _).2, (X.gradingOf_add _ _).2, X.act.transfer_add_of_inner_eq, down2 h, down2 h']
  neg_mem' {q} h := by
    change X.actGrading g (X.leftComponent (-q.1)) = X.leftComponent (-q.2)
    rw [gradingOf_neg, gradingOf_neg]
    exact congrArg GradingRep.neg2 h
private theorem boolIndicator_mem_equivariant {g : LinearGroup p m} {k k' : ℕ →₀ ℤ} (h : mapsLevels g k k') (c : ℤ) :
    (SupportedCoordinates.indicator2 k c, SupportedCoordinates.indicator2 k' c) ∈ X.equivariantPairs g := by
  show X.actGrading g _ = _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [SupportedCoordinates.bool_indicator_zero, SupportedCoordinates.bool_indicator_zero]; exact (X.equivariantPairs g).zero_mem
  obtain ⟨⟨f, cf⟩, u, d⟩ := X.boolIndicator_grading k hc
  obtain ⟨-, u', d'⟩ := X.boolIndicator_grading k' hc
  refine GradingRep.ext ?_ ?_
  · change X.act.toFiltration3 g _ = _
    rw [u, u', X.hEquivariant g _ (.inl f)]
    exact congrArg X.ζ (h c)
  · change X.act.toFiltration3 g _ = _
    rw [d, d', X.hEquivariant g _ (.inr cf), SupportedCoordinates.supported_compl_level_eq_iSup, SupportedCoordinates.supported_compl_level_eq_iSup]
    simp only [modularAction, Submodule.map_iSup]
    exact congrArg X.ζ (iSup_congr fun c' => h c')
theorem limitSmul_gradingOf {g : LinearGroup p m} {k k' : ℕ →₀ ℤ} (h : mapsLevels g k k') : X.actGrading g (X.leftComponent k) = X.leftComponent k' := by
  have e : ((k, k') : _ × _) = ∑ c ∈ k.frange ∪ k'.frange,
      c • (SupportedCoordinates.indicator2 k c, SupportedCoordinates.indicator2 k' c) :=
    Prod.ext (by simp [Prod.fst_sum, SupportedCoordinates.sum_smul_indicator_eq_self k Finset.subset_union_left])
      (by simp [Prod.snd_sum, SupportedCoordinates.sum_smul_indicator_eq_self k' Finset.subset_union_right])
  have : (k, k') ∈ X.equivariantPairs g := by
    rw [e]; exact sum_mem fun c _ => zsmul_mem (X.boolIndicator_mem_equivariant h c) c
  exact this
theorem limitSmul_baseGrading {g : LinearGroup p m} (h : modularAction g (hyp 1 0) = hyp 1 0) {u : LevelVector p m}
    (hu : g.1 (basisVector 0) = basisVector 0 + u.erase 0) (v : LevelVector p m) :
    X.actGrading g (X.affineLineGrading v) = X.affineLineGrading (u + g.1 (v.erase 0)) := by
  have m0 : (g.1 (v.erase 0)) 0 = 0 :=
    mem_hyp_one_iff.1 (h ▸ (Submodule.mem_map_of_mem (mem_hyp_one_iff.2 (by simp)) :
      g.1 (v.erase 0) ∈ modularAction g (hyp 1 0)))
  refine GradingRep.ext ?_ ((X.hEquivariant g _ (.inr (SupportedCoordinates.hyp_of_cofinite 0))).trans (congrArg X.ζ h))
  show X.act.toFiltration3 g (X.ζ (.span _ {_})) = X.ζ (.span _ {_})
  rw [X.hEquivariant g _ (.inl (Submodule.fg_span_singleton _)), modularAction, Submodule.map_span,
    Set.image_singleton]
  congr 3
  rw [LinearEquiv.coe_toLinearMap, map_add, hu, Finsupp.erase_add, add_assoc]
  congr 2
  ext l
  rcases eq_or_ne l 0 with rfl | hl <;> simp [*]
theorem baseGrading_cancels (v : LevelVector p m) {N : Condition p m} (h : isTame N) (hN : N ≤ hyp 1 0) :
    (X.affineLineGrading v).CancelsOnSteps (X.ζ N) :=
  X.additionLawsExistIff.cancels_of_le_either (Submodule.fg_span_singleton _) (SupportedCoordinates.hyp_of_cofinite 0)
    (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one (by simp)) h (.inr hN)
variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem bounded_add (h : PrimeEventualFamily (X.leftComponent k) p y) (h' : PrimeEventualFamily (X.leftComponent k') p y) : PrimeEventualFamily (X.leftComponent (k + k')) p y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.gradingOf_eq (ratio_add k k') ((X.ratio_admissible k).add (X.ratio_admissible k')) ▸ add_of_families _ _ (hD.1 i) (hD.2 i)⟩
theorem bounded_neg (h : PrimeEventualFamily (X.leftComponent k) p y) : PrimeEventualFamily (X.leftComponent (-k)) p y := X.gradingOf_neg k ▸ h.neg2
theorem stable_torus_add (h : PrimeEventualFamily (X.leftComponent k) p y) (h' : PrimeEventualFamily (X.leftComponent k') p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (k + k')).tor p D (t i)) • y D i)
      fun D i => unitAction2 ((X.leftComponent k).tor p D (t i) * (X.leftComponent k').tor p D (t i)) • y D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.gradingOf_eq (ratio_add k k') ((X.ratio_admissible k).add (X.ratio_admissible k')) ▸
      tor_add_approx _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem bounded_of_pow_smul {y : Ω.F} (e : ℕ)
    (h : PrimeEventualFamily (X.leftComponent ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => y := by
  have he : ratio_scalar_descends ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * ratio_scalar_descends k x := by
    rw [ratio_smul]; push_cast; rfl
  obtain ⟨c, hc⟩ := h
  refine ⟨c * p ^ e, (((tendsto_sub_atTop_nat e).eventually hc).and (eventually_ge_atTop e)).mono
    fun D hD => ?_⟩
  rw [← Nat.sub_add_cancel hD.2]
  exact fun _ => mul_pow_shift _ (Fact.out : p.Prime).ne_zero e
    (X.gradingOf_eq he ((X.ratio_admissible k).mul _) ▸ hD.1 ())
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
