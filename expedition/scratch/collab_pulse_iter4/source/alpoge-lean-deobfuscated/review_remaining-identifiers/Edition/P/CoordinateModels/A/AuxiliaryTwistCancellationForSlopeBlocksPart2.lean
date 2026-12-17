/- Reading edition
Uses torus-twisted elements, commuting transvections and an auxiliary pair of distinct
indices to cancel extra coordinate-plane blocks, deriving a packed relation for twisted
slope blocks whenever a ≠ b and i ≤ m.
-/

module

public import P.CoordinateModels.I.InverseTorusTranslateApproxPart2
public import P.CoordinateModels.P.PairedShearsActingOnSlopeBlocksPart2
import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : Condition p m} {s q : ZMod (p ^ (m + 1))}

theorem tor_smul_eq_of_cancels {n : GradingRep Ω} {y : Ω.F} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 (n.tor p D t) • y = y :=
  smul_eq_self_of_stab fun a => GradingRep.stab_diagonal (h a) _
theorem inv_tor_smul_eq_of_cancels {n : GradingRep Ω} {y : Ω.F} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact tor_smul_eq_of_cancels h D t⁻¹
theorem smul_inv_tor_eq_limit_smul (g : LinearGroup p m) (n : GradingRep Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • unitAction2 (n.tor p D t)⁻¹ • y = unitAction2 ((X.actGrading g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.action_mul_torus]
theorem smul_inv_tor_of_preserves_grading {g : LinearGroup p m} (h : mapsLevels g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • unitAction2 ((X.leftComponent k).tor p D t)⁻¹ • y = unitAction2 ((X.leftComponent k).tor p D t)⁻¹ • X.a g • y := by
  rw [smul_inv_tor_eq_limit_smul, X.limitSmul_gradingOf h]
theorem preserves_grading_mul {g g' : LinearGroup p m} (h : mapsLevels g k k) (h' : mapsLevels g' k k) : mapsLevels (g * g') k k :=
  fun w => by rw [actOn_mul, h' w, h w]
abbrev pairGrading (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem paired_shear_preserves_pair_grading (h : FourPointHypotheses a b c d) : mapsLevels (pairedShear q a b c d) (pairGrading a c) (pairGrading a c) :=
  preserves_grading_mul (shear_preserves_grading (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (shear_preserves_grading (by simp [Finsupp.single_apply, h.selectedCoordinates, h.quarterMin.symm, h.ad, h.cd]) q)
private theorem transvections_commute_of_distinct (h : FourPointHypotheses a b c d) :
    (transvectionElem a (basisVector b) * transvectionElem c (basisVector d) : LinearGroup p m) = transvectionElem c (basisVector d) * transvectionElem a (basisVector b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply2, transvectionElem_apply, Finsupp.erase_single_ne h.selectedCoordinates, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.quarterMin, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem graded_of_isUnit (h : a ≠ b) (hs : IsUnit s) : X.levelCompatible (Finsupp.single a 1) (twistedBlock i a b s) := by
  obtain ⟨c, d, f⟩ := exists_four_distinct h
  have fg := slopeBlock_fg 0 c d s
  have h1 := ((((TorusOrbits.levelCompatible.of_homogeneous (X := X) (.inl fg) (homogeneous_single_of_le_hyp (slopeBlock_le_hyp f.ac f.ad))).add
    (X.level_zero_unit_block_compatible f.cd hs)).map (paired_shear_preserves_pair_grading (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [erase_pair_pairedShear_slopeBlock f] at h1
  rwa [pairGrading, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def pairGradingTwist (a c : ℕ) (N : Condition p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.F :=
  unitAction2 ((X.leftComponent (pairGrading a c)).tor p D t)⁻¹ • X.ζ N

theorem packed_pair_twist_single_twist (h : FourPointHypotheses a b c d) (hs : IsUnit s) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D x => pairGradingTwist X a c (twistedBlock i a b s) D (t x)) fun D x => X.inverseTorusTranslate i a b s D (t x) := by
  have e := homogeneous_single_of_le_hyp (slopeBlock_le_hyp (i := i) (s := s) h.ac.symm h.quarterMin.symm)
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans ((TorusOrbits.stable_torus_add ((graded_of_isUnit X h.selectedCoordinates hs).weightedColumnBlocks ι)
    ((TorusOrbits.levelCompatible.of_homogeneous (.inl (slopeBlock_fg i a b s)) e).weightedColumnBlocks ι) fun x => (t x)⁻¹).trans
      (UniformGeometricApprox.of_eq2 fun D x => ?_))
  · simp only [pairGradingTwist, map_inv]
  · rw [map_mul, mul_smul, tor_smul_eq_of_cancels (X.gradingOf_cancels_zeta (.inl (slopeBlock_fg i a b s)) e)]
    simp only [TorusOrbits.inverseTorusTranslate, TorusOrbits.coordGrading, map_inv]
theorem paired_shear_smul_eq_single (h : FourPointHypotheses a b c d) (t : (PrimeFieldClosure p)ˣ) :
    X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) • X.inverseTorusTranslate i a b s D t =
      X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b s D t := by
  have g := shear_preserves_grading (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, TorusOrbits.inverseTorusTranslate, TorusOrbits.coordGrading, smul_inv_tor_of_preserves_grading X g, X.action_smul_zeta _ (.inl (slopeBlock_fg _ _ _ _)),
    shear_fix_of_le_hyp _ (slopeBlock_le_hyp h.ac.symm h.quarterMin.symm)]
abbrev AdmissiblePathPair (p : ℕ) [Fact p.Prime] : Type := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1}

theorem packed_paired_shear_twists (h : FourPointHypotheses a b c d) : UniformGeometricApprox p (ι := AdmissiblePathPair p)
    (fun D x => X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) •
      pairGradingTwist X a c (modularAction (pairedShear q a b c d) (twistedBlock 0 c d (-1))) D x.1.1)
    fun D x => pairGradingTwist X a c (modularAction (pairedShear q a b c d) (twistedBlock 0 c d 1)) D x.1.2 := by
  have hTwistSwap : ∀ N D t, pairGradingTwist X c a N D t = pairGradingTwist X a c N D t := fun _ _ _ => by
    simp only [pairGradingTwist, pairGrading, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : AdmissiblePathPair p → (PrimeFieldClosure p)ˣ) =>
    (UniformGeometricApprox.of_eq2 fun D x => hTwistSwap _ _ _).symm.trans (packed_pair_twist_single_twist X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d))).trans ((UniformGeometricApprox.of_eq2 fun D x => by
        rw [transvections_commute_of_distinct h]; exact paired_shear_smul_eq_single X h.symm _).trans
          ((X.complementaryUnitApprox_zero h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans ((r.smul fun _ _ => X.a (pairedShear q a b c d)).trans
    (UniformGeometricApprox.of_eq2 fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← simultaneous_shears_commute h, map_mul _ _ (pairedShear q a b c d), mul_smul]
  all_goals simp only [pairGradingTwist, smul_inv_tor_of_preserves_grading X (paired_shear_preserves_pair_grading h), X.action_smul_zeta _ (.inl (slopeBlock_fg _ _ _ _))]
theorem pair_twist_eq_with_auxiliary_blocks (h : FourPointHypotheses a b c d) (hi : i ≤ m) (t : (PrimeFieldClosure p)ˣ) :
    pairGradingTwist X a c (modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s)) D t ⊞₂
        X.ζ (bracket2 1 c d) =
      pairGradingTwist X a c (twistedBlock i a b s) D t ⊞₂ X.ζ (bracket2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (bracket2 1 c d) := by
  have fg := slopeBlock_fg i a b s
  have e := X.additionLawsExistIff.mod (twistedBlock i a b s ⊔ bracket2 (p ^ (m + 1 - i)) c d) (bracket2 1 c d) (.inl (fg.sup scaledPlane_fg))
    (.inl scaledPlane_fg)
  rw [sup_assoc, sup_eq_right.2 scaledPlane_le_plane, slopeBlock_sup_scaledPlane_inf_plane h, X.zeta_sup_disjoint (.inl fg) (.inl scaledPlane_fg)
    ((isCompl_plane_inf_hyp h.cd).disjoint.symm.mono (le_inf (slopeBlock_le_hyp h.ac.symm h.quarterMin.symm)
      (slopeBlock_le_hyp h.ad.symm h.rowSchedule.symm)) (scaledPlane_le_plane (q := p ^ (m + 1 - i))))] at e
  have e' := X.additionLawsExistIff.mod (modularAction (pairedShear (p ^ i) a b c d) (twistedBlock 0 c d s)) (bracket2 1 c d)
    (.inl ((slopeBlock_fg 0 c d s).map _)) (.inl scaledPlane_fg)
  rw [pairedShear_slopeBlock_sup_plane h, pairedShear_slopeBlock_inf_plane h hi] at e'
  have := congrArg (unitAction2 ((X.leftComponent (pairGrading a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [pairGradingTwist, ValPreservingAut.smul_box, inv_tor_smul_eq_of_cancels (X.gradingOf_cancels_zeta (.inl scaledPlane_fg) (homogeneous_scaledPlane _))] using this
theorem paired_shear_fixes_auxiliary_block (h : FourPointHypotheses a b c d) :
    X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) • X.ζ (bracket2 q c d) = X.ζ (bracket2 q c d) := by
  rw [X.action_smul_zeta _ (.inl scaledPlane_fg), actOn_mul, shear_fix_scaledPlane h.cd, shear_fix_of_le_hyp _ (scaledPlane_le_hyp h.ac h.ad)]
theorem packed_shear_with_auxiliary_blocks (h : FourPointHypotheses a b c d) (hi : i ≤ m) : UniformGeometricApprox p (ι := AdmissiblePathPair p)
    (fun D x => X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b (-1) D x.1.1 ⊞₂
      X.ζ (bracket2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (bracket2 1 c d))
    fun D x => X.inverseTorusTranslate i a b 1 D x.1.2 ⊞₂ X.ζ (bracket2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (bracket2 1 c d) := by
  have z := fun q => UniformGeometricApprox.refl2 (p := p) fun _ (_ : AdmissiblePathPair p) => X.ζ (bracket2 q c d)
  have s₁ := ((packed_pair_twist_single_twist X (i := i) h isUnit_one.neg fun x : AdmissiblePathPair p => x.1.1).smul fun _ _ =>
    X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (packed_pair_twist_single_twist X (i := i) h isUnit_one fun x : AdmissiblePathPair p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans (s₁.trans ((UniformGeometricApprox.of_eq2 fun D x => ?_).trans
    (((packed_paired_shear_twists X (q := p ^ i) h).box (z 1)).trans
      ((UniformGeometricApprox.of_eq2 fun D x => pair_twist_eq_with_auxiliary_blocks X h hi _).trans s₂))))
  · rw [paired_shear_smul_eq_single X h]
  · have e := congrArg (X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) • ·)
      (pair_twist_eq_with_auxiliary_blocks X h hi (s := -1) (D := D) x.1.1)
    simp only [ValPreservingAut.smul_box, paired_shear_fixes_auxiliary_block X h] at e
    exact e.symm
def IsAuxiliaryTwist (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : Condition p m) (n : GradingRep Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.down2 = X.ζ (hyp 1 a) ∧
    x = unitAction2 (n.tor p D t)⁻¹ • X.ζ B

theorem single_twist_is_auxiliary (h : FourPointHypotheses a b c d) (t : (PrimeFieldClosure p)ˣ) : IsAuxiliaryTwist X a c d (X.inverseTorusTranslate i a b s D t) :=
  ⟨_, _, X.coordGrading a, D, t, ⟨span_singleton_fg _, le_inf (basisLine_le_hyp_of_ne (by simp [h.ac])) (basisLine_le_hyp_of_ne (by simp [h.ad]))⟩,
    ⟨slopeBlock_fg i a b s, le_inf (slopeBlock_le_hyp h.ac.symm h.quarterMin.symm) (slopeBlock_le_hyp h.ad.symm h.rowSchedule.symm)⟩,
    X.coordGrading_up a, X.coordGrading_down a, rfl⟩
theorem sheared_twist_is_auxiliary (h : FourPointHypotheses a b c d) (t : (PrimeFieldClosure p)ˣ) :
    IsAuxiliaryTwist X a c d (X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b s D t) := by
  have hm : modularAction (transvectionElem a (basisVector b)) (twistedBlock i a b s) = twistedBlock i a b (s + 1) := by
    simpa using shear_slopeBlock (i := i) h.selectedCoordinates s 1
  refine ⟨modularAction (transvectionElem a (basisVector b)) (toFamily2 (basisVector a)), twistedBlock i a b (s + 1), X.actGrading (transvectionElem a (basisVector b)) (X.coordGrading a), D, t,
    ⟨(span_singleton_fg _).map _, ?_⟩, ⟨slopeBlock_fg _ _ _ _, le_inf (slopeBlock_le_hyp h.ac.symm h.quarterMin.symm)
      (slopeBlock_le_hyp h.ad.symm h.rowSchedule.symm)⟩, ?_, ?_, ?_⟩
  · rw [modularAction_span_singleton]
    exact le_inf (basisLine_le_hyp_of_ne (by simp [transvectionElem_apply, Finsupp.erase_apply, h.ac, h.ac.symm, h.quarterMin]))
      (basisLine_le_hyp_of_ne (by simp [transvectionElem_apply, Finsupp.erase_apply, h.ad, h.ad.symm, h.rowSchedule]))
  · change X.act.toFiltration3 _ (X.coordGrading a).up = _
    rw [X.coordGrading_up, X.hEquivariant _ _ (.inl (span_singleton_fg _))]
  · change X.act.toFiltration3 _ (X.coordGrading a).down2 = _
    rw [X.coordGrading_down, X.hEquivariant _ _ (.inr (cofinite_hyp 1 a)), shear_fix_of_le_hyp _ le_rfl]
  · rw [TorusOrbits.inverseTorusTranslate, smul_inv_tor_eq_limit_smul, X.action_smul_zeta _ (.inl (slopeBlock_fg _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem hyp_inf_hyp_admissible : isCofinite (hyp 1 c ⊓ hyp 1 d : Condition p m) :=
  (cofinite_hyp 1 c).and (cofinite_hyp 1 d)
theorem IsAuxiliaryTwist.eval_pairing_cancels (h : FourPointHypotheses a b c d) (hx : IsAuxiliaryTwist X a c d x) :
    (X.exists_iterated_contraction scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd)).CancelsOnSteps x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, down2, rfl⟩ := hx
  have k := fun N hN e =>
    X.additionLawsExistIff.toIsModularEmbedding.cancels_of_le_either (scaledPlane_fg (q := 1)) hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd) (N := N) hN (.inr e)
  refine GradingRep.commutesWithCalc.eval_pairing_cancels (GradingRep.commutesWithCalc.inv2 (GradingRep.commutesWithCalc_of_cancels (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [down2]
    exact X.additionLawsExistIff.toIsModularEmbedding.cancels_of_ge_either scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd) (.inr (cofinite_hyp 1 a))
      (.inl (scaledPlane_le_hyp h.ac h.ad))
theorem IsAuxiliaryTwist.over (h : FourPointHypotheses a b c d) (hx : IsAuxiliaryTwist X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | compatibleAt 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, down2, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : Condition p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine TorusOrbits.Over.scaleParameter (TorusOrbits.CommutesOver.inv2 (TorusOrbits.CommutesOver.subst_computed_inputs (N := n) ?_ ?_ _))
    (TorusOrbits.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact TorusOrbits.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [down2]
    exact TorusOrbits.Over.zeta (.inr ⟨cofinite_hyp 1 a, (mem_hyp_one_iff (v := basisVector l)).2 (by simp [hl'.2])⟩)
theorem packed_cancel_auxiliary_blocks (h : FourPointHypotheses a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, IsAuxiliaryTwist X a c d (x D l))
    (hy : ∀ D l, IsAuxiliaryTwist X a c d (y D l))
    (r : UniformGeometricApprox p (fun D l => x D l ⊞₂ X.ζ (bracket2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (bracket2 1 c d))
      fun D l => y D l ⊞₂ X.ζ (bracket2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (bracket2 1 c d)) : UniformGeometricApprox p x y := by
  have o := X.zeta_opposite_of_compl scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd)
  have k := X.additionLawsExistIff.toIsModularEmbedding.cancels_of_le_either scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd)
    (N := bracket2 (p ^ (m + 1 - i)) c d) (.inl scaledPlane_fg) (.inl scaledPlane_le_plane)
  obtain ⟨e, he⟩ := UniformGeometricApprox.field_point_ext_of_base_change o (fun D l => o.compatible_box ((hx D l).eval_pairing_cancels h) k)
    (fun D l => o.compatible_box ((hy D l).eval_pairing_cancels h) k) r
  refine ⟨e, he.mono fun D hD l => TorusOrbits.controlled_approx_cancel_finset_lines 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← scaledPlane_eq_iSup_linePoint]
  exact hD l
variable (X) in
theorem commutation_relation (hi : i ≤ m) (h : a ≠ b) : X.ComplementaryUnitApprox i a b := by
  obtain ⟨c, d, f⟩ := exists_four_distinct h
  exact packed_cancel_auxiliary_blocks f hi (fun D l => sheared_twist_is_auxiliary X f _) (fun D l => single_twist_is_auxiliary X f _) (packed_shear_with_auxiliary_blocks X f hi)
end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
