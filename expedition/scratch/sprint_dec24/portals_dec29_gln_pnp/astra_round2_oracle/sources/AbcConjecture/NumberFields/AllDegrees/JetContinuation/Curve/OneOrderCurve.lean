import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.PlaneStatement
import AbcConjecture.Foundations.WittJets.LevelOperators.PlaneCurves.FiberSymmetry

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcFoundations.JetTheory

namespace AbcNumberFields.DegreeFree.Continued.Curve.OneOrderCurve

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

abbrev curve : JetTheory.StrongCurve₂ p Ω :=
  hC p (nodes3 p) (labelsAtZeroOneInfty (X.nl 0).up (PlaneCurves.Phi X 0 1 1) (X.nl 0).dn)

theorem curve_fib (s : OnePoint (Kb p)) : (curve X).fib s = PlaneCurves.wf X 0 1 s := hC_fib p _ _ s

private theorem card_nodes3 : (nodes3 p).card = 3 := by
  classical
  simp [nodes3]

private theorem sum_nodes3 (f : OnePoint (Kb p) → ℝ) :
    ∑ v ∈ nodes3 p, f v = f ((0 : Kb p) : OnePoint (Kb p)) + f ((1 : Kb p) : OnePoint (Kb p)) + f ∞ := by
  classical
  simp [nodes3, Finset.sum_insert, add_assoc]

theorem curve_con_off (t : Kb p) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    nrm (curve X) ^ 2 ≤ (curve X).con (t : Kb p) ((curve X).fib (t : Kb p)) := by
  have hs : ((t : Kb p) : OnePoint (Kb p)) ∉ nodes3 p := by simp [nodes3, ht0, ht1]
  have := strongCurve_contact_bound p (nodes3 p) (labelsAtZeroOneInfty (X.nl 0).up (PlaneCurves.Phi X 0 1 1) (X.nl 0).dn) (by rw [card_nodes3]; norm_num)
    hs 1 (by rw [card_nodes3]; norm_num) one_ne_zero (curve X)
  rw [coneInner_self, NNReal.coe_one, div_one, inv_one, one_smul, ← hC_fib] at this
  exact this


private theorem curve_eq :
    (curve X).con ((0 : Kb p) : OnePoint (Kb p)) (X.nl 0).up + (curve X).con ((1 : Kb p) : OnePoint (Kb p))
        (PlaneCurves.Phi X 0 1 1) + (curve X).con ∞ (X.nl 0).dn - (curve X).dg = nrm (curve X) ^ 2 := by
  have H := (isHarderNarasimhan_strongCurve p (nodes3 p) (labelsAtZeroOneInfty (X.nl 0).up (PlaneCurves.Phi X 0 1 1) (X.nl 0).dn)).eq
  rw [HarderNarasimhan.CurveFiltration.Deg, sum_nodes3, PlaneCurves.labelsAtZeroOneInfty_zero, PlaneCurves.labelsAtZeroOneInfty_one, PlaneCurves.labelsAtZeroOneInfty_infty] at H
  exact H

private theorem curve_con_one_le :
    (curve X).con ((1 : Kb p) : OnePoint (Kb p)) (PlaneCurves.Phi X 0 1 1) ≤ nrm (curve X) ^ 2 := by
  have h := HarderNarasimhan.CurveFiltration.con_le_fib (curve X) ((1 : Kb p) : OnePoint (Kb p)) (PlaneCurves.Phi X 0 1 1)
  have fib : (curve X).fib ((1 : Kb p) : OnePoint (Kb p)) = PlaneCurves.Phi X 0 1 1 := by
    rw [curve_fib]; exact PlaneCurves.wf_one X zero_ne_one
  have n := HarderNarasimhan.CurveFiltration.nrm_fib (curve X) ((1 : Kb p) : OnePoint (Kb p))
  rw [fib] at h n
  rwa [coneInner_self, n] at h

theorem curve_degree_le (hsum : ip (X.nl 0).up (PlaneCurves.wf X 0 1 ((0 : Kb p) : OnePoint (Kb p))) +
      ip (X.nl 0).dn (PlaneCurves.wf X 0 1 ∞) ≤ κ) : (curve X).dg ≤ κ := by
  have e := curve_eq X
  have h0 := HarderNarasimhan.CurveFiltration.con_le_fib (curve X) ((0 : Kb p) : OnePoint (Kb p)) (X.nl 0).up
  have hinf := HarderNarasimhan.CurveFiltration.con_le_fib (curve X) ∞ (X.nl 0).dn
  rw [curve_fib] at h0 hinf
  linarith [curve_con_one_le X]

theorem le_curve_degree (hgen : ∃ a b : Kb p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ nrm (curve X) ^ 2 - ip (PlaneCurves.wf X 0 1 (a : Kb p)) (PlaneCurves.wf X 0 1 (b : Kb p))) :
    κ ≤ (curve X).dg := by
  obtain ⟨a, b, hab, ha0, ha1, hb0, hb1, hk⟩ := hgen
  have fin : (curve X).HasFiniteCurveDegree :=
    (isHarderNarasimhan_strongCurve p (nodes3 p) (labelsAtZeroOneInfty (X.nl 0).up (PlaneCurves.Phi X 0 1 1) (X.nl 0).dn)).fin
  rw [← curve_fib, ← curve_fib] at hk
  have tn := two_nodes p (a := ((a : Kb p) : OnePoint (Kb p))) (b := ((b : Kb p) : OnePoint (Kb p)))
    (by simpa using hab) ((curve X).fib (a : Kb p)) ((curve X).fib (b : Kb p)) fin
  have ca := curve_con_off X a ha0 ha1
  have cb := curve_con_off X b hb0 hb1
  have box := HarderNarasimhan.CurveFiltration.con_box (curve X) ((a : Kb p) : OnePoint (Kb p)) 0
    ((curve X).fib (a : Kb p) ⊞₂ (curve X).fib (b : Kb p))
  rw [HarderNarasimhan.CurveFiltration.con_zero_left, zero_add, box_comm 0, box_zero] at box
  have fibl := HarderNarasimhan.CurveFiltration.con_le_fib (curve X) ((a : Kb p) : OnePoint (Kb p))
    ((curve X).fib (a : Kb p) ⊞₂ (curve X).fib (b : Kb p))
  have self := ConeCalculus.inner_box_self₃ ((curve X).fib (a : Kb p)) ((curve X).fib (b : Kb p))
  have nx : nrm ((curve X).fib (a : Kb p)) = nrm (curve X) := HarderNarasimhan.CurveFiltration.nrm_fib _ _
  have c1 := coneInner_comm (curve X) (HarderNarasimhan.CurveFiltration.cst (HarderNarasimhan.Lev.frob (Kb p) p)
    ((curve X).fib (a : Kb p) ⊞₂ (curve X).fib (b : Kb p)))
  have c2 := coneInner_comm ((curve X).fib (a : Kb p) ⊞₂ (curve X).fib (b : Kb p)) ((curve X).fib (a : Kb p))
  have nx2 : nrm ((curve X).fib (a : Kb p)) ^ 2 = nrm (curve X) ^ 2 := by rw [nx]
  linarith

theorem curve_con_one (hsum : ip (X.nl 0).up (PlaneCurves.wf X 0 1 ((0 : Kb p) : OnePoint (Kb p))) +
      ip (X.nl 0).dn (PlaneCurves.wf X 0 1 ∞) ≤ κ) (hdg : κ ≤ (curve X).dg) :
    nrm (curve X) ^ 2 ≤
      (curve X).con ((1 : Kb p) : OnePoint (Kb p)) ((curve X).fib ((1 : Kb p) : OnePoint (Kb p))) := by
  have e := curve_eq X
  have h0 := HarderNarasimhan.CurveFiltration.con_le_fib (curve X) ((0 : Kb p) : OnePoint (Kb p)) (X.nl 0).up
  have hinf := HarderNarasimhan.CurveFiltration.con_le_fib (curve X) ∞ (X.nl 0).dn
  rw [curve_fib] at h0 hinf
  rw [curve_fib, PlaneCurves.wf_one X zero_ne_one]
  linarith

open Classical in
private def flip : GL (Fin 2) (Kb p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem flip_coe (t : Kb p) : (flip : GL (Fin 2) (Kb p)) • ((t : Kb p) : OnePoint (Kb p)) =
    ((1 - t : Kb p) : OnePoint (Kb p)) := by
  simp [flip, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem flip_infty : (flip : GL (Fin 2) (Kb p)) • (∞ : OnePoint (Kb p)) = ∞ := by
  simp [flip, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem curve_moebius_one_sub
    (hinf : X.a (PlaneCurves.gOne p m 0 1) • PlaneCurves.wf X 0 1 ∞ = PlaneCurves.wf X 0 1 ∞) :
    (curve X).filtrationMobius flip =
      (curve X).hom (X.act.hom (PlaneCurves.gOne p m 0 1)) (X.act.lg (PlaneCurves.gOne p m 0 1) Unit) := by
  refine HarderNarasimhan.CurveFiltration.ext_fib _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [HarderNarasimhan.CurveFiltration.mobius_fib, flip_infty, HarderNarasimhan.CurveFiltration.hom_fib, curve_fib]; exact hinf.symm
  | coe t =>
    rw [HarderNarasimhan.CurveFiltration.mobius_fib, flip_coe, HarderNarasimhan.CurveFiltration.hom_fib, curve_fib, curve_fib]
    exact (PlaneCurves.gOne_wf X zero_ne_one t).symm

open Classical in
private theorem curve_con_zero_eq
    (hinf : X.a (PlaneCurves.gOne p m 0 1) • PlaneCurves.wf X 0 1 ∞ = PlaneCurves.wf X 0 1 ∞) :
    (curve X).con ((0 : Kb p) : OnePoint (Kb p)) ((curve X).fib ((0 : Kb p) : OnePoint (Kb p))) =
      (curve X).con ((1 : Kb p) : OnePoint (Kb p)) ((curve X).fib ((1 : Kb p) : OnePoint (Kb p))) := by
  have e := curve_moebius_one_sub X hinf
  have f0 : (flip (p := p)) • ((0 : Kb p) : OnePoint (Kb p)) = ((1 : Kb p) : OnePoint (Kb p)) := by
    rw [flip_coe, sub_zero]
  have ms := (HarderNarasimhan.CurveFiltration.mobius_spec (curve X) (curve X) ((0 : Kb p) : OnePoint (Kb p))
    ((curve X).fib ((1 : Kb p) : OnePoint (Kb p))) (flip (p := p))).2.2
  have fib : (curve X).fib ((1 : Kb p) : OnePoint (Kb p)) =
      FiniteLengthSystem.mapFiltration₂ (X.act.hom (PlaneCurves.gOne p m 0 1)) (X.act.lg (PlaneCurves.gOne p m 0 1) Unit)
        ((curve X).fib ((0 : Kb p) : OnePoint (Kb p))) := by
    rw [← HarderNarasimhan.CurveFiltration.hom_fib, ← e, HarderNarasimhan.CurveFiltration.mobius_fib, f0]
  rw [f0, e] at ms
  have key : HarderNarasimhan.CurveFiltration.con ((0 : Kb p) : OnePoint (Kb p))
      (FiniteLengthSystem.mapFiltration₂ (X.act.hom (PlaneCurves.gOne p m 0 1)) (X.act.lg (PlaneCurves.gOne p m 0 1) Unit)
        ((curve X).fib ((0 : Kb p) : OnePoint (Kb p))))
      ((curve X).hom (X.act.hom (PlaneCurves.gOne p m 0 1)) (X.act.lg (PlaneCurves.gOne p m 0 1) Unit)) =
      (curve X).con ((0 : Kb p) : OnePoint (Kb p)) ((curve X).fib ((0 : Kb p) : OnePoint (Kb p))) :=
    HarderNarasimhan.CurveFiltration.con_hom _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem inf_one_zero : sp (eA 1 : AA p m) ⊓ sp ((p : ZMod (p ^ (m + 1))) • eA 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : AA p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem inf_one_diag : sp (eA 1 : AA p m) ⊓ sp ((p : ZMod (p ^ (m + 1))) • (eA 0 + eA 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : AA p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem sup_one_diag : sp (eA 1 : AA p m) ⊔ sp ((p : ZMod (p ^ (m + 1))) • (eA 0 + eA 1)) =
    sp (eA 1 : AA p m) ⊔ sp ((p : ZMod (p ^ (m + 1))) • eA 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • eA 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • eA 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • eA 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (eA 0 + eA 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem a_gOne_infty
    (hinf : PlaneCurves.wf X 0 1 ∞ = X.ζ (sp (eA 1)) ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 0))) :
    X.a (PlaneCurves.gOne p m 0 1) • PlaneCurves.wf X 0 1 ∞ = PlaneCurves.wf X 0 1 ∞ := by
  have fg := fun v : AA p m => (Or.inl (Submodule.fg_span_singleton v) : IsAdmissibleModule (sp v))
  rw [hinf, ValuePreservingAut.smul_box, X.a_zeta _ (fg _), X.a_zeta _ (fg _), map_span_singleton₂, map_span_singleton₂, map_smul,
    PlaneCurves.gOne_X zero_ne_one, PlaneCurves.gOne_Y zero_ne_one]
  have neg : sp (-eA 1 : AA p m) = sp (eA 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (eA 1 : AA p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.laws.mod _ _ (fg _) (fg _), X.laws.mod _ _ (fg _) (fg _), inf_one_zero, inf_one_diag, sup_one_diag]

theorem curve_spec
    (hinf : PlaneCurves.wf X 0 1 ∞ = X.ζ (sp (eA 1)) ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 0)))
    (hsum : ip (X.nl 0).up (PlaneCurves.wf X 0 1 ((0 : Kb p) : OnePoint (Kb p))) +
      ip (X.nl 0).dn (PlaneCurves.wf X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : Kb p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ nrm (curve X) ^ 2 - ip (PlaneCurves.wf X 0 1 (a : Kb p)) (PlaneCurves.wf X 0 1 (b : Kb p))) :
    (curve X).HasFiniteCurveDegree ∧ (curve X).dg ≤ κ ∧
      ∀ t : Kb p, nrm (curve X) ^ 2 ≤ (curve X).con (t : Kb p) ((curve X).fib (t : Kb p)) := by
  have hdg := le_curve_degree X hgen
  refine ⟨(isHarderNarasimhan_strongCurve p (nodes3 p) (labelsAtZeroOneInfty (X.nl 0).up (PlaneCurves.Phi X 0 1 1) (X.nl 0).dn)).fin,
    curve_degree_le X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [curve_con_zero_eq X (a_gOne_infty X hinf)]
    exact curve_con_one X hsum hdg
  by_cases h1 : t = 1
  · subst h1
    exact curve_con_one X hsum hdg
  exact curve_con_off X t h0 h1

end Omega
end AbcNumberFields.DegreeFree.Continued.Curve.OneOrderCurve
