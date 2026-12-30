import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.PlaneStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderFibres
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderCurve
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderFrames

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcFoundations.JetTheory

namespace AbcNumberFields.DegreeFree.Continued.Curve.OneOrderStd

variable {p : ℕ} [Fact p.Prime]

theorem curveDegree_hom_le {M M' : FiniteLengthSystem.{0} (Kb p)} {Λ : HarderNarasimhan.Lev (Kb p)} (φ : M.toPP.Hom M'.toPP) (hφ : FiniteLengthSystem.PreservesLength φ)
    (c : HarderNarasimhan.CurveFiltration Λ M) : (c.hom φ (hφ Unit)).IntegratedDegree ≤ c.IntegratedDegree :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [HarderNarasimhan.CurveFiltration.hom, Fil.mapVal_step]
    exact HarderNarasimhan.Cv.degree_hom_le _ _ _

theorem frob_iterate_teich (k : ℕ) (u : Kb p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem frob_teich_root (k : ℕ) (t : Kb p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (rootLetter k t)) = WittVector.teichmuller p t := by
  rw [frob_iterate_teich, rootLetter, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem eq_of_tendsNear (lim : NearLimit) {M : FiniteLengthSystem.{0} (Kb p)} {x y : M.F} (h : TendsNear p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using Near.refl x le_rfl⟩ h

end AbcNumberFields.DegreeFree.Continued.Curve.OneOrderStd

namespace AbcNumberFields.DegreeFree.Continued.Curve
open OneOrderStd OneOrderFibres OneOrderCurve OneOrderFrames

open Classical in
theorem oneOrderStd : OneOrderStd := by
  intro lim orb p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZ
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (planeVars Z α γ) (unif_planeVars hZ hαγ)
  set X := b.X ()
  have hX : OrbitCongr X := orb p _ _ _ X hp
  have up0 : ((X.plane 0).map (b.lg ())).up = homFiltration (b.lg ()) (X.ζ (sp (eA 0))) := by
    simp [Lvl.map, ExactModuleSystem.plane_up, WittJets.ln]
  have fibre : ∀ t : Kb p, homFiltration (b.lg ()) (PlaneCurves.wf X 0 1 (t : OnePoint (Kb p))) =
      ξ Z (rowShear α γ (WittVector.teichmuller p t) 1) (orderWeight α γ j) := by
    intro t
    rw [xi_rowShear fr hZ hαγ, ← filtrationMap_zeta_p_smul_basis_one b fr hZ]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : homFiltration (b.lg ()) (X.ζ (sp (eA 0))) =
          ξ (planeVars Z α γ) (lineRow () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine eq_of_tendsNear lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [wittUnipotent_zero, map_one, one_smul, up0] at this
      rw [wf_zero, homFiltration, FiniteLengthSystem.mapFiltration_box, ← homFiltration, ← homFiltration, h0]
    · obtain ⟨c₁, hc₁⟩ := wf_near X hp hX (Units.mk0 t ht)
      refine (eq_of_tendsNear lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (frob_teich_root (D + j) t)).symm.box (Near.refl (homFiltration (b.lg ())
        ((b.X ()).ζ (sp ((p : ZMod (p ^ ((j : ℕ) + 1))) • eA 1)))) le_rfl)
      have e₁ := (near_homFiltration (b.lg ())).2 h₁
      rw [homFiltration, FiniteLengthSystem.mapFiltration_box, ← homFiltration, ← homFiltration, filtrationMap_planeUnipotent_smul, ← up0] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have rs0 : rowShear α γ (WittVector.teichmuller p (0 : Kb p)) (1 : Matrix A A (Witt p)) = 1 := by
    ext x l
    simp [rowShear, shearRows, WittVector.teichmuller_zero]
  have fib0 : homFiltration (b.lg ()) (PlaneCurves.wf X 0 1 ((0 : Kb p) : OnePoint (Kb p))) = ξ Z 1 (orderWeight α γ j) := by
    rw [fibre, rs0]
  have nrm0 : nrm (OneOrderCurve.curve X) = nrm (ξ Z 1 (orderWeight α γ j)) := by
    rw [← fib0, homFiltration, norm_mapFiltration₃, ← OneOrderCurve.curve_fib, HarderNarasimhan.CurveFiltration.nrm_fib]
  have ipF : ∀ x y : (b.Ω ()).F, ip x y = ip (homFiltration (b.lg ()) x) (homFiltration (b.lg ()) y) := fun x y =>
    (FiniteLengthSystem.product_mapF _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := gram_top (j := j) fr hZ hαγ
  have hsum : ip (X.nl 0).up (PlaneCurves.wf X 0 1 ((0 : Kb p) : OnePoint (Kb p))) +
      ip (X.nl 0).dn (PlaneCurves.wf X 0 1 ∞) ≤ κ := by
    have opp : ip (PlaneCurves.wf X 0 1 ∞) (X.nl 0).up + ip (PlaneCurves.wf X 0 1 ∞) (X.nl 0).dn ≤ 0 := by
      have := coneInner_box_superadditive (PlaneCurves.wf X 0 1 ∞) (X.nl 0).up (X.nl 0).dn
      rwa [(X.nl 0).opp, coneInner_zero_right] at this
    rw [coneInner_comm (X.nl 0).dn, ipF, ExactModuleSystem.nl_up_eq_zeta_span_eA, filtrationMap_zeta_basis_zero b fr hZ, fib0, g₁]
    rw [coneInner_comm, ipF (X.nl 0).up, ExactModuleSystem.nl_up_eq_zeta_span_eA, filtrationMap_zeta_basis_zero b fr hZ, wf_infty, filtrationMap_eq_inftyWeight b fr hZ, g₂] at opp
    rw [wf_infty]
    linarith
  have hgen : ∃ a c : Kb p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ nrm (OneOrderCurve.curve X) ^ 2 - ip (PlaneCurves.wf X 0 1 (a : Kb p)) (PlaneCurves.wf X 0 1 (c : Kb p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (Kb p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (Kb p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [ipF, fibre, fibre, gram_pair fr hZ hαγ (Ne.symm hc.2.2), nrm0, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OneOrderCurve.curve_spec X (wf_infty X) hsum hgen
  have hDg := curveDegree_hom_le (b.φ ()) (b.lg ()) (OneOrderCurve.curve X)
  refine ⟨(OneOrderCurve.curve X).hom (b.φ ()) (b.lg () Unit), ne_top_of_le_ne_top fin hDg, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [mass_orderWeight hαγ]
    exact (ENNReal.toReal_mono fin hDg).trans dg
  · have hf : ((OneOrderCurve.curve X).hom (b.φ ()) (b.lg () Unit)).fib (t : OnePoint (Kb p)) =
        ξ Z (rowShear α γ t' 1) (orderWeight α γ j) := by
      rw [HarderNarasimhan.CurveFiltration.hom_fib, OneOrderCurve.curve_fib, ← homFiltration, fibre, xi_rowShear_teich fr hZ hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : nrm (OneOrderCurve.curve X) ^ 2 ≤
        ((OneOrderCurve.curve X).hom (b.φ ()) (b.lg () Unit)).con t (((OneOrderCurve.curve X).hom (b.φ ()) (b.lg () Unit)).fib t) := by
      rw [HarderNarasimhan.CurveFiltration.hom_fib, HarderNarasimhan.CurveFiltration.con_hom]
      exact con t
    rw [hf, nrm0] at key
    exact key

end AbcNumberFields.DegreeFree.Continued.Curve
