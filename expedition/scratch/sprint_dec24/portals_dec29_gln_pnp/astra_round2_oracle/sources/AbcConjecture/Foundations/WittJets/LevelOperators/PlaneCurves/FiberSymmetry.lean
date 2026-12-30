module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Contact
public import AbcConjecture.Foundations.WittJets.LevelOperators.PlaneCurves.Curve
public import AbcConjecture.Foundations.WittJets.LevelOperators.PlaneCurves.Modules

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace AbcFoundations.WittJets.PlaneCurves
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev vL (a b : ℕ) : Lvl Ω := X.wl (kv a b)
abbrev Phi (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (ph 0 a b s)
abbrev wf (a b : ℕ) (s : OnePoint (Kb p)) : Ω.F := curveFiber₂ (X.nl a) (Phi X a b 1) s
abbrev hf (a b : ℕ) (s : OnePoint (Kb p)) : Ω.F := fib3 (X.ζ (sp (eA a))) (Phi X a b 1) (X.ζ (sp (eA b))) s

omit [Fact p.Prime] in
theorem isAdmissibleModule_span_singleton₂ (v : AA p m) : IsAdmissibleModule (sp v) := .inl (Submodule.fg_span_singleton v)
theorem atomless_nameLevel (a : ℕ) (c : ℝ) : (X.nl a).up.law {c} = 0 := by
  rw [X.nl_up_eq_zeta_span_eA, X.law_line (a := a) Finsupp.single_eq_same, X.atomless]

include h
theorem vL_up_eq_zeta_span_pair : (vL X a b).up = X.ζ (.span _ {eA a, eA b}) := by rw [(X.weightedLevel_up_dn_of_indicator _ (planeWeight_apply h)).1, weightSpace_planeWeight h]
theorem keeps_vL_Phi (s : ZMod (p ^ (m + 1))) : (vL X a b).Keeps (Phi X a b s) :=
  X.weightedLevel_keeps_zeta_of_homog (.inl (fg_planeModule 0 s)) (homog_of_le ((planeModule_le 0 s).trans (weightSpace_planeWeight h).ge))
theorem keeps_vL_wf (s : OnePoint (Kb p)) : (vL X a b).Keeps (wf X a b s) :=
  keeps_threeNodeFiber (X.weightedLevel_keeps_up_and_dn _ _).1 (keeps_vL_Phi X h 1) (X.weightedLevel_keeps_up_and_dn _ _).2 s

theorem down_box_up_eq_zeta_span : (X.nl a).dn ⊞₂ (vL X a b).up = X.ζ (sp (eA b)) := by
  rw [X.nameLevel_down, vL_up_eq_zeta_span_pair X h, X.laws.mod _ _ (.inr (cof_hyp 1 a)) (.inl (fg_pair _ _)), hyp_sup_plane, hyp_inf_plane h,
    X.laws.top, box_comm, box_zero]

theorem hf_eq (s : OnePoint (Kb p)) : hf X a b s = wf X a b s ⊞₂ (vL X a b).up := by
  rw [hf, ← down_box_up_eq_zeta_span X h, ← X.nl_up_eq_zeta_span_eA]
  exact threeNodeFiber_box₂ (X.weightedLevel_keeps_up_and_dn _ _).1 (keeps_vL_Phi X h 1) (X.weightedLevel_keeps_up_and_dn _ _).2 s

theorem hf_one : hf X a b (1 : Kb p) = Phi X a b 1 ⊞₂ (vL X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_fr_pair (p := p) (m := m) h
  have fib := X.laws.base_fib g 1
  rw [slopeSubmodule_eq_planeModule h₀ h₁, slopeSubmodule_eq_planeModule h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, box_comm, ← vL_up_eq_zeta_span_pair X h] at fib
  have one : rat (K := Kb p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : Kb p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (Kb p)))
  rwa [one] at fib

theorem wf_one : wf X a b (1 : Kb p) = Phi X a b 1 :=
  (vL X a b).opp.cancel (keeps_vL_wf X h _) (keeps_vL_Phi X h 1) ((hf_eq X h _).symm.trans (hf_one X h))

theorem gOne_hf (s : Kb p) : X.a (gOne p m a b) • hf X a b s = hf X a b (1 - s : Kb p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_fr_pair (p := p) (m := m) h
  have base := congrArg (HarderNarasimhan.CurveFiltration.fib · ((1 - s : Kb p) : OnePoint (Kb p))) (X.laws.base g)
  simp only [hC_fib, slopeSubmodule_eq_planeModule h₀ h₁, h₀, h₁] at base
  rw [hf, smul_threeNodeFiber, X.a_zeta _ (isAdmissibleModule_span_singleton₂ _), X.a_zeta _ (isAdmissibleModule_span_singleton₂ _), X.a_zeta _ (.inl (fg_planeModule 0 1)), map_span_singleton₂, map_span_singleton₂,
    map_gOne_planeModule h, gOne_X h, gOne_Y h, span_singleton_neg₂, ← threeNodeFiber_swap]
  exact base.symm

theorem gOne_wf (s : Kb p) : X.a (gOne p m a b) • wf X a b s = wf X a b (1 - s : Kb p) := by
  have fix := X.moveLevel_weightLevel (grMap_gOne (p := p) (m := m) h)
  have up : X.a (gOne p m a b) • (vL X a b).up = (vL X a b).up := congrArg Lvl.up fix
  have dn : X.a (gOne p m a b) • (vL X a b).dn = (vL X a b).dn := congrArg Lvl.dn fix
  have keeps := ValuePreservingAut.keeps (X.a (gOne p m a b)) (keeps_vL_wf X h s)
  rw [up, dn] at keeps
  refine (vL X a b).opp.cancel keeps (keeps_vL_wf X h _) ?_
  rw [← hf_eq X h, ← gOne_hf X h, hf_eq X h, ValuePreservingAut.smul_box, up]

theorem gOne_tor (D : ℕ) (t : (Kb p)ˣ) : X.a (gOne p m a b) • ofUnit ((X.nl a).tor p D t)⁻¹ • Phi X a b 1 =
    X.a (basisShear a (eA b)) • ofUnit ((X.nl a).tor p D t)⁻¹ • Phi X a b (-1) := by
  have fix : X.mvL (diagonalUnit₅ b (-1)) (X.nl a) = X.nl a := X.moveLevel_weightLevel (grMap_diagonalUnit _ b _)
  rw [gOne, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (diagonalUnit₅ b (-1))), X.a_mul_tor, fix, mul_smul,
    X.a_zeta _ (.inl (fg_planeModule 0 1)), mv_diagUnit_ph h, one_mul, Units.val_neg, Units.val_one]

theorem near_base (D : ℕ) {σ τ : (Kb p)ˣ} (e : (σ : Kb p) + τ = 1) :
    Near (X.a (basisShear a (eA b)) • ofUnit ((X.nl a).tor p D σ)⁻¹ • Phi X a b (-1))
      (ofUnit ((X.nl a).tor p D τ)⁻¹ • Phi X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : Kb p) ^ p ^ D = (τ : Kb p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (near_wfib_pow_torus_inv_smul (atomless_nameLevel X a) (wf_one X h) D σ).smul (X.a (gOne p m a b))
  rw [gOne_wf X h, gOne_tor X h, pow] at left
  have both := left.symm.trans (near_wfib_pow_torus_inv_smul (atomless_nameLevel X a) (wf_one X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem fp_Phi (D : ℕ) : (X.nl a).IsFinePeriodic p D 1 (Phi X a b 1) :=
  fp_of_binom p (contact (atomless_nameLevel X a) (wf_one X h)) D

end AbcFoundations.WittJets.PlaneCurves
