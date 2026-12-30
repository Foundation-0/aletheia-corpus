import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.PlaneStatement
import AbcConjecture.Foundations.WittJets.LevelOperators.PlaneCurves.FiberSymmetry

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcFoundations.JetTheory

namespace AbcNumberFields.DegreeFree.Continued.Curve.OneOrderFibres

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

private theorem torFix {n : Lvl Ω} {y : Ω.F} (h : n.Keeps y) (D : ℕ) (t : (Kb p)ˣ) : ofUnit (n.tor p D t) • y = y :=
  unit_smul_eq fun a => Lvl.stab_fn (h a) _

theorem filtrationMap_planeUnipotent_smul {M : FiniteLengthSystem.{0} (Kb p)} {φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength φ) (D : ℕ) (x : Witt p) (y : Ω.F) :
    homFiltration h (ofUnit (mkU X.plane D x) • y) = ofUnit (mkU (fun z => (X.plane z).map h) D x) • homFiltration h y := by
  rw [homFiltration_unit_smul]
  congr 2
  rw [mkU, mkU, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_torusConjUnipotent X.plane D h _ _)

private theorem teich_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : Kb p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : Kb p) * WittVector.teichmuller p (-1 : Kb p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : Kb p) - 1) * (WittVector.teichmuller p (-1 : Kb p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : Witt p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : Kb p) = 0 := by linear_combination -c
    have two' : ((2 : ℕ) : Kb p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (Kb p) p] at two'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 two')
  · exact eq_neg_of_add_eq_zero_left h

theorem teich_neg (hp : p ≠ 2) (t : Kb p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, teich_neg_one hp, neg_one_mul]

theorem rootLetter_pow (D k : ℕ) (t : Kb p) : rootLetter (D + k) t ^ p ^ k = rootLetter D t := by
  apply (iterateFrobeniusEquiv (Kb p) p D).injective
  rw [rootLetter, rootLetter, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem rootLetter_pow_self (D : ℕ) (t : Kb p) : rootLetter D t ^ p ^ D = t := by
  rw [rootLetter, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem planeUnipotent_teichmuller (D : ℕ) (t : Kb p) :
    mkU X.plane D (WittVector.teichmuller p (rootLetter (D + m) t)) = torusConjUnipotent X.plane D 1 (rootLetter D t) := by
  rw [mkU, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero,
      rootLetter_pow]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torusConjUnipotent_zero]

theorem wordPoint_half_pair_eq_unit_smul_zeta (D : ℕ) (τ : Kb p) :
    X.pw D [((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1), -τ)] =
      ofUnit (torusConjUnipotent X.plane D 1 τ) • X.ζ (sp (eA 0)) := by
  rw [ExactModuleSystem.ofUnit_torusConjUnipotent, one_mul, ExactModuleSystem.pw, ExactModuleSystem.gw]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem wordPoint_single_eq_torus_inv_smul (D : ℕ) (t : (Kb p)ˣ) :
    X.pw D [(eA 1, (t : Kb p))] = ofUnit ((X.nl 0).tor p D t)⁻¹ • X.ζ (sp (eA 0 + eA 1)) := by
  have hk : (X.nl 0).Keeps (X.nl 0).up := (X.weightedLevel_keeps_up_and_dn _ _).1
  rw [ExactModuleSystem.pw, ExactModuleSystem.gw]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [ExactModuleSystem.gam, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.nl_up_eq_zeta_span_eA, torFix hk, X.nl_up_eq_zeta_span_eA, X.a_zeta _ (.inl (Submodule.fg_span_singleton _)), map_span_singleton₂, basisShear_apply]
  congr 3
  simp

private theorem dvd_val_sub {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : Witt p) ^ k ∣ (x.val : Witt p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : Witt p), ?_⟩
  have e := congrArg (Int.cast : ℤ → Witt p) hc
  push_cast at e
  exact e

theorem wordVec_congr (hp : p ≠ 2) (t : Kb p) :
    (wordVec [((2⁻¹ : ZMod (p ^ (m + 1))) • (eA 1 : AA p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1), -t)]).Congr
      (m + 1) (wordVec [((eA 1 : AA p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have cop : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 cop).isUnit
  intro l
  simp only [wordVec, liftVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
    teich_neg hp, neg_mul]
  have d := dvd_val_sub (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1 : AA p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1) : AA p m) l) (z := (eA 1 : AA p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (eA 1 : AA p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem span_inf_span_eq_bot_of_coord {u v : AA p m} {i : ℕ} (hu : u i = 1) (hv : v i = 0) : sp u ⊓ sp v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, hv, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem zeta_sup {u v : AA p m} {i : ℕ} (hu : u i = 1) (hv : v i = 0) :
    X.ζ (sp u ⊔ sp v) = X.ζ (sp u) ⊞₂ X.ζ (sp v) := by
  rw [X.laws.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    span_inf_span_eq_bot_of_coord hu hv, X.laws.bot, box_zero]

theorem phi_eq {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    PlaneCurves.Phi X a b s = X.ζ (sp (eA a + s • eA b)) ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA b)) := by
  rw [PlaneCurves.Phi, ph, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact zeta_sup X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem hf_zero {a b : ℕ} (h : a ≠ b) : PlaneCurves.hf X a b ((0 : Kb p) : OnePoint (Kb p)) =
    PlaneCurves.Phi X a b 0 ⊞₂ (PlaneCurves.vL X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_fr_pair (p := p) (m := m) h
  have fib := X.laws.base_fib g 0
  rw [PlaneCurves.slopeSubmodule_eq_planeModule h₀ h₁, PlaneCurves.slopeSubmodule_eq_planeModule h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, box_comm,
    ← PlaneCurves.vL_up_eq_zeta_span_pair X h] at fib
  have zero : rat (K := Kb p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : Kb p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (Kb p)))
  rwa [zero] at fib

theorem wf_zero : PlaneCurves.wf X 0 1 ((0 : Kb p) : OnePoint (Kb p)) =
    X.ζ (sp (eA 0)) ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 1)) := by
  have e := (PlaneCurves.vL X 0 1).opp.cancel (PlaneCurves.keeps_vL_wf X zero_ne_one _)
    (PlaneCurves.keeps_vL_Phi X zero_ne_one 0) ((PlaneCurves.hf_eq X zero_ne_one _).symm.trans (hf_zero X zero_ne_one))
  rw [e, phi_eq X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem span_pair_swap : (ph 0 0 1 1 : Sm p m) = ph 0 1 0 1 := by
  have key : ∀ a b : ℕ, (ph 0 a b 1 : Sm p m) ≤ ph 0 b a 1 := fun a b => by
    simp only [ph, pow_zero, one_smul, zero_add, pow_one]
    have e : (eA a + eA b : AA p m) = eA b + eA a := add_comm _ _
    have hm : (p • eA b : AA p m) = p • (eA b + eA a) + -(p • eA a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem phi_swap : PlaneCurves.Phi X 0 1 1 = PlaneCurves.Phi X 1 0 1 := by
  rw [PlaneCurves.Phi, PlaneCurves.Phi, span_pair_swap]

private theorem hf_swap : PlaneCurves.hf X 0 1 ∞ = PlaneCurves.hf X 1 0 ((0 : Kb p) : OnePoint (Kb p)) := by
  classical
  let γ : GL (Fin 2) (Kb p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : Kb p) : OnePoint (Kb p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : Kb p) : OnePoint (Kb p)) = (1 : Kb p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (Kb p)) = (0 : Kb p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (nodes3 p).image (γ • ·) = nodes3 p := by
    simp only [nodes3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [PlaneCurves.hf, PlaneCurves.hf, PlaneCurves.fib3, PlaneCurves.fib3,
    ← strongFiber_mobius p _ (labelsAtZeroOneInfty _ _ _) ∞ γ, nodes, e]
  refine hInf_congr p _ _ _ _ (PlaneCurves.forall_nodes3.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, PlaneCurves.labelsAtZeroOneInfty_infty, PlaneCurves.labelsAtZeroOneInfty_zero]
  · rw [inv_smul_eq_iff.2 e₁.symm, PlaneCurves.labelsAtZeroOneInfty_one, PlaneCurves.labelsAtZeroOneInfty_one, phi_swap]
  · rw [inv_smul_eq_iff.2 e₀.symm, PlaneCurves.labelsAtZeroOneInfty_zero, PlaneCurves.labelsAtZeroOneInfty_infty]

theorem wf_infty : PlaneCurves.wf X 0 1 ∞ = X.ζ (sp (eA 1)) ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 0)) := by
  have hv : PlaneCurves.vL X 1 0 = PlaneCurves.vL X 0 1 := by
    simp only [PlaneCurves.vL, PlaneCurves.kv, add_comm]
  have keep := PlaneCurves.keeps_vL_Phi X one_ne_zero 0
  have sw := hf_zero X one_ne_zero
  rw [hv] at keep sw
  have e := (PlaneCurves.vL X 0 1).opp.cancel (PlaneCurves.keeps_vL_wf X zero_ne_one _) keep
    ((PlaneCurves.hf_eq X zero_ne_one _).symm.trans ((hf_swap X).trans sw))
  rw [e, phi_eq X one_ne_zero, zero_smul, add_zero]

private theorem torInvFix {n : Lvl Ω} {y : Ω.F} (h : n.Keeps y) (D : ℕ) (t : (Kb p)ˣ) :
    ofUnit (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, torFix h]

theorem wf_near (hp : p ≠ 2) (hX : OrbitCongr X) (t : (Kb p)ˣ) :
    TendsNear p (fun D => ofUnit (mkU X.plane D (WittVector.teichmuller p (rootLetter (D + m) (t : Kb p)))) •
        X.ζ (sp (eA 0)) ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 1))) (PlaneCurves.wf X 0 1 (t : Kb p)) := by
  have hkB : (X.nl 0).Keeps (X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 1))) := by
    rw [← X.level_zero_eq_nameLevel]
    exact X.lv_keeps_zeta_of_le_hyperplane 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (eA 1 : AA p m), (t : Kb p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1), -(t : Kb p))] [((eA 1 : AA p m), (t : Kb p))] (by simp) (by simp)
    (wordVec_congr hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have near := near_wfib_pow_torus_inv_smul (PlaneCurves.atomless_nameLevel X 0) (PlaneCurves.wf_one X zero_ne_one) D (rootUnit D t)
  have e : ((rootUnit D t : (Kb p)ˣ) : Kb p) = rootLetter D t := rfl
  have hR : ofUnit ((X.nl 0).tor p D (rootUnit D t))⁻¹ • PlaneCurves.Phi X 0 1 1 =
      X.pw D [((eA 1 : AA p m), ((rootUnit D t : (Kb p)ˣ) : Kb p))] ⊞₂ X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 1)) := by
    rw [phi_eq X zero_ne_one, one_smul, ValuePreservingAut.smul_box, torInvFix hkB, wordPoint_single_eq_torus_inv_smul]
  rw [e, rootLetter_pow_self, hR] at near
  have hw : X.pw D (rootWord D [((2⁻¹ : ZMod (p ^ (m + 1))) • (eA 1 : AA p m), (t : Kb p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • eA 1), -(t : Kb p))]) =
      ofUnit (mkU X.plane D (WittVector.teichmuller p (rootLetter (D + m) (t : Kb p)))) • X.ζ (sp (eA 0)) := by
    rw [planeUnipotent_teichmuller, ← wordPoint_half_pair_eq_unit_smul_zeta]
    simp [rootWord, rootLetter]
  rw [hw] at hD
  have key := (hD.box (Near.refl (X.ζ (sp ((p : ZMod (p ^ (m + 1))) • eA 1))) le_rfl)).trans near.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end AbcNumberFields.DegreeFree.Continued.Curve.OneOrderFibres
