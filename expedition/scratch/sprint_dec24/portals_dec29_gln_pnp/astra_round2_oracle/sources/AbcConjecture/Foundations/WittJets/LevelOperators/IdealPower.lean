module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FormalSums
import AbcConjecture.Foundations.WittJets.ExactJets.Submodules

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

section Names

private def nm (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def yS (p m : ℕ) (s : Finset ℕ) : Sm p m := ⨆ l ∈ s, ln (JetTheory.fr 1 l) (m + 3 - l)

private def yM (p m : ℕ) : Sm p m := yS p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem fg_yS (s : Finset ℕ) : (yS p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem smul_basis_mem_supported {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (eA l : AA p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem yS_le_finsupp_supported (s : Finset ℕ) : yS p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (smul_basis_mem_supported (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem yS_le_hyperplane_of_notMem {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : yS p m s ≤ hyp 1 a := fun _ hv =>
  mem_hyp.2 ((Finsupp.mem_supported' _ _).1 (yS_le_finsupp_supported s hv) a h)

omit [Fact p.Prime] in
private theorem yM_le_hyperplane_zero : yM p m ≤ hyp 1 0 := yS_le_hyperplane_of_notMem (by simp)

omit [Fact p.Prime] in
private theorem yS_eq_ln_sup_yS_erase {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    yS p m s = ln (eA a) (m + 3 - a) ⊔ yS p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem line_eq_span_pow_smul {i : ℕ} (hi : i ≤ m + 1) (a : AA p m) : ln a (m + 3 - (i + 2)) = sp (p ^ i • a) := by
  rw [ln, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem planeModule_zero (i a b : ℕ) : (ph i a b 0 : Sm p m) = sp (p ^ i • eA a) ⊔ sp (p ^ (i + 1) • eA b) := by
  rw [ph, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem ph_zero_le_supported_pair (i a b : ℕ) : (ph i a b 0 : Sm p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [planeModule_zero, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_basis_mem_supported (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_basis_mem_supported (by simp) _))

omit [Fact p.Prime] in
private theorem chainModule_eq_plane_sup_offPlane {i : ℕ} (hi : i ≤ m) : yM p m = ph i (nm m i) (nm m (i + 1)) 0 ⊔
    yS p m (((Finset.Ico 2 (m + 3)).erase (nm m i)).erase (nm m (i + 1))) := by
  rw [yM, yS_eq_ln_sup_yS_erase (a := i + 2) (by simp; omega), line_eq_span_pow_smul (by omega), planeModule_zero, nm, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [nm, ite_eq_left (by omega), yS_eq_ln_sup_yS_erase (a := i + 1 + 2) (by simp; omega), line_eq_span_pow_smul (by omega)]
  · rw [nm, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, sp, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem disjoint_span_of_le_hyperplane {v : AA p m} (hv : v 0 = 1) {N : Sm p m} (hN : N ≤ hyp 1 0) : Disjoint (sp v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [hv] using mem_hyp.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem span_add_sup {v w : AA p m} {N : Sm p m} (hw : w ∈ N) : sp (v + w) ⊔ N = sp v ⊔ N := by
  have key : ∀ {v w : AA p m}, w ∈ N → sp (v + w) ⊔ N ≤ sp v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem sm_eA_apply_eq_zero_of_ne {a b : ℕ} (h : a ≠ b) (χ : IntMonoidRing (ι → Kb p)) (t : ι → Kb p) :
    sm χ (eA b : AA p m) t a = 0 := by
  simp [sm, Finsupp.single_eq_of_ne h]

end Names

namespace ExactModuleSystem
def IsFormalSumTrivialMod (N : Sm p m) (x : FormalSum p m ι) : Prop :=
  Sim p (fun D i => X.px x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (sp (eA 0)) ⊞₂ X.ζ N
variable {X} {N : Sm p m} {x y : FormalSum p m ι}
theorem IsFormalSumTrivialMod.zero : X.IsFormalSumTrivialMod N (0 : FormalSum p m ι) := Sim.of_eq fun D i => by rw [formalPoint_zero]

private theorem IsFormalSumTrivialMod.shift (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 0) (hx : X.IsFormalSumTrivialMod N x) (y : FormalSum p m ι) :
    Sim p (fun D i => X.px (y + x) D i ⊞₂ X.ζ N) fun D i => X.px y D i ⊞₂ X.ζ N := by
  have e : ∀ z : FormalSum p m ι, Sim p (fun D i => X.gx y D i • (X.px z D i ⊞₂ X.ζ N))
      fun D i => X.px (y + z) D i ⊞₂ X.ζ N := fun z =>
    (Sim.of_eq fun D i => by rw [ValuePreservingAut.smul_box, X.gx_smul_zeta_of_le_hyperplane y D i h hN]).trans ((X.gx_smul_px_sim_px_add y z).box (.refl _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((Sim.smul _ (Sim.trans hx IsFormalSumTrivialMod.zero.symm)).trans e₀)

theorem IsFormalSumTrivialMod.add (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 0) (hx : X.IsFormalSumTrivialMod N x) (hy : X.IsFormalSumTrivialMod N y) : X.IsFormalSumTrivialMod N (x + y) :=
  (hy.shift h hN x).trans hx

theorem IsFormalSumTrivialMod.neg (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 0) (hx : X.IsFormalSumTrivialMod N x) : X.IsFormalSumTrivialMod N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans IsFormalSumTrivialMod.zero

variable (X)

private theorem fixes_one_smul_basis : X.IsFormalSumTrivialMod (yM p m) (sm (1 : IntMonoidRing (ι → Kb p)) (eA (nm m 0))) := by
  have one : sm (1 : IntMonoidRing (ι → Kb p)) (eA (nm m 0) : AA p m) = Finsupp.single 1 (eA 2) := by
    simpa [br, nm, MonoidAlgebra.one_def] using sm_zsmul_br_eq_single (p := p) (m := m) (ι := ι) 1 1 (eA 2)
  have mem : (eA 2 : AA p m) ∈ yM p m := by
    rw [yM, yS_eq_ln_sup_yS_erase (a := 0 + 2) (by simp), line_eq_span_pow_smul (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : AA p m, v 0 = 1 → X.ζ (sp v) ⊞₂ X.ζ (yM p m) = X.ζ (sp v ⊔ yM p m) := fun _ hv =>
    (X.zeta_sup (.inl (Submodule.fg_span_singleton _)) (.inl (fg_yS _)) (disjoint_span_of_le_hyperplane hv yM_le_hyperplane_zero)).symm
  rw [IsFormalSumTrivialMod, one]
  refine ((X.formalPoint_single_one _).box (.refl _)).trans (.of_eq fun _ _ => ?_)
  change X.ζ (sp (eA 0 + (eA 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), span_add_sup mem]

section Step
variable {a b : ℕ} (s t : ι → Kb p)

variable (a b) in
private def planeCocycle (D : ℕ) (x : ι) : ValuePreservingAut (Ω.Sub Unit) :=
  (X.gam a (eA b) D (t x))⁻¹ * X.gam a (eA b) D (s x + t x) * (X.gam a (eA b) D (s x))⁻¹

private theorem coc_smul_zeta_of_le_hyperplane (D : ℕ) (x : ι) (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 a) : X.planeCocycle a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.gam a (eA b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.gam_zeta _ _ _ _ h hN).symm
  rw [planeCocycle, mul_smul, mul_smul, inv, X.gam_zeta _ _ _ _ h hN, inv]

private theorem coc_smul_px_sm_sim (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : IntMonoidRing (ι → Kb p)) :
    Sim p (fun D x => X.planeCocycle a b s t D x • X.px (sm χ (eA a)) D x)
      (X.px (sm χ (eA a) + -sm (χ * io s t) (eA b))) := by
  have off : ∀ (χ' : IntMonoidRing (ι → Kb p)) {y : FormalSum p m ι}, (∀ r, y r a = 0) → ∀ r, (sm χ' (eA b) + y : FormalSum p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, sm_eA_apply_eq_zero_of_ne hab, hy, add_zero]
  have h₀ : ∀ r, (0 : FormalSum p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.gamma_inv_smul_formalPoint ha χ h₀ hb hab s
  have h₂ := X.gamma_smul_formalPoint ha χ (off (-(br s * χ)) h₀) hb hab (s + t)
  have h₃ := X.gamma_inv_smul_formalPoint ha χ (off (br (s + t) * χ) (off (-(br s * χ)) h₀)) hb hab t
  have e : sm (-(br t * χ)) (eA b) + (sm (br (s + t) * χ) (eA b) + (sm (-(br s * χ)) (eA b) + 0)) =
      -sm (χ * io s t) (eA b : AA p m) := by
    rw [add_zero, ← formalSmul_add, ← formalSmul_add, ← formalSmul_neg, io]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (sm χ (eA a))] at h₁
  exact (Sim.of_eq fun D x => by rw [planeCocycle, mul_smul, mul_smul]; rfl).trans
    ((Sim.smul _ ((Sim.smul _ h₁).trans h₂)).trans h₃)

private theorem fixes_mul_generator_of (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 0)
    (rel : Sim p (fun D x => X.planeCocycle a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : IntMonoidRing (ι → Kb p)}
    (hχ : X.IsFormalSumTrivialMod N (sm χ (eA a))) : X.IsFormalSumTrivialMod N (sm (χ * io s t) (eA b)) := by
  have hZ : sp (eA 0 : AA p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp.2 (Finsupp.single_eq_of_ne ha))
  have moved : X.IsFormalSumTrivialMod N (sm χ (eA a) + -sm (χ * io s t) (eA b)) := by
    refine ((X.coc_smul_px_sm_sim s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (Sim.of_eq fun D x => (ValuePreservingAut.smul_box _ _ _).symm).trans ((Sim.smul _ hχ).trans ?_)
    refine (Sim.of_eq fun D x => ?_).trans ((Sim.refl _).box rel)
    rw [ValuePreservingAut.smul_box, X.coc_smul_zeta_of_le_hyperplane s t D x (.inl (Submodule.fg_span_singleton _)) hZ]
  simpa using hχ.add h hN (moved.neg h hN)

private theorem coc_smul_zeta_yM_sim {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    Sim p (fun D x => X.planeCocycle (nm m i) (nm m (i + 1)) s t D x • X.ζ (yM p m)) fun _ _ => X.ζ (yM p m) := by
  have ne : nm m i ≠ nm m (i + 1) := by unfold nm; split_ifs <;> omega
  have fg : (ph i (nm m i) (nm m (i + 1)) 0 : Sm p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [chainModule_eq_plane_sup_offPlane hi, X.zeta_sup (.inl fg) (.inl (fg_yS _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (ph_zero_le_supported_pair _ _ _) (yS_le_finsupp_supported _))]
  refine (Sim.of_eq fun D x => ?_).trans ((X.gam_rel hi ne s t hst).box (.refl _))
  rw [ValuePreservingAut.smul_box, X.coc_smul_zeta_of_le_hyperplane s t D x (.inl (fg_yS _)) (yS_le_hyperplane_of_notMem (by simp)), planeCocycle]

end Step

private theorem fixes_prod_generators (s t : ℕ → ι → Kb p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.IsFormalSumTrivialMod (yM p m) (sm (∏ j ∈ Finset.range i, io (s j) (t j)) (eA (nm m i))) := by
  induction i with
  | zero => exact X.fixes_one_smul_basis
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.fixes_mul_generator_of _ _ ?_ ?_ ?_ (.inl (fg_yS _)) yM_le_hyperplane_zero (X.coc_smul_zeta_yM_sim _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold nm; split_ifs <;> omega

private theorem fx_bot_of_fx_yM {χ : IntMonoidRing (ι → Kb p)} (h : X.IsFormalSumTrivialMod (yM p m) (sm χ (eA 1))) : X.IsFormalSumTrivialMod ⊥ (sm χ (eA 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : FinitaryGLZModPow p m) l, LivesOffFrameVector 1 l (sp (eA 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, mem_hyp.1 hu]))⟩
  refine Sim.box ?_ (.refl _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => near_of_near_box_zeta_iSup_ln 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.over_formalPoint (line l (by omega)) (.inr ⟨cof_hyp 1 0, mem_hyp.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => mem_hyp.2 (sm_eA_apply_eq_zero_of_ne (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem fx_bot_sm_prod_io (s t : Fin (m + 1) → ι → Kb p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.IsFormalSumTrivialMod ⊥ (sm (∏ j, io (s j) (t j)) (eA 1)) := by
  have e := X.fixes_prod_generators (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, nm, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.fx_bot_of_fx_yM e

theorem px_sm_sim_of_sub_mem_ideal_pow {χ χ' : IntMonoidRing (ι → Kb p)} (h : χ - χ' ∈ idl (ι → Kb p) ^ (m + 1)) :
    Sim p (X.px (sm χ (eA 1))) (X.px (sm χ' (eA 1))) := by
  have adm : IsAdmissibleModule (⊥ : Sm p m) := .inl Submodule.fg_bot
  have fx : X.IsFormalSumTrivialMod ⊥ (sm (χ - χ') (eA 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.IsFormalSumTrivialMod ⊥ (sm ψ (eA 1))) ?_ ?_ ?_ ?_ (pow_le_closure m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.fx_bot_sm_prod_io s t hst
    · rw [formalSmul_zero]; exact IsFormalSumTrivialMod.zero
    · intro ψ ψ' _ _ hψ hψ'
      rw [formalSmul_add]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [formalSmul_neg]; exact hψ.neg adm bot_le
  have e := fx.shift adm bot_le (sm χ' (eA 1))
  rw [← formalSmul_add, add_sub_cancel, X.laws.bot] at e
  simpa only [box_zero] using e
end ExactModuleSystem

end AbcFoundations.WittJets
