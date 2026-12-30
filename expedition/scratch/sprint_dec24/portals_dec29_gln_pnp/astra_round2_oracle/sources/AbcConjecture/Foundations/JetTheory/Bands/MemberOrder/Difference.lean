module

public import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.Legs
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MemberOrder
open HCone Hadamard Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X Y Z : Member a}

theorem par_V_leg (h : Compat Z X) (s) : Par ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.leg s) :=
  (X.opp_V.keeps_iff_par.1 (h.V_keeps_leg s).1).smul_left _
theorem par_V_V (h : Compat Z X) : Par ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    Par ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.V_keeps_leg (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.V_keeps_leg OnePoint.infty
  rw [vecAt_zero] at f₀
  rw [H_formAt_zero] at h₁
  exact ⟨((X.opp_V.keeps_iff_par.1 (X.opp_V.keeps_box f₀ f₁)).smul_left _).smul _,
    ((X.opp_V.keeps_iff_par.1 (X.opp_V.keeps_box h₀ h₁)).smul_left _).smul _⟩

def halfMemberDifference (Z X : Member a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem F_box_H (h : Compat Z X) (s t) :
    Z.F (vecAt s) ⊞₂ X.H (formAt t) = (Z.leg s ⊞₂ X.leg t) ⊞₂ halfMemberDifference Z X := by
  rw [← (Z.leg_box_V s).1, ← (X.leg_box_V t).2]
  exact Par.box_box_comm (Z.opp_V.smul _) (X.opp_V.smul _).symm (par_V_leg Z.compatible_self s) (par_V_leg h.symm t)
    (par_V_leg h s).symm (par_V_leg X.compatible_self t).symm (par_V_V h).1.symm

theorem flat_diff (h : Compat Z X) {s t} (hst : s ≠ t) :
    (Z.F (vecAt s) ⊞₂ X.H (formAt t)) ⊞₂ (Z.F (vecAt t) ⊞₂ X.H (formAt s)) = halfMemberDifference Z X ⊞₂ halfMemberDifference Z X := by
  obtain ⟨opp, par⟩ := opp_box (X.opp_V.smul (1 / 2)).symm (Z.opp_V.smul (1 / 2)) (par_V_V h).1.symm
    (par_V_V h).2.symm
  have kept := fun s t => Par.box opp (par _ (par_V_leg h s).symm (par_V_leg Z.compatible_self s))
    (par _ (par_V_leg X.compatible_self t).symm (par_V_leg h.symm t))
  have zero := (opp_box (X.leg_opp hst.symm) (Z.leg_opp hst) (par_leg h hst).symm (par_leg h hst.symm)).1
  rw [F_box_H h, F_box_H h, halfMemberDifference,
    Par.box_box_comm opp opp (kept s t) (kept t s) (kept s t) (kept t s) (par_self opp), zero, zero_box]

theorem FreeLeg.plane (hf : FreeLeg Z X) (h : Compat Z X) {s t u} (hst : s ≠ t) (hsu : s ≠ u) :
    Z.F (vecAt s) ⊞₂ X.H (formAt t) = Z.F (vecAt s) ⊞₂ X.H (formAt u) := by
  rw [F_box_H h, F_box_H h, hf s t u hst hsu]

theorem exists_frame_forms {d : Vec p} {φ φ' : Form p} (hφ : FinForm p φ) (hφ' : FinForm p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : FinitaryGL p, g.1 (e p 0) = d ∧ coact g (eStar p 0) = φ ∧ coact g (eStar p 0 - eStar p 1) = φ' := by
  have hψ : FinForm p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using hv)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [coact, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem FreeLeg.form (hf : FreeLeg Z X) (h : Compat Z X) {d : Vec p} {φ φ' : Form p} (hφ : FinForm p φ)
    (hφ' : FinForm p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.H_smul _ φ (inv_ne_zero hd), ← X.H_smul _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_frame_forms (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.fil g) (hf.plane h zero_ne_infty zero_ne_one')
  rw [fil_box, fil_box, Z.F_g g _ (vecAt_ne_zero _), X.H_g g _ (finForm_formAt _), X.H_g g _ (finForm_formAt _),
    vecAt_zero, formAt_one, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def formOff (d : Vec p) : Form p := Classical.epsilon fun φ => FinForm p φ ∧ φ d ≠ 0
theorem formOff_spec {d : Vec p} (hd : d ≠ 0) : FinForm p (formOff d) ∧ formOff d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := exists_dual_forms ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => FinForm p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def lineDifference (Z X : Member a) (d : Vec p) : M.F := Z.F d ⊞₂ X.H (formOff d)

section Half
variable (hf : FreeLeg Z X) (h : Compat Z X)
include hf h
theorem FreeLeg.lineDifference_eq {d : Vec p} {φ : Form p} (hφ : FinForm p φ) (hd : φ d ≠ 0) :
    lineDifference Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := formOff_spec (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.form h hd'.1 hφ hd'.2 hd
theorem FreeLeg.lineDifference_basis (i : ℕ) : lineDifference Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.lineDifference_eq h (finForm_eStar i) (by simp)
theorem FreeLeg.fil_lineDifference (g : FinitaryGL p) (d) (hd : d ≠ 0) : a.fil g (lineDifference Z X d) = lineDifference Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := formOff_spec hd
  rw [hf.lineDifference_eq h (d := g.1 d) (hφ.coact g) (by simpa using h₁), lineDifference, fil_box, Z.F_g g d hd, X.H_g g _ hφ]
theorem FreeLeg.diffF_smul (c : ZMod p) (d) (hc : c ≠ 0) : lineDifference Z X (c • d) = lineDifference Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := formOff_spec hd
  rw [hf.lineDifference_eq h hφ (by simp [hc, h₁]), Z.F_smul c d hc, lineDifference]
theorem FreeLeg.diffF_flat : lineDifference Z X (e p 0 + e p 1) ⊞₂ lineDifference Z X (e p 1) =
    lineDifference Z X (e p 0) ⊞₂ lineDifference Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → lineDifference Z X (vecAt s) ⊞₂ lineDifference Z X (vecAt t) = halfMemberDifference Z X ⊞₂ halfMemberDifference Z X := fun hst => by
    rw [hf.lineDifference_eq h (finForm_formAt _) (mt formAt_vecAt.1 hst.symm),
      hf.lineDifference_eq h (finForm_formAt _) (mt formAt_vecAt.1 hst), flat_diff h hst]
  have := (key infty_ne_one.symm).trans (key zero_ne_infty).symm
  rwa [vecAt_zero, vecAt_one] at this
end Half

theorem opp_at (X : Member a) (i : ℕ) : Fil.Opp (X.f i) (X.h i) := X.opp' (finForm_eStar i) (by simp)
theorem par_f (h : Compat Z X) (i j : ℕ) : Par (X.f i) (X.h i) (Z.f j) :=
  (opp_at X i).keeps_iff_par.1 (h.keepsF (finForm_eStar i) (by simp) (e_ne_zero j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem par_h (h : Compat Z X) (i j : ℕ) : Par (X.f i) (X.h i) (Z.h j) :=
  (opp_at X i).keeps_iff_par.1 (h.keepsH (finForm_eStar i) (by simp) (finForm_eStar j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem inner_f_h_of_ne (h : Compat Z X) {i j : ℕ} (ne : j ≠ i) : ip (Z.f i) (X.h j) = 0 := by
  rw [h.inner_line_hyperplane (finForm_eStar j) (e_ne_zero i), ite_eq_left (by simp [ne])]
theorem inner_f_zero_f_one_eq_zero (h : Compat Z X) : ip (Z.f 0) (X.f 1) = 0 := by
  have := par_f h 1 0
  rwa [Par, inner_f_h_of_ne h one_ne_zero, add_zero] at this
theorem inner_h_zero_h_one_eq_zero (h : Compat Z X) : ip (Z.h 0) (X.h 1) = 0 := by
  have := par_h h 1 0
  rwa [Par, coneInner_comm, inner_f_h_of_ne h.symm zero_ne_one, zero_add] at this

def FreeLeg.half (hf : FreeLeg Z X) (h : Compat Z X) : Half a where
  F := lineDifference Z X
  F_g := hf.fil_lineDifference h
  F_smul := hf.diffF_smul h
  mean := by rw [hf.lineDifference_basis h, Fil.mean_box, Z.mean, X.mean_H (finForm_eStar 0), add_zero]
  inner_F_F_eq_zero := by
    rw [hf.lineDifference_basis h, hf.lineDifference_basis h, Par.inner_box_box₂ (opp_at X 0).symm (opp_at X 1).symm (par_f h 0 0).symm
      (par_f h 0 1).symm (par_h X.compatible_self 0 1).symm (par_f h 1 0).symm (par_f h 1 1).symm
      (par_h X.compatible_self 1 0).symm, Z.inner_F_F_eq_zero, X.inner_H_H_eq_zero, coneInner_comm, inner_f_h_of_ne h zero_ne_one, inner_f_h_of_ne h one_ne_zero]
    ring
  flatF := hf.diffF_flat h

theorem FreeLeg.le (hf : FreeLeg Z X) (h : Compat Z X) : MemberLe X Z := by
  have eF : ∀ i, (hf.half h).F (e p i) = Z.f i ⊞₂ X.h i := hf.lineDifference_basis h
  have eH : ∀ i, (hf.dual.half h.dual).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.dual.lineDifference_basis h.dual i).trans (by rw [dual_f, dual_h])
  refine (exists_of_halves (hf.half h) (hf.dual.half h.dual) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have yf : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (eF i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← eH, Member.h, hH _ (finForm_eStar i), toVec_eStar]
    have kf : ∀ i, X.KeepsAt 0 (Y.f i) := fun i => X.opp.keeps_iff_par.2 <|
      yf i ▸ Par.box X.opp (par_f h 0 i) (par_h X.compatible_self 0 i)
    have kh : ∀ i, X.KeepsAt 0 (Y.h i) := fun i => X.opp.keeps_iff_par.2 <|
      yh i ▸ Par.box X.opp (par_h h 0 i) (par_f X.compatible_self 0 i)
    refine ⟨Y, Compat.symm ⟨kf 0, kh 0, kf 1, kh 1⟩, ?_, ?_⟩
    · rw [yf, box_comm, Par.cancel X.opp.symm (par_f h 0 0).symm]
    · rw [yh, box_comm, Par.cancel X.opp (par_h h 0 0)]
  · rw [eF, eH]
    exact (opp_box X.opp.symm Z.opp (par_f h 0 0).symm (par_h h 0 0).symm).1
  · rw [eF, eH, Par.inner_box_box₂ (opp_at X 0).symm (opp_at X 1) (par_f h 0 0).symm (par_h h 0 1).symm
      (par_f X.compatible_self 0 1).symm (par_f h 1 0) (par_h h 1 1) (par_h X.compatible_self 1 0), Z.inner_F_H_eq_zero,
      inner_h_zero_h_one_eq_zero h.symm, inner_f_zero_f_one_eq_zero h, coneInner_comm, inner_f_h_of_ne X.compatible_self zero_ne_one]
    ring

end AbcFoundations.JetTheory.MemberOrder
