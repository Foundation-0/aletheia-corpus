module

public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.Orbit
public import AbcConjecture.Foundations.JetTheory.Bands.Plane
public import AbcConjecture.Foundations.JetTheory.Bands.Descent
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Squeeze
open HCone Hadamard Member

theorem inner_eq_zero_of_steps {L : Type*} [RkLat L] {x y : Fil L} (h : ∀ t, ip (Fil.ind (x.step t)) y = 0)
    (hy : y.mean = 0) : ip x y = 0 := by
  simp [Fil.inner_eq_integral_steps₂ x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N} {Y : Member a} (Φ : Fib Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem par_l : Par (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.kept 0 (by norm_num)
  have h₂ := Y.opp.ip_add_ip_nonpos Φ.H₀
  rw [defect] at h₁
  exact le_antisymm h₂ (by linarith)
theorem nrm_hat_sq : ((p : ℝ) + 1) ^ 2 * nrm (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.theta -
    2 * p * (p + 1) * ((p + 1) * nrm (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * nrm (Y.f 0) ^ 2 := by
  have h : ip Φ.H₀ (Y.h 0) = -ip Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (par_l Φ)
  rw [hat, nrm_box_sq, Φ.nrm_H₀_sq, nrm_smul, coneInner_smul_right, h, Y.nrm_H (finForm_eStar 0), Fib.g]
  push_cast
  field_simp
  ring
theorem act_hat (s : OnePoint (ZMod p)) :
    a.fil (reidx p shE (toNode s)) (hat Φ) = Φ.H (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.H_g (toNode s) _ (e_ne_zero 0)
  have h₂ := Y.H_g (reidx p shE (toNode s)) _ (finForm_eStar 0)
  rw [toNode_e₀] at h₁
  rw [show _ ∘ₗ _ = _ from reidx_eStar shE (toNode s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, Act.fil, mapFiltration_box₂, mapFiltration_smul₃]
  rfl

variable {d : EDegen a b} {Y' : Member b} (hY : d.Carries Y Y')
include hY
theorem inner_fil_hat_eq_of_orthogonal {u : N.F} (hu : Fil.Keeps (Y'.f 0) (Y'.h 0) u) (h0 : ip u (Y'.h 0) = 0) :
    ip (d.fil (hat Φ)) u = ip (d.fil Φ.H₀) u := by
  have h₁ := degen_keeps d.toDegen hY.keeps ((Y.opp.keeps_iff _).2 (par_l Φ))
  have h₂ : d.fil (hat Φ) = d.fil Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, EDegen.fil, degen_box, degen_smul]
    · rfl
    · rw [degen_smul, coneInner_smul_right, coneInner_smul_right, h₁.2.2]
  have h₃ : Fil.Keeps (Y'.f 0) (Y'.h 0) (d.fil Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have opp : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (box_comm _ _).trans Y'.opp
  rw [coneInner_comm, h₂, Par.inner_box_of_parallel (opp_smul opp _) ((Par.symm ((Y'.opp.keeps_iff _).1 h₃)).smul_left _)
    ((Par.symm ((Y'.opp.keeps_iff _).1 hu)).smul_left _), coneInner_smul_right, h0, mul_zero, add_zero, coneInner_comm]
theorem inner_fil_hat_f_succ {W : Member b} (hW : Compat W Y') (i : ℕ) :
    ip (d.fil (hat Φ)) (W.f (i + 1)) = ip (d.fil Φ.H₀) (W.f (i + 1)) :=
  inner_fil_hat_eq_of_orthogonal Φ hY (hW.keepsF (finForm_eStar 0) (by simp) (e_ne_zero _) (.inl (by simp)))
    ((hW.inner_line_hyperplane (finForm_eStar 0) (e_ne_zero _)).trans (by simp))
theorem inner_fil_hat_h_succ {W : Member b} (hW : Compat W Y') (i : ℕ) :
    ip (d.fil (hat Φ)) (W.h (i + 1)) = ip (d.fil Φ.H₀) (W.h (i + 1)) := by
  refine inner_fil_hat_eq_of_orthogonal Φ hY (hW.keepsH (finForm_eStar 0) (by simp) (finForm_eStar _) (.inl (by simp)))
    (hW.inner_hyperplane_eq_zero_of_linearIndependent (finForm_eStar _) (finForm_eStar 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem le_inner_shiftedLabel : (p + 1) * nrm (Y.f 0) ^ 2 / 2 - Φ.g ≤ ip (d.fil (hat Φ)) (Y'.f 1) := by
  rw [inner_fil_hat_f_succ Φ hY Y'.compatible_self 0, ← Φ.inner_fiber_f_one, show Y'.f (0 + 1) = _ from hY.F (e_ne_zero 1)]
  exact inner_le_inner_degen _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1)
include hM in
theorem plane_le : (p ^ 2 + p + 1) * (Y.theta - p * nrm (Y.f 0) ^ 2) ≤
    sR (orbit (b.comp (reidx p shE)) (d.fil (hat Φ))) ^ 2 := by
  have h₁ := sR_le_degen hM d.toDegen fun s => Φ.H (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : orbit (b.comp (reidx p shE)) (d.fil (hat Φ)) =
      fun s => d.toDegen.fil (Φ.H (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [orbit, Act.comp_fil, ← d.fil_act, act_hat, EDegen.fil]
  rw [h₂]
  exact (Φ.plane.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (nrm_nonneg _) h₁ 2)

variable {X : Member a} {X' : Member b} (hX : d.Carries X X') (B : BandSystem X')
  (hK : defect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem seed_H₀ (δ) : ip (d.fil Φ.H₀) (((B.res hN shE).prof δ).f 1) = 0 ∧
    ip (d.fil Φ.H₀) (((B.res hN shE).prof δ).h 1) = 0 := by
  have far := fun t => (B.res hN shE).keeps_far hN 1 ((d.fil Φ.H₀).step t) (fun v φ hφ h0 hv => by
    have hv' : upV shE v ≠ 0 := fun h => hv (by rw [← extendForm_extendVec shE, h, map_zero])
    have opp := X'.opp' (hφ.upF shE) (d := upV shE v) (by rwa [extendForm_extendVec])
    change Fil.KeepsSub (X'.F (upV shE v)) (X'.H (upF shE φ)) _
    rw [hX.F hv', hX.H (hφ.upF shE)] at opp ⊢
    exact (degen_keeps d.toDegen opp (Φ.keeps_H₀ hK hφ (h0 0 one_pos) hv).1).1 t) δ (e p 1) (eStar p 1)
    (finForm_eStar 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨inner_eq_zero_of_steps (fun t => (far t).1) (mean_F _ (e_ne_zero 1)),
    inner_eq_zero_of_steps (fun t => (far t).2) (mean_H _ (finForm_eStar 1))⟩

include hM in
theorem cap_le (d : EDegen a b) (B₁ : BandSystem (X'.res shE)) (c) :
    cap B₁ (orbit (b.comp (reidx p shE)) (d.fil (hat Φ))) c ≤ p * ((p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - nrm ((B₁.prof c).f 0) ^ 2) := by
  have h₁ := plane_le Φ (d := d) hM
  rw [cap_orbit, show nrm (d.fil (hat Φ)) = _ from degen_nrm _ _, nrm_hat_sq]
  rw [theta_eq hM] at h₁ ⊢
  linarith

variable {γ : BoundedBorelProfile (p := p)} (hγ : d.Carries Y (B.prof γ))
include hX hK hγ in
theorem seed_hat : Seed (B.res hN shE) (d.fil (hat Φ)) := fun δ => by
  have h := seed_H₀ Φ hN hX B hK δ
  rw [B.res_profile_eq_res, res_f, res_h] at h ⊢
  exact ⟨(inner_fil_hat_f_succ Φ hγ (B.compat δ γ) 1).trans h.1, (inner_fil_hat_h_succ Φ hγ (B.compat δ γ) 1).trans h.2⟩
theorem res_f₀ (δ) : ((B.res hN shE).prof δ).f 0 = (B.prof δ).f 1 := by rw [B.res_profile_eq_res, res_f]; rfl
include hγ in
theorem profileDefectIntegral_eq : γ.profileDefectIntegral B.m = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * ipL ((B.res hN shE).prof γ) ((B.res hN shE).prof γ.ceil) +
      2 * nrm (((B.res hN shE).prof γ.ceil).f 0) ^ 2 := by
  have h : nrm (((B.res hN shE).prof γ).f 0) = nrm (Y.f 0) := by
    rw [res_f₀, f, hγ.F (e_ne_zero 1), ← Y.nrm_F (e_ne_zero 1)]
    exact degen_nrm _ _
  rw [← B.res_m hN shE, ← (B.res hN shE).S_sq_eq_profileDefectIntegral hN, ((B.res hN shE).isP_prof_ceil hN γ).eq,
    gap_sq ((B.res hN shE).compat _ _), h]
  ring

include hM hN hX hK hγ
theorem squeeze : Y.S ^ 2 = γ.profileDefectIntegral B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.S_sq_eq_profileDefectIntegral hN]
    exact pow_le_pow_left₀ (nrm_nonneg _) (S_le_of_carries hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((seed_hat Φ hN hX B hK hγ).le_cap hN γ).trans (cap_le Φ hM d (B.res hN shE) γ.ceil)) hp
    have h₂ := mul_le_mul_of_nonneg_left (le_inner_shiftedLabel Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← res_f₀ hN] at h₂
    rw [profileDefectIntegral_eq hN B hγ]
    linarith

omit hγ in
theorem squeeze_eq {l : ℝ≥0} (hl : NoAtom p B.m l) (hγ : d.Carries Y (B.prof (.const l))) :
    nrm ((B.prof (BoundedBorelProfile.const l).ceil).f 1) ^ 2 ≤ ip (d.fil Φ.H₀) ((B.prof (BoundedBorelProfile.const l).ceil).f 1) ∧
      nrm ((B.prof (BoundedBorelProfile.const l).ceil).f 1) ^ 2 =
        (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (squeeze Φ hM hN hX B hK hγ).trans (profileDefectIntegral_eq hN B hγ)
  have h := (seed_hat Φ hN hX B hK hγ).eq_case hN (l := l) (by rwa [B.res_m])
    (E := (p + 1) * nrm (Y.f 0) ^ 2 / 2 - Φ.g -
      ipL ((B.res hN shE).prof (.const l)) ((B.res hN shE).prof (BoundedBorelProfile.const l).ceil))
    (by rw [res_f₀ hN B (.const l)]; linarith [le_inner_shiftedLabel Φ hγ])
    ((cap_le Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [res_f₀, inner_fil_hat_f_succ Φ hγ (B.compat _ _) 0] at h
  rw [res_f₀] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end AbcFoundations.JetTheory.Squeeze
