module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.ClassStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace ClassDeriv

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem frameOrd_D {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : O K (constDepth 2 (m + 1))}
    (h : P ∈ frameOrd p K m θ e g) (I : Mon (constDepth 2 (m + 1))) :
    D p K I P ∈ frameOrd p K m θ e (g - (e + m + 1) * deg p 1 I) := by
  simp only [frameOrd, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, D_comp, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdeg : deg p 1 L = deg p 1 J + deg p 1 I := by
    have htw : tw p L = tw p J + tw p I := by simpa using hL
    simp only [deg_eq_tw, htw, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [ordGe, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hdeg]; ring

end ClassDeriv

open ClassDeriv in
theorem classDeriv : ClassDeriv := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ deg p 1 I := deg_nonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [formClass, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hv⟩ := hP
  refine ⟨?_, fun v e he her => ?_⟩
  · have h := D_dLe I hd
    rw [mem_dLe] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := frameOrd_D (hv v e he her) I
    simp only [frameOrd, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hJ := h J
    rw [ordGe, mem_restrictSupport_iff] at hJ ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hJ ha)
    have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * deg p 1 I ≤ 2 * (m + 1) * e * deg p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * deg p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end AbcNumberFields.BinaryForm.Cert
