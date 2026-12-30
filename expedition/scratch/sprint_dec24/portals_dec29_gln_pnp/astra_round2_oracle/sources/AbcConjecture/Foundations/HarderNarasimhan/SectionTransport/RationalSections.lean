module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.GenericFibers
public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
open HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

def lab (D : Data M k) (v : Fin k) (a : ℤ) : Submodule K M.W := el ((D.z v).step a)

variable {D : Data M k} {b : Fin k → K}
theorem antitone_label (v : Fin k) : Antitone (lab D v) := fun _ _ h => elements_mono ((D.z v).anti (Int.cast_le.2 h))
theorem label_eq_bot (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : lab D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = nodeMat (b v : OnePoint K))
include hg
theorem injective_nodes : Function.Injective b := fun v w h => by_contra fun hne => by
  simpa [hg, nodeMat, h] using D.apart hne
theorem linearFormProduct_eq : D.linearFormProduct = nodePolynomial b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, rowLinearForm, nodeMat, sub_eq_add_neg]
theorem mem_Gam {e : ℕ} {x : Fin e → M.W} : x ∈ (D.Gam e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ lab D v (D.R v - (j : ℕ))) ∧ act M.W (formMat (nodeMat (b v : OnePoint K)) e) u = x := by
  rw [Data.Gam, ← Finset.inf_univ_eq_iInf, PP.Sub.mem_finset_inf]
  simp only [Finset.mem_univ, forall_const, PP.Sub.mem_map, mem_directSumSub, hg, lab, mem_elements_iff₂, Int.cast_sub, Int.cast_natCast]

theorem sec_of_mem_Gam {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.Gam e).1) {c : ℤ} (hc : c + e ≤ D.RR + 1) :
    Sec b (lab D) c ((pol (nodePolynomial b D.R))⁻¹ • emb K e x) := by
  refine ⟨fun v => ?_, fun s hs => smul_mem_locAt (inv_mem (eval_nodePolynomial_ne_zero _ hs)) (mem_locAt_of_hasVal (hasVal_emb s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_Gam hg).1 hx v
    obtain ⟨q, hq, e⟩ := exists_nodePolynomial_eq_pow_mul D.R (injective_nodes hg) v
    rw [emb_formMat, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert tmul_mem_Lam _ (inv_mem hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, pol_uni, neg_sub, zpow_sub₀ (uni_ne_zero _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [emb_apply, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine tmul_mem_locAt (mem_infty c (nodePolynomial_ne_zero _ _) ?_) trivial
    rw [natDegree_X_pow, natDegree_nodePolynomial]
    have := j.2
    rw [Data.RR] at hc
    omega

theorem emb_mem_gen {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.Gam e).1) {c : ℤ} (hc : c + e ≤ D.RR + 1) :
    emb K e x ∈ gen b (lab D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (pol_ne_zero (nodePolynomial_ne_zero b D.R)))).1
    (Submodule.subset_span (sec_of_mem_Gam hg hx hc))

theorem emb_mem_gen_of_mem_sections {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.GeneratedSections e e').1) {c : ℤ}
    (hc : c + e ≤ D.RR + 1) : emb K e' x ∈ gen b (lab D) c := by
  have hJ : (D.GeneratedSections e e').1 ≤ ((gen b (lab D) c).restrictScalars K).comap (emb K e') := by
    rw [Data.GeneratedSections, ← Finset.sup_univ_eq_iSup, PP.Sub.coe_finsetSup]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, emb_mulBy hi]
    exact Submodule.smul_mem (gen b (lab D) c) _ (emb_mem_gen hg hγ hc)
  exact hJ hx

theorem emb_mem_gen_of_hFam {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.hFam e e).1) {c : ℤ} (hc : c + e ≤ D.RR + 1) :
    emb K e y ∈ gen b (lab D) c := by
  have h := emb_mem_gen_of_mem_sections hg (c := c) (by omega) (PP.Sub.mem_comap.1 hy) (by omega)
  rw [linearFormProduct_eq hg, emb_mulBy (by simp [natDegree_nodePolynomial, Data.RR, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (pol_ne_zero (nodePolynomial_ne_zero _ _))).1 h

theorem coeff_mem_label {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ Lam (b v) (lab D v))
    (h : ∑ j : Fin e, pol ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = pol (nodePolynomial b D.R) • w) (j : Fin e) :
    u j ∈ lab D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := exists_nodePolynomial_eq_pow_mul D.R (injective_nodes hg) v
  have hr := co_mem_of_Lam (antitone_label v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine coeff_eq_zero_of_dvd (c := b v) (fun j => φ (u j)) j
    (pow_dvd_of_mem (mul_mem (pol_mem (b v) q) hr) ?_)
  have hu : uni (b v) ^ D.R v = uni (b v) ^ ((j : ℕ) + 1) * uni (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (uni_ne_zero _)]
    congr 1; push_cast; ring
  rw [← co_sum, h, map_smul, e, map_mul, map_pow, pol_uni, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem exists_mem_Gam {c : ℤ} {w} (hw : Sec b (lab D) c w) {e : ℕ} (he : (D.RR : ℤ) < c + e) :
    ∃ x ∈ (D.Gam e).1, emb K e x = pol (nodePolynomial b D.R) • w := by
  have hP := pol_ne_zero (nodePolynomial_ne_zero b D.R)
  obtain ⟨e', y, hy⟩ := exists_emb (w := pol (nodePolynomial b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact smul_mem_locAt (pol_mem s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := exists_nodePolynomial_eq_pow_mul D.R (injective_nodes hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, pol_uni]
      exact smul_mem_locAt (pol_mem _ q) (pow_smul_mem_locAt (label_eq_bot v) (hw.node v))
  obtain ⟨x, hx⟩ := exists_emb_of_infty y (nodePolynomial_ne_zero b D.R) (c := c) (e := e) (by rwa [natDegree_nodePolynomial])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (mem_Gam hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (formMat (nodeMat (b v : OnePoint K)) e).det :=
    (formMat_det (by rw [det_nodeMat]; exact one_ne_zero) e).isUnit
  have hu : act M.W (formMat (nodeMat (b v : OnePoint K)) e)
      (act M.W (formMat (nodeMat (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [act_act, Matrix.mul_nonsing_inv _ hd, act_one]
  exact ⟨_, coeff_mem_label hg v (hw.node v) (by rw [← emb_formMat, hu, hx, hy]), hu⟩

theorem mem_fib_of_gen {c : ℤ} {w} (hw : w ∈ gen b (lab D) c) {s : K} {x : M.W} (hx : HasVal s w x) :
    x ∈ el ((D.hn.fib (s, 1)).step c) := by
  refine mem_fib (D.labelWordSubbundle (D.idx c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := exists_mem_Gam hg hw (e := D.idx c) (by rw [Data.idx, Int.ceil_intCast]; omega)
  exact ⟨_, nodePolynomial_ne_zero b D.R, _, y, D.Gam_le_hFam le_rfl hy, e.symm⟩

theorem exists_gen {c : ℤ} {s : K} {x : M.W} (hx : x ∈ el ((D.hn.fib (s, 1)).step c)) :
    ∃ w ∈ gen b (lab D) c, HasVal s w x := by
  rw [D.hnCurve_fiber_step, D.labelWordSubbundle_fib _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ hasVal_emb s _ y⟩
  rcases le_or_gt (c + D.idx c) (D.RR + 1) with hc | hc
  · exact emb_mem_gen_of_hFam hg hy hc
  · have h₀ : D.idx c = 0 := by rw [Data.idx, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.idx c)) := h₀ ▸ Fin.isEmpty
    simp [emb_apply]

end AbcFoundations.JetTheory.SectionTransport
