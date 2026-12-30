import PCurvature.DifferentialEquations.Charts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace PCurvatureTheory.Monodromy.Periods
open Complex Metric Topology Filter
open scoped ContDiff
variable {P : Finset ℂ} {s t : Set ℂ} {f g : ℂ → ℂ} {z : ℂ}

theorem exists_le_pole (P : Finset ℂ) (C : ℝ) : ∃ k : ℕ, ∀ z, C ≤ pole P z ^ k :=
  ⟨⌈C⌉₊, fun z => (Nat.le_ceil C).trans <| (natCast_le_far_pow _ z).trans <| pow_le_pow_left₀ (far_pos z).le (far_le_pole P z) _⟩

def moderate (P : Finset ℂ) (s : Set ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ s, ‖f z‖ ≤ pole P z ^ k}
  algebraMap_mem' c := (exists_le_pole P ‖c‖).imp fun _ h z _ => h z
  mul_mem' := fun ⟨k, h⟩ ⟨l, g⟩ => ⟨k + l, fun z hz => pow_add (pole P z) k l ▸ norm_mul_le_of_le (h z hz) (g z hz)⟩
  add_mem' := fun ⟨k, h⟩ ⟨l, g⟩ => ⟨k + l + 1, fun z hz => (norm_add_le_of_le (h z hz) (g z hz)).trans <| by
    have a := pow_le_pow_right₀ (one_le_pole P z) (k.le_add_right l)
    have b := pow_le_pow_right₀ (one_le_pole P z) (l.le_add_left k)
    rw [pow_succ]; nlinarith [two_le_pole P z, pow_pos (pole_pos P z) (k + l)]⟩

theorem moderate_of_le (hg : g ∈ moderate P t) (sub : s ⊆ t) (C : ℝ) (h : ∀ z ∈ s, ‖f z‖ ≤ C * ‖g z‖) : f ∈ moderate P s := by
  obtain ⟨k, hk⟩ := (moderate P t).smul_mem hg C
  refine ⟨k, fun z hz => ((h z hz).trans ?_).trans (hk z (sub hz))⟩
  simpa using mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (g z))

theorem moderate_mono (hg : g ∈ moderate P t) (sub : s ⊆ t) : g ∈ moderate P s := moderate_of_le hg sub 1 (by simp)

theorem moderate_of_cover {α : Type*} [Fintype α] {U : α → Set ℂ} {g : α → ℂ → ℂ} (hg : ∀ a, g a ∈ moderate P (U a))
    (h : ∀ z ∈ s, ∃ a, z ∈ U a ∧ f z = g a z) : f ∈ moderate P s := by
  choose k hk using hg
  refine ⟨Finset.univ.sup k, fun z hz => ?_⟩
  obtain ⟨a, m, e⟩ := h z hz
  exact e ▸ (hk a z m).trans (pow_le_pow_right₀ (one_le_pole P z) (Finset.le_sup (Finset.mem_univ a)))

theorem moderate_sum {α : Type*} {u : Finset α} {g : α → ℂ → ℂ} (h : ∀ a, g a ∈ moderate P s) : (fun z => ∑ a ∈ u, g a z) ∈ moderate P s :=
  Finset.sum_fn u g ▸ sum_mem fun a _ => h a

theorem moderate_prod {α : Type*} {u : Finset α} {g : α → ℂ → ℂ} (h : ∀ a, g a ∈ moderate P s) : (fun z => ∏ a ∈ u, g a z) ∈ moderate P s :=
  Finset.prod_fn u g ▸ prod_mem fun a _ => h a

theorem moderate_eval (p : Polynomial ℂ) : (p.eval ·) ∈ moderate P s := by
  have : id ∈ moderate P s := ⟨1, fun z _ => by simpa using (norm_le_far z).trans (far_le_pole P z)⟩
  simp only [Polynomial.eval_eq_sum_range]
  exact moderate_sum fun n => (moderate P s).smul_mem (pow_mem this n) _

theorem inv_le_pole {a : ℂ} (ha : a ∈ P) (z : ℂ) : ‖z - a‖⁻¹ ≤ pole P z := by
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_far z))
  rw [← Finset.mul_prod_erase _ _ ha]
  exact le_trans (by simp) (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun _ _ => by simp))

def sector₀ (k : Fin 4) (z : ℂ) : ℝ := expNegInvGlue ((z / I ^ (k : ℕ)).re / ‖z‖ - 1 / 4)

def sector (k : Fin 4) (z : ℂ) : ℂ := (sector₀ k z / ∑ l, sector₀ l z : ℝ)

theorem sum_sector₀_pos (hz : z ≠ 0) : 0 < ∑ l, sector₀ l z := by
  obtain ⟨k, hk⟩ := Chart.exists_side z
  have := norm_pos_iff.2 hz
  refine Finset.sum_pos' (fun _ _ => expNegInvGlue.nonneg _) ⟨k, by simp, expNegInvGlue.pos_of_pos ?_⟩
  rw [sub_pos, lt_div_iff₀ this]; linarith

theorem contDiffAt_sector (k : Fin 4) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (sector k) z := by
  have sm (k) : ContDiffAt ℝ ∞ (sector₀ k) z := expNegInvGlue.contDiff.contDiffAt.comp z <|
    ((reCLM.contDiff.comp (contDiff_id.div_const _)).contDiffAt.div (contDiffAt_norm ℝ hz) (by simpa)).sub contDiffAt_const
  exact ofRealCLM.contDiff.contDiffAt.comp z ((sm k).div (ContDiffAt.sum fun l _ => sm l) (sum_sector₀_pos hz).ne')

theorem norm_sector_le (k : Fin 4) (z : ℂ) : ‖sector k z‖ ≤ 1 := by
  have n (l) (_ : l ∈ Finset.univ) : 0 ≤ sector₀ l z := expNegInvGlue.nonneg _
  rw [sector, Complex.norm_of_nonneg (div_nonneg (n k (by simp)) (Finset.sum_nonneg n))]
  exact div_le_one_of_le₀ (Finset.single_le_sum n (by simp)) (Finset.sum_nonneg n)

theorem norm_fderiv_sector_le (k : Fin 4) (u : ℂ) : ∃ C, ∀ z ≠ 0, ‖fderiv ℝ (sector k) z u‖ ≤ C * ‖z⁻¹‖ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn (f := fun z => fderiv ℝ (sector k) z u) fun z hz =>
    (((contDiffAt_sector k (ne_of_mem_sphere hz one_ne_zero)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  refine ⟨C, fun z hz => ?_⟩
  have hom {c : ℝ} (hc : 0 < c) : sector k = fun w => sector k (c • w) := by
    ext w; simp [sector, sector₀, mul_div_assoc (c : ℂ), abs_of_pos hc, mul_div_mul_left _ _ hc.ne']
  have := hC (‖z‖⁻¹ • z) (by simp [hz])
  rw [hom (c := ‖z‖⁻¹) (by simpa), fderiv_comp_smul, mul_comm]
  simpa using mul_le_mul_of_nonneg_left this (norm_nonneg z⁻¹)

theorem sector_eq_zero {k : Fin 4} (hz : z ≠ 0) (h : (z / I ^ (k : ℕ)).re ≤ 0) : ∀ᶠ w in 𝓝 z, sector k w = 0 := by
  have c : ContinuousAt (fun z : ℂ => (z / I ^ (k : ℕ)).re / ‖z‖) z := .div (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [c.eventually (gt_mem_nhds ((div_nonpos_of_nonpos_of_nonneg h (norm_nonneg z)).trans_lt (by norm_num : (0 : ℝ) < 1 / 4)))] with w hw
  rw [sector, sector₀, expNegInvGlue.zero_of_nonpos (by linarith)]; simp

theorem exists_partition (P : Finset ℂ) : ∃ φ : Chart P → ℂ → ℂ, (∀ z ∉ P, ∑ i, φ i z = 1) ∧ (∀ i, ∀ z ∉ P, ContDiffAt ℝ ∞ (φ i) z) ∧
    (∀ i : Chart P, ∀ z ∉ P, z ∉ i.set → ∀ᶠ w in 𝓝 z, φ i w = 0) ∧ (∀ i, φ i ∈ moderate P (↑P)ᶜ) ∧
      ∀ i u, (fderiv ℝ (φ i) · u) ∈ moderate P (↑P)ᶜ := by
  have ne {z} (hz : z ∉ P) (a : P) : z - a ≠ 0 := fun e => hz (sub_eq_zero.1 e ▸ a.2)
  have sm {z} (hz : z ∉ P) (k) (a : P) : ContDiffAt ℝ ∞ (fun z => sector k (z - a)) z :=
    (contDiffAt_sector k (ne hz a)).comp (f := (· - a.1)) z (by fun_prop)
  have md (k) (a : P) : (fun z => sector k (z - a)) ∈ moderate P (↑P)ᶜ := ⟨0, fun z _ => by simpa using norm_sector_le _ _⟩
  refine ⟨fun i z => ∏ a, sector (i a) (z - a), fun z hz => ?_, fun i z hz => contDiffAt_prod fun a _ => sm hz _ a, fun i z hz n => ?_,
    fun i => moderate_prod fun a => md _ a, fun i u => ?_⟩
  · rw [← Fintype.prod_sum fun (a : P) k => sector k (z - a)]
    refine Finset.prod_eq_one fun a _ => ?_
    simp only [sector]
    rw [← ofReal_sum, ← Finset.sum_div, div_self (sum_sector₀_pos (ne hz a)).ne']; rfl
  · obtain ⟨a, ha⟩ := not_forall.1 n
    filter_upwards [((continuous_sub_right a.1).tendsto z).eventually (sector_eq_zero (ne hz a) (not_lt.1 ha))] with w hw
    exact Finset.prod_eq_zero (Finset.mem_univ a) hw
  · have (a : P) : (fun z => fderiv ℝ (sector (i a)) (z - a) u) ∈ moderate P (↑P)ᶜ := by
      obtain ⟨C, hC⟩ := norm_fderiv_sector_le (i a) u
      exact moderate_of_le (g := fun z => (z - a)⁻¹) ⟨1, fun z _ => by simpa using inv_le_pole a.2 z⟩ le_rfl C fun z hz => hC _ (ne hz a)
    refine moderate_of_le (moderate_sum (u := .univ) fun a => mul_mem (moderate_prod (u := Finset.univ.erase a) fun b => md (i b) b) (this a))
      le_rfl 1 fun z hz => ?_
    rw [fderiv_finsetProd fun a _ => (sm hz _ a).differentiableAt (by simp)]
    simp [fderiv_comp_sub]

end PCurvatureTheory.Monodromy.Periods
