import PCurvature.Germs.CauchyDerivatives
import PCurvature.VectorBundles.PeakSections
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace PCurvatureTheory.Germ
open Polynomial Matrix Metric
open scoped PowerSeries

variable {P : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_near_one {A : Matrix ι ι ℂ} {ε : ℝ} (h₀ : 0 ≤ ε) (hε : Fintype.card ι * ε ≤ 1 / 2) (h : ∀ a b, ‖(A - 1) a b‖ ≤ ε) :
    IsUnit A.det ∧ ∀ a b, ‖A⁻¹ a b‖ ≤ 2 := by
  have H (v) : ‖v‖ ≤ 2 * ‖A *ᵥ v‖ := by
    have : ‖(A - 1) *ᵥ v‖ ≤ 1 / 2 * ‖v‖ := (NormLE.of_entries (P := ∅) (fun _ _ => h) h₀).mono hε 0 0 v
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_le_norm_add_norm_sub (A *ᵥ v) v]
  have u : IsUnit A.det := A.isUnit_iff_isUnit_det.1 <| mulVec_injective_iff_isUnit.1 fun v w e => by
    simpa [mulVec_sub, e, sub_eq_zero] using H (v - w)
  refine ⟨u, fun a b => (norm_le_pi_norm (A⁻¹.col b) a).trans ((H _).trans ?_)⟩
  rw [← mulVec_single_one, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, Pi.norm_single]; simp

theorem differentiableOn_inv {A : ℂ → Matrix ι ι ℂ} {U} (h : ∀ a b, DifferentiableOn ℂ (A · a b) U) (u : ∀ z ∈ U, IsUnit (A z).det) (a b) :
    DifferentiableOn ℂ (fun z => (A z)⁻¹ a b) U := by
  have D {A : ℂ → Matrix ι ι ℂ} (h : ∀ a b, DifferentiableOn ℂ (A · a b) U) : DifferentiableOn ℂ (fun z => (A z).det) U := by
    simp only [det_apply']; exact .fun_sum fun σ _ => .const_mul (.fun_finsetProd fun i _ => h _ _) _
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine ((D h).inv fun z m => (u z m).ne_zero).mul (D fun c d => ?_)
  by_cases e : c = b <;> simp [updateRow_apply, e, h]

theorem exists_frame (h₀ : 0 ∉ P) {e : ℕ} (he : 0 < e) (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ C : ℕ,
    ∀ (M : Cochain P (Matrix ι ι ℂ)) (n : ℕ), IsRep e M → (∀ i j a b, ‖M i j a b‖ ≤ 2 ^ n) → 0 < n →
    ∃ G H : Matrix ι ι ℂ⟦X⟧, G * H = 1 ∧ G.map PowerSeries.constantCoeff = 1 ∧ (∀ b, (G · b) ∈ germs M (far · ^ (C * n))) ∧
      ∀ a b j, ‖PowerSeries.coeff j (H a b)‖ ≤ C ^ j := by
  obtain ⟨C, r', hr', peak⟩ := exists_peak h₀ he
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Chart.mem_nhds (Chart.mem_at h₀)) (closedBall_mem_nhds 0 hr'))
  set d := Fintype.card ι
  refine ⟨2 * d + C * (d + 1) + ⌈(4 * d + 1) / r⌉₊, fun M n hM le hn => ?_⟩
  have hd : (d : ℝ) * 2 ^ n ≤ 2 ^ (d + n) := by rw [pow_add]; gcongr; exact mod_cast d.lt_two_pow_self.le
  choose f hf big near using fun b => peak _ (ι → ℂ) M (d + n) hM ((NormLE.of_entries le (by positivity)).mono hd) (by omega) (Pi.single b 1)
  simp only [Pi.norm_single, norm_one, one_mul] at big near
  let F (z) : Matrix ι ι ℂ := of fun a b => f b (.at P 0) z a
  have N (z) (m : z ∈ ball 0 r) (a b) : ‖(F z - 1) a b‖ ≤ 1 / 2 ^ (d + n) := by
    simpa [F, one_apply, Pi.single_apply] using (norm_le_pi_norm _ a).trans (near b z (mem_closedBall_zero_iff.1 (sub m).2))
  choose u inv using fun z m => inv_near_one (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul]; grw [← hd, ← le_self_pow₀ one_le_two hn.ne']) (N z m)
  have m₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have n₀ := ball_mem_nhds (0 : ℂ) hr
  have dF (a b) : DifferentiableOn ℂ (F · a b) (ball 0 r) := (differentiableOn_pi.1 ((hf b).holo _) a).mono fun z m => (sub m).1
  have dG (a b) : DifferentiableOn ℂ (fun z => (F z * (F 0)⁻¹) a b) (ball 0 r) := .fun_sum fun c _ => (dF a c).mul_const _
  have dH (a b) : DifferentiableOn ℂ (fun z => (F 0 * (F z)⁻¹) a b) (ball 0 r) := .fun_sum fun c _ => (differentiableOn_inv dF u c b).const_mul _
  refine ⟨of fun a b => series fun z => (F z * (F 0)⁻¹) a b, of fun a b => series fun z => (F 0 * (F z)⁻¹) a b, ?_, ?_, fun b => ?_, fun a b j => ?_⟩
  · refine Matrix.ext fun a b => (series_matrix_mul (fun a b => (dG a b).analyticAt n₀) (fun a b => (dH a b).analyticAt n₀) a b).symm.trans ?_
    rw [series_congr (g := fun _ => (1 : Matrix ι ι ℂ) a b) (Filter.eventually_of_mem n₀ fun z m => by
      simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (u 0 m₀), mul_nonsing_inv _ (u z m)])]
    simp [one_apply]
  · ext a b; simp [mul_nonsing_inv _ (u 0 m₀)]
  · have mem (c) : (fun a => series (F · a c)) ∈ germs M (far · ^ (C * (d + n))) := ⟨f c, hf c, big c, fun _ => rfl⟩
    convert mono (sum_mem h₀ (s := .univ) fun c _ => smul_mem (mem c) ((F 0)⁻¹ c b)) fun z _ => ?_ using 1
    · funext a
      simp only [of_apply, mul_apply, mul_comm (F _ a _)]
      simp [series_sum fun c _ => ((dF a c).const_mul ((F 0)⁻¹ c b)).analyticAt n₀, series_const_mul]
    have := far_pos z
    calc _ ≤ ∑ c : ι, 2 * far z ^ (C * (d + n)) := by gcongr; exact inv 0 m₀ _ _
      _ = (2 * d : ℕ) * far z ^ (C * (d + n)) := by simp [d]; ring
      _ ≤ far z ^ (2 * d + C * (d + n)) := by grw [natCast_le_far_pow (2 * d) z, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (one_le_far z) (by nlinarith [Nat.le_mul_of_pos_right (2 * d + C * d) hn, Nat.zero_le (⌈(4 * d + 1) / r⌉₊ * n)])
  · have one (a b) : ‖(1 : Matrix ι ι ℂ) a b‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    obtain rfl | hj := eq_or_ne j 0
    · simpa [mul_nonsing_inv _ (u 0 m₀)] using one a b
    have two (c) : ‖F 0 a c‖ ≤ 1 + 1 := (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add (one a c) ((N 0 m₀ a c).trans (div_le_self zero_le_one (one_le_pow₀ one_le_two))))
    refine (norm_coeff_series_le (c := (4 * d + 1) ^ j) hr (dH a b) (fun z m => ?_) j).trans ?_
    · refine (norm_sum_le_of_le _ fun c _ => norm_mul_le_of_le (two c) (inv z m c b)).trans (le_trans ?_ (le_self_pow₀ (by simp) hj))
      simp [d]; linarith
    · rw [← div_pow]; gcongr; exact (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _))

theorem exists_span (h₀ : 0 ∉ P) {e : ℕ} (he : 0 < e) (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ C : ℕ,
    ∀ (M : Cochain P (Matrix ι ι ℂ)) (k : ℕ), IsRep e M → (∀ i j a b, ‖M i j a b‖ ≤ 2 ^ k) → 0 < k →
    ∃ s : Finset ℂ⟦X⟧, s.card ≤ C * k ∧ ∀ y ∈ germs M (pole P · ^ k), ∀ a, y a ∈ Submodule.span ℂ (s : Set ℂ⟦X⟧) := by
  classical
  obtain ⟨C, frame⟩ := exists_frame h₀ he ι
  obtain ⟨D, hD⟩ := exists_punctures_mul_pole_le P
  refine ⟨Fintype.card (ι × ι) * (D + C + 1), fun M k hM le hk => ?_⟩
  obtain ⟨G, H, GH, -, mem, -⟩ := frame _ k hM.dual (fun i j a b => le j i b a) hk
  set q := (punctures P ^ k).toPowerSeries
  have hq : q⁻¹ * q = 1 := PowerSeries.inv_mul_cancel _ (by simp [q, coeff_zero_eq_eval_zero, eval_punctures_eq_zero, h₀])
  refine ⟨Finset.image₂ (fun (p : ι × ι) j => PowerSeries.X ^ j * (q⁻¹ * H p.1 p.2)) .univ (.range (D * k + C * k + 1)), ?_, fun y hy a => ?_⟩
  · grw [Finset.card_image₂_le, Finset.card_univ, Finset.card_range, mul_assoc]; gcongr; linarith
  have hy : q • y ∈ germs M (1 * far · ^ (D * k)) := mono (mul_mem h₀ hy _) fun z hz => by
    have := pole_pos P z
    rw [eval_pow, norm_pow, ← mul_pow, one_mul, pow_mul]; gcongr; exact hD z hz
  choose p deg _ hp using fun b => pairing h₀ hy (c' := 1) (k' := C * k) (mono (mem b) (by simp))
  have E : y = (fun b => (p b : ℂ⟦X⟧)) ᵥ* (q⁻¹ • H) := by
    rw [show (fun b => (p b : ℂ⟦X⟧)) = (q • y) ᵥ* G from funext fun b => (hp b).symm.trans (dotProduct_comm _ _),
      vecMul_smul, vecMul_vecMul, GH, vecMul_one, smul_smul, hq, one_smul]
  rw [E]
  refine Submodule.sum_mem _ fun b _ => ?_
  beta_reduce
  rw [(p b).as_sum_range' _ (Nat.lt_succ_of_le (deg b)), ← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [coeToPowerSeries.ringHom_apply, ← smul_X_eq_monomial, coe_smul, smul_mul_assoc, coe_pow, coe_X]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image₂.2 ⟨(b, a), Finset.mem_univ _, j, hj, rfl⟩))

end PCurvatureTheory.Germ
