module

public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.SpectralMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure.Spec
open HCone Hadamard Member IntervalCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : Member a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem lo_le : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem adm_inv : Adm S.n fun x => x⁻¹ :=
  .of_bound measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem NW_short_interval_le {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : Adm S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    MemberDifferenceFunctional X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (ipL X (S.J.I ψ) - ipL (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht0 : 0 < t := hlo.trans_le ht.1
  have hz := S.adm_inv hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp ht0).le]
  have hr := (adm_step (n := S.n) (p := p) t).smul c
  have hrz : (fun x => c * step p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [step, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [Member.smul_smul, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp ht0)).ne', Member.one_smul] at hle
  obtain ⟨D, hD⟩ := hle.congr (eqv_symm (S.J.eqv_smul c (adm_step t) hr (.of_forall fun _ => rfl))) (eqv_refl X)
  have hC := S.J.isSum hr (hz.sub hr hrz) hz (.of_forall fun x => by ring)
  have h := NW_le_half_sub_add hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.ip (hz.sub hr hrz) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.sub hr hrz).integrable_mul hψ) (hψ.integrable.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [step, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' ht0.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem inv_le : MemberLe (S.J.I fun x => x⁻¹) X := by
  have hz := S.adm_inv hlo
  refine le_of_memberDifferenceFunctional_le (S.base hz) (sub_nonpos.1 (nonpos_of_local (lo_le hlo) one_pos S.supp
    (fun ψ => MemberDifferenceFunctional X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (ipL X (S.J.I ψ) - ipL (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.NW_short_interval_le hlo ht hψ hs) hz))
  have hs := S.J.isSum hφ hψ hχ (.of_forall h)
  have h₁ := NW_subadditive_right hs X (S.J.I fun x => x⁻¹)
  have h₂ := memberInner_sum_right hs (S.base hφ) (S.base hψ)
  have h₃ := memberInner_sum_right hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem mul_memberInner_le_step {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : Compat X W) (h : Compat (S.J.I (step p s)) W) :
    s * ipL X W ≤ ipL (S.J.I (step p s)) W := by
  have := (S.lower s hs).memberInner_le_of_le (compatible_smul_left hX _) h
  rwa [memberInner_smul_left, Real.coe_toNNReal _ h0] at this

theorem memberInner_short_interval_le {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : Adm S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    ipL X (S.J.I ψ) - ipL (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.adm_inv hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.mul_memberInner_le_step hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (adm_step _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.ip (adm_step _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((adm_step (n := S.n) (p := p) (t - δ)).integrable_mul hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.ip hz hψ, ← integral_sub i₁ (hz.integrable_mul hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.integrable_mul hψ)) (hψ.integrable.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [step, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem inv_eqv : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.adm_inv hlo
  have a₁ : Adm S.n fun _ => 1 := .const zero_le_one
  have h₁ := nonpos_of_local (lo_le hlo) (half_pos hlo) S.supp
    (fun ψ => ipL X (S.J.I ψ) - ipL (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.isSum hφ hψ hχ (.of_forall h)
      have h₂ := memberInner_sum_right hs (S.base hφ) (S.base hψ)
      have h₃ := memberInner_sum_right hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.memberInner_short_interval_le hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.inv_le hlo
  have hOc : ∀ {ψ}, Adm S.n ψ → Compat O (S.J.I ψ) := fun hψ => hO.compat_of_isSum_right (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.ipL (S.J.compat hz a₁) (hOc a₁)
  have h₃ := S.mul_memberInner_le_step (half_pos hlo).le ((half_le_self hlo.le).trans (lo_le hlo)) (sum_compatible_right hO)
    (hOc (adm_step _)).symm
  have h₄ : Eqv (S.J.I (step p (lo / 2))) (S.J.I fun _ => 1) := S.J.eqv a₁ (adm_step _) (S.supp.mono fun x hx => by
    rw [step, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [memberInner_congr h₄ (eqv_refl O), memberInner_comm (S.J.I _) O] at h₃
  have h₅ : ipL X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.ipL hO.1 (compatible_self O)
  have h₇ := eqv_zero (hOc hz) (by linarith [hO.1.memberInner_nonneg])
  exact sum_unique (isSum_zero (compatible_self _)) (isSum_congr hO (eqv_refl _) h₇ (eqv_refl _))

end AbcFoundations.JetTheory.OrthogonalMeasure.Spec
