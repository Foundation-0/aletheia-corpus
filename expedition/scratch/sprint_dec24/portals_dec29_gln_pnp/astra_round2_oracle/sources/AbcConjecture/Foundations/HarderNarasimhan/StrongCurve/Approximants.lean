module

public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve.FrobeniusDescent
public import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
namespace StrongCurve
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (Λ : Lev K)

def lab (f : ℕ) (x : FiberFiltration M) : FiberFiltration M := (Λ.Q f)⁻¹ • intPart (f * Λ.q ^ f) (Λ.Q f • x)

theorem level_smul_roundedLabel (f : ℕ) (x : FiberFiltration M) : Λ.Q f • lab Λ f x = intPart (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [lab, ← mul_smul, mul_inv_cancel₀ (Λ.Q_pos f).ne', one_smul]

theorem dist_levelRoundedLabel_le (f : ℕ) (x : FiberFiltration M) : dist (lab Λ f x) x ≤ √M.mass / Λ.Q f + dist (x.clip f) x := by
  have Q := (Λ.Q_pos f).ne'
  have clip : (Λ.Q f • x).clip (f * Λ.q ^ f : ℕ) = Λ.Q f • x.clip f := by
    rw [← Fil.smul_clip Q, Lev.Q, Nat.cast_mul, mul_comm]
  have round := Fil.dist_round (θ := 0) one_pos (Λ.Q f • x.clip f)
  refine (dist_triangle _ (x.clip f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.Q_pos f)), ← HCone.dist_smul, level_smul_roundedLabel, intPart, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendsto_levelRoundedLabel (hq : 1 < Λ.q) (x : FiberFiltration M) : Tendsto (lab Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [Lev.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((Fil.tendsto_clip x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (dist_levelRoundedLabel_le Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.mass).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M)

def app (f : ℕ) : CurveFiltration Λ M := (Λ.Q f)⁻¹ • (levData Λ N z f).hn.toStrongCurve Λ f

theorem app_fib (f : ℕ) (s : OnePoint K) : (app Λ N z f).fib s = hLev Λ N z s f := by
  rw [app, CurveFiltration.fib_smul, Curve.toStrongCurve_fib, hLev]

theorem isHarderNarasimhan_approximant (f : ℕ) : CurveFiltration.IsHarderNarasimhan₂ N (fun v => lab Λ f (z v)) (app Λ N z f) := by
  classical
  refine HarderNarasimhan.StrongCurve.isHarderNarasimhan_of_frobenius_iterate f ?_
  have e : Λ.Q f • CurveFiltration.frob^[f] (app Λ N z f) = (levData Λ N z f).hn.toStrongCurve Λ 0 := CurveFiltration.ext_fib _ _ fun s => by
    rw [CurveFiltration.fib_smul, HarderNarasimhan.StrongCurve.frob_iter_fib, app_fib, hLev, ← mul_smul, mul_inv_cancel₀ (Λ.Q_pos f).ne', one_smul,
      Λ.root_up, Curve.toStrongCurve_fib, Λ.root_zero]
  rw [e]
  refine Data.isHarderNarasimhan_toStrongCurve _ Λ _ _ (fun v => ((N.image (Λ.root f)).equivFin.symm v).1) (fun v => ⟨fun hv => ?_, ?_⟩)
    (fun v => (lin_nodeMat_eq_zero _ _).2 rfl) fun v => (level_smul_roundedLabel ..).symm
  · exact ⟨(N.image (Λ.root f)).equivFin ⟨v, hv⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem fib_zeroPt (c : Curve M) (s : OnePoint K) : c.fib (zeroPt (nodeMat s)) = c.fib (pt s) := by
  rcases zeroPt_nodeMat s with e | e
  · rw [e]
  · refine Fil.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).fib_smul _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem off_levData {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (levData Λ N z f).Off (zeroPt (nodeMat (Λ.root f s))) := by
  classical
  have off : (levData Λ N z f).Off (pt (Λ.root f s)) := ⟨pt_ne_zero _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.root f)).equivFin.symm v).2
    exact HarderNarasimhan.StrongCurve.root_injective f (e.trans ((lin_nodeMat_eq_zero _ _).1 h)) ▸ hw⟩
  rcases zeroPt_nodeMat (Λ.root f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data.lin, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem approximant_contact_bound (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : Curve M) :
    ip (app Λ N z f) (c.toStrongCurve Λ f) / ξ ≤ CurveFiltration.con s (ξ⁻¹ • hLev Λ N z s f) (c.toStrongCurve Λ f) := by
  classical
  have card : (N.image (Λ.root f)).card = N.card := Finset.card_image_of_injective N (HarderNarasimhan.StrongCurve.root_injective f)
  have ct := genericProduct_div_le_contact (levData Λ N z f) (by convert card ▸ h2) (by rw [det_nodeMat]; exact one_ne_zero)
    (off_levData Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [fib_zeroPt] at ct
  rw [app, coneInner_smul_left, Curve.inner_toStrongCurve, Curve.con_toStrongCurve, hLev, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.Q_pos f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ct (Λ.Q f).coe_nonneg

theorem exists_seq_curve (η : CurveFiltration Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → Curve M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).toStrongCurve Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ near _ using fun n : ℕ => η.exists_curve η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (near n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem contact_bound_of_tendsto {h : CurveFiltration Λ M} (hh : Tendsto (app Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : FiberFiltration M} (hx : Tendsto (hLev Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : CurveFiltration Λ M) : ip h η / ξ ≤ CurveFiltration.con s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := exists_seq_curve Λ η
  have lab : Tendsto (fun n => ξ⁻¹ • hLev Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × FiberFiltration M => p.1 • p.2) (HCone.continuous_smul.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((HarderNarasimhan.StrongCurve.tendsto_cone_inner (hh.comp hf) hc).div_const _) (HarderNarasimhan.StrongCurve.tendsto_con s lab hc)
    fun n => approximant_contact_bound Λ N z h2 hs hξ h0 (f n) (c n)

end StrongCurve
end AbcFoundations.JetTheory
