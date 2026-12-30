module

public import AbcConjecture.Foundations.HarderNarasimhan.FiniteCurves.Chains

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace FiniteCurves

omit [Infinite K] in
theorem integrable_step (c : Curve M) (χ : Subbundle₂ M → ℝ) (h₀ : χ (Subbundle₂.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (Subbundle₂.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_comp_chain c.anti c.fin (fun a ha => (le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (const_bot_le _)) χ h₀

omit [Infinite K] in
theorem integrable_degree_step₂ (c : Curve M) : Integrable fun a => (c.step a).dg := by
  simpa [(Subbundle₂.const_finDeg _).2] using integrable_step c Subbundle₂.dg (Subbundle₂.const_finDeg _).2

def curveOf (y : CurveFiltration Λ M) (fin : (range y.step).Finite) (F : Cv Λ M → Subbundle₂ M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).FinDeg) (top : F ⊤ = Subbundle₂.const ⊤) (bot : F ⊥ = Subbundle₂.const ⊥) : Curve M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := Fil.exists_lt_step_eq fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := Fil.exists_within fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := Fil.exists_within fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem gen_eq_cst {f : ℕ} {𝔟 : Subbundle₂ M} {S : M.Sub Unit} (e : 𝔟 = Subbundle₂.const S) (h : 𝔟.FinDeg) :
    Cv.gen Λ f 𝔟 h = Cv.cst Λ S := by
  subst e; exact Subtype.ext (gen_const f S h)

theorem eventually_curve {y : CurveFiltration Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).dg ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : Curve M, dist y (c.toStrongCurve Λ f) ≤ ε ∧ c.dg / Λ.Q f ≤ y.dg + ε := by
  obtain ⟨R, hR⟩ := Fil.exists_within fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [eventually_chain' fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := curveOf y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : Fil.Within (c.toStrongCurve Λ f) R :=
    ⟨fun a ha => (gen_eq_cst ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans Cv.cst_top,
      fun a ha => (gen_eq_cst ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans Cv.cst_bot⟩
  have near : ∀ a, d1 (y.step a) ((c.toStrongCurve Λ f).step a) ≤ δ := fun a => (good _ (mem a)).near
  refine ⟨c, (Fil.dist_le_of_near R.coe_nonneg hR hc (fun a => (rel_le_d1 _ _).trans (near a))
    fun a => (rel_le_d1 _ _).trans ((d1_comm _ _).trans_le (near a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have excess : ∫ a, ((c.step a).dg / Λ.Q f - (y.step a).dg.toReal) ≤ 2 * R * δ :=
    hR.integral_le R.coe_nonneg fin (fun x => (F x).dg / Λ.Q f - x.dg.toReal)
      (by simp [bot, (Subbundle₂.const_finDeg _).2, degree_bot₂]) (by simp [top, (Subbundle₂.const_finDeg _).2, curve_degree_top])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_degree_step₂ c).div_const _)
    (Fil.integrable_comp_step fin (fun S => S.dg.toReal) (by simp [degree_bot₂]) (by simp [curve_degree_top])), integral_div] at excess
  rw [CurveFiltration.dg, curveDegree_eq_of_finite fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 excess).trans (add_le_add_right δ₂ _)

theorem eventually_curve_near (ξ : CurveFiltration Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : Curve M, dist ξ (c.toStrongCurve Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, near⟩ := exists_finite ξ (half_pos hε)
  filter_upwards [eventually_curve fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.toStrongCurve Λ f)]⟩

theorem eventually_exists_curve_degree_le {ξ : CurveFiltration Λ M} (h : ξ.HasFiniteCurveDegree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : Curve M, dist ξ (c.toStrongCurve Λ f) ≤ ε ∧ c.dg / Λ.Q f ≤ ξ.dg + ε := by
  obtain ⟨y, fin, hy, near, le⟩ := exists_finite_degree_le h (half_pos hε)
  filter_upwards [eventually_curve fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.toStrongCurve Λ f)], by linarith⟩

end FiniteCurves
end HarderNarasimhan
end AbcFoundations
