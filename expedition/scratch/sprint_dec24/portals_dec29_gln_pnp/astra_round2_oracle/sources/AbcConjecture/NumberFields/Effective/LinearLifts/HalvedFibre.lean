import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node lab)
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

namespace HalvedFibreOf

theorem half_le_lo {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem absorb {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ unitErr t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (half_le_lo t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ unitErr t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [unitErr, pow_succ, div_eq_mul_inv]
    gcongr
  have e3 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have e4 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have e5 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end HalvedFibreOf

open HalvedFibreOf in
theorem halvedFibreOf : HalvedFibreOf := by
  intro room curve track K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hFL hj hQ hlog he₁ he₂ hD₁ hD₂
  obtain ⟨h, hrat, good⟩ := curve U hA hW hj hQ hlog he₁ he₂ hD₁ hD₂
  obtain ⟨hT, hal, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tt s := (AbcNumberFields.LiftsT.T_num le_rfl).trans hT
  have hl : tt s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hal
  have hl1 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (eta s) s.lam := half_le_lo (by linarith) (by linarith)
  have hT2 : (2 : ℝ) ≤ total (tt s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + halves (tt s) / 2)
  have hL0 : (0 : ℝ) < lo (eta s) s.lam := by linarith
  have hTL : 1 ≤ (total (tt s) : ℝ) * lo (eta s) s.lam := by nlinarith
  have coe : (((total (tt s) * loNNReal (eta s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((total (tt s) : ℝ) * lo (eta s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, loNNReal, Real.coe_toNNReal _ hL0.le]
  have hne : total (tt s) * loNNReal (eta s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, loNNReal, Real.coe_toNNReal _ hL0.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(total (tt s) * loNNReal (eta s) s.lam)⁻¹ • h,
    (hrat.smul hA (total (tt s) * loNNReal (eta s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hTL)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := track (𝒮 p) (Q : ℤ) (room hW p) (hFL p) hj (U.unif p)
    have hT0 : total (tt s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hT2
      linarith
    set Z := hZ p.1 (node (halves (tt s) + 2)) (fun v => share v • U.x p v) Q
    set b := (𝒮 p).T.TowerInterpolant j 1 (ln (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : total (tt s) • line (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (total (tt s) * loNNReal (eta s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).inc b = (total (tt s) * loNNReal (eta s) s.lam)⁻¹ • (𝒮 p).inc ((total (tt s) * loNNReal (eta s) s.lam) • b) := by
      rw [Site.inc_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have d2 : dist ((𝒮 p).inc Z) ((𝒮 p).inc ((total (tt s) * loNNReal (eta s) s.lam) • b)) ≤
        total (tt s) * (3 * lo (eta s) s.lam * (unitErr (tt s) + (tt s)⁻¹ ^ 8)) := by
      rw [← e0, Site.inc_dist]
      calc dist Z _ = dist (total (tt s) • (total (tt s))⁻¹ • Z) (total (tt s) • line (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ hT0, one_smul]
        _ = total (tt s) * dist ((total (tt s))⁻¹ • Z) (line (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := HCone.dist_smul _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := absorb ht hl
    have heta : eta s = (tt s)⁻¹ ^ 2 := rfl
    rw [← heta] at key
    rw [Arith.reduceFil_smul, e1, HCone.dist_smul, coe]
    have tri := dist_triangle (A.reduceFiltration p.1 h) ((𝒮 p).inc Z) ((𝒮 p).inc ((total (tt s) * loNNReal (eta s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h14 : 14 = lo (eta s) s.lam * (14 / lo (eta s) s.lam) := by field_simp
    have hParameterPos : (0 : ℝ) < total (tt s) := by linarith
    have hsum : dist (A.reduceFiltration p.1 h) ((𝒮 p).inc Z) + total (tt s) * (3 * lo (eta s) s.lam * (unitErr (tt s) + (tt s)⁻¹ ^ 8)) ≤
        (total (tt s) : ℝ) * lo (eta s) s.lam * (ε₁ + ε₂ + 7 / 2 * unitErr (tt s)) := by
      have hp' : dist (A.reduceFiltration p.1 h) ((𝒮 p).inc Z) ≤ total (tt s) * (lo (eta s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h14] at hp'
      have : (total (tt s) : ℝ) * lo (eta s) s.lam * (14 / lo (eta s) s.lam + 3 * (tt s)⁻¹ ^ 8) ≤
          (total (tt s) : ℝ) * lo (eta s) s.lam * (unitErr (tt s) / 2) := by gcongr
      nlinarith
    linarith

end AbcNumberFields.E.LiftsS
