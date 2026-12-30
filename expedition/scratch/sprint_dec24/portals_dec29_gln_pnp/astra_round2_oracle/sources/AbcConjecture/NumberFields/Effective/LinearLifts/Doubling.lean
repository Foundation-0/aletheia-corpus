import AbcConjecture.NumberFields.Effective.LinearLifts.Statement
import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Step

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.Double HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

private theorem inv_pow_six_le_unitErr {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ unitErr t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [unitErr, pow_succ, div_eq_mul_inv]
  gcongr

private theorem unitErr_le {t : ℝ} (ht : 1 ≤ t) : unitErr t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem doublingOf : DoublingOf := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide hFL hj hz hzJ hε₁ hε₂ hD₁ hD₂ h₁ h₂
  have ok := wide.ok
  have hal := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, hrem⟩ := AbcNumberFields.LiftsT.remove_Y (n := n) hA h₀ 4 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in AbcNumberFields.LiftsT.adm, P s) → P s := fun h => AbcNumberFields.LiftsT.eventually_adm.1 h s ok
  have hrem := ev hrem
  have hvars := ev (AbcNumberFields.LiftsT.dbl_vars n (C₀ := 10) (by omega))
  have hloc := ev (AbcNumberFields.LiftsT.dbl_loc n h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)))
  have fit := ev (AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (AbcNumberFields.LiftsT.ev_Del n (C₀ := 10) (by omega))
  obtain ⟨-, hslope⟩ := ev AbcNumberFields.LiftsT.ev_slope
  have hti := ev (AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 8 6 (AbcNumberFields.LiftsT.T_num (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale
  have hκ := ev (AbcNumberFields.LiftsT.ev_lam 2 7 (AbcNumberFields.LiftsT.T_num (by norm_num)) (by omega))
  have hJl := ev (AbcNumberFields.LiftsT.ev_J 2 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)))
  obtain ⟨ht, htl, hlJ⟩ := ev AbcNumberFields.LiftsT.ev_pos
  have ht8 := ev (AbcNumberFields.LiftsT.ev_t 16 (AbcNumberFields.LiftsT.T_num (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.pow_lam (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  have hJ : 16 ≤ s.J := ht8.trans (htl.trans hlJ)
  obtain ⟨hQ, -, hlog⟩ := log_floor_exp_half_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.TowerInterpolant j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => Ga_one_eq_G_succ _ j
  have zero : ∀ p, (𝒮 p).T.TowerInterpolant j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [Tower.TowerInterpolant, boxConvexCombination]
  set k := halves (tt s) + 2 with hk
  have sX := hasSize_sized (J := s.J) (z := z / 2 + s.Del n 10) (by linarith) (by linarith) 0
  have sY := hasSize_sized (J := s.J) (z := z - Real.log (floorExpHalf z)) (by linarith) (by linarith) 1
  obtain ⟨sL, hg, hE'⟩ := hvars z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have hkl : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ tt s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ tt s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, halves, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (node k v) (by
    simpa [node] using (Nat.cast_le.2 v.2.le).trans hkl)
  choose E' hE' using hE'
  choose E₁ E₂ unif near hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.TowerInterpolant j 1) ((𝒮 p).T.G j) _ _
    (floorExpHalf z) (E' p) (isNormalPoint_Ga _ hj m₁) (zero p ▸ isNormalPoint_Ga _ hj m₀) (Ga_le_FZ _ hj m₁) (zero p ▸ Ga_le_FZ _ hj m₀) sX.loc sY.loc
    (fit z _ (by linarith) sL) (hE' p).1 (hE' p).2.1 (hE' p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ sX
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : AbcNumberFields.LiftsT.Setup d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, sX.loc, sY.loc, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    unif, fun p v => hat_shift (by linarith) (unif p) (near p) (hg v)⟩
  obtain ⟨w, hrat, hred⟩ := fibre (Q := floorExpHalf z) U hA wide hFL hj hQ (by linarith) hε₁ hε₂ hD₁ hD₂
  have t1 : 1 ≤ tt s := by linarith
  have u6 := inv_pow_six_le_unitErr t1
  have u5 := unitErr_le t1
  have e5 : (tt s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (tt s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (tt s)⁻¹ ^ 5 ≤ (tt s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have hti' : 8 * s.ti 1 ≤ unitErr (tt s) := hti.trans u6
  have hsl : slope s * Real.log (floorExpHalf z) ≤ s.lam * s.J :=
    mul_le_mul hslope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have ti₀ := pos 1
  have hfin := hrem 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * unitErr (tt s)) _ _ w _ hj m₁ (by linarith) sL hrat ?_ hred hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine AbcNumberFields.LiftsT.atSize_mono hfin le_rfl ?_
    have := pow_add_pow_le (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using hJl
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : er s 5 = (tt s)⁻¹ ^ 5 := rfl
    linarith

end AbcNumberFields.E.LiftsS
