import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone

private theorem succ_injective {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem dist_mixR_left_le {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (boxConvexCombination α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (boxConvexCombination α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [smul_box_smul, one, one_smul, boxConvexCombination]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        dist_box _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, HCone.dist_smul, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : Tower W n l η) (hj : j < n)
  {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂))
include hj hE

private theorem nrm_line (hl : 0 ≤ lo η l) (σ : ℤ) :
    nrm (line T j E₁ E₂ σ) = lineNorm η l j ∧ (line T j E₁ E₂ σ).mean = 0 := by
  have hL := Double.uniform_linearForm hE σ
  have h₂ := (unif_pair_iff.1 hE).2.1
  have sq := WindowTowerLifts.nrm_label (T.GIsNormalPoint (j + 1) hj) (T.GIsNormalPoint j hj.le).eqv hE σ
  rw [(T.G_nrm (j + 1) hj E₁ (unif_pair_iff.1 hE).1).1, (T.G_nrm j hj.le E₂ h₂).1] at sq
  have hsq : nrm (T.G (j + 1) (ln E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * wd η) := by
    rw [show (2 * j + 1) * wd η = ((j + 1 : ℕ) : ℝ) * wd η + j * wd η by push_cast; ring, ← sq,
      Real.sqrt_sq (nrm_nonneg _)]
  have hlab : line T j E₁ E₂ σ = loNNReal η l • (T.G (j + 1) (ln E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [line, Double.lab, Double.Ga_one_eq_G_succ]
  refine ⟨by rw [hlab, nrm_smul, loNNReal, Real.coe_toNNReal _ hl, hsq, lineNorm], ?_⟩
  rw [hlab, Fil.mean_smul, Fil.mean_box, mean_eq_zero_of_inInvariantPolarCone ((T.GIsNormalPoint (j + 1) hj).inN _ hL),
    mean_eq_zero_of_inInvariantPolarCone ((T.GIsNormalPoint j hj.le).inN _ h₂), add_zero, mul_zero]

private theorem family (room : Room p n t η l) : LineFamily W t η l (lineNorm η l j) (line T j E₁ E₂) := by
  have hw := Double.win room.par.η0 room.par.η4 (by linarith [room.par.l2])
  have lo0 : 0 < lo η l := by linarith [hw.lo_ge, room.par.l2]
  have t1 : 1 ≤ t := by linarith [room.big]
  have l3 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [room.pow, room.big]
  have k3 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := l3.trans (Nat.le_ceil l)
    exact_mod_cast this
  have kp : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [room.par.lp, room.par.l2])
  have k0 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨nrmσ, meanσ⟩ := nrm_line T hj hE lo0.le σ
  refine ⟨nrmσ, meanσ, fun g hg => ?_⟩
  have hα : 2 * Real.exp (wd η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one k0]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast k3
    linarith [hw.exp_le, hw.small]
  obtain ⟨norm, near⟩ := T.nodes_mix j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ k3
    (succ_injective (ZMod p) kp) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * nrm (line T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - nrm g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (hi η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * loNNReal η l)⁻¹ • g)
      (T.TowerInterpolant j (1 - 1 / ⌈l⌉₊) (ln E₁ E₂ σ) ⊞₂ T.TowerInterpolant j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * wd η) / ⌈l⌉₊ := by
    subst hg
    exact near
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(nrm_line T hj hE lo0.le _).1] at this
    rw [lineDegree]
    linarith
  have hL := Double.uniform_linearForm hE σ
  have hE₂ := (unif_pair_iff.1 hE).2.1
  have kinv : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one k0).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have kinv' : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [kinv.2], by linarith [kinv.1]⟩
  have d₁ : dist (T.TowerInterpolant j (1 - 1 / ⌈l⌉₊) (ln E₁ E₂ σ)) (T.TowerInterpolant j 1 (ln E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(wd η) := by
    rw [Double.Ga_one_eq_G_succ, Double.dist_interpolation_succ T hj kinv' hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(wd η) := by
    have := Double.dist_interpolation_succ T hj (α := 0) ⟨le_rfl, zero_le_one⟩ hE₂
    rwa [show T.TowerInterpolant j 0 E₂ = T.G j E₂ by simp [Tower.TowerInterpolant, boxConvexCombination], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.TowerInterpolant j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(wd η) :=
    (dist_mixR_left_le kinv _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * loNNReal η l with hc
  have c_eq : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, loNNReal, Real.coe_toNNReal _ lo0.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [c_eq, NNReal.coe_zero] at this
    exact (mul_pos k0 lo0).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • line T j E₁ E₂ σ = c • (T.TowerInterpolant j 1 (ln E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [line, Double.lab, smul_smul]
  have far : dist (c⁻¹ • g) (T.TowerInterpolant j 1 (ln E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * wd η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(wd η) + 1 / ⌈l⌉₊ * √(wd η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_box _ _ _ _).trans (add_le_add d₁.le d₂)))
  have sw : √(wd η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← room.width]
    exact Real.sqrt_le_sqrt hw.wd_le
  have sw0 : 0 ≤ √(wd η) := Real.sqrt_nonneg _
  have r2 : √(2 * wd η) = √2 * √(wd η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • line T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.TowerInterpolant j 1 (ln E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.TowerInterpolant j 1 (ln E₁ E₂ σ) ⊞₂ T.G j E₂) := HCone.dist_smul _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * wd η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(wd η) + 1 / ⌈l⌉₊ * √(wd η))) := by
        rw [← c_eq]
        exact mul_le_mul_of_nonneg_left far c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(wd η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) sw0)
          (by linarith [room.par.l2])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem lines : Lines := by
  intro p _ _ Wb n j t η l S E₁ E₂ room hj hE
  have fam := family S.T hj hE room
  refine ⟨fam, fun σ => ?_⟩
  obtain ⟨nrmσ, meanσ, curve⟩ := fam σ
  refine ⟨by rw [(S.inc_mean _).2, nrmσ], by rw [(S.inc_mean _).1, meanσ], fun g hg => ?_⟩
  have kp : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [room.par.lp, room.par.l2])
  obtain ⟨big, near⟩ := curve _ rfl
  rw [hg, ← S.inclusion_integerNodeFiber (succ_injective _ kp), (S.inc_mean _).2, ← S.inc_smul, S.inc_dist]
  exact ⟨big, near⟩

end AbcNumberFields.E.LiftsS
