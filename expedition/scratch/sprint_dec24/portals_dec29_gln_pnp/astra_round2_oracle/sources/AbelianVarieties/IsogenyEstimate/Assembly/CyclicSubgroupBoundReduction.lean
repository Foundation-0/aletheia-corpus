import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.CyclicSubgroupBoundExplicit
import AbelianVarieties.IsogenyEstimate.Assembly.FrameExistence
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.AssemblyStatements
import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.F.LogarithmicBoundAssembly

open IsogenyEstimate IsogenyEstimate.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem e10 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem e20 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem e21 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem lam_ne_zero (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (e20 fr) (e10 fr)

theorem lam_ne_one (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := e10 fr
  have h2 := e21 fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem root' (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem vieta (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have r0 := root' fr 0
  have r1 := root' fr 1
  have r2 := root' fr 2
  have h10 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h20 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have q01 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h10 (by linear_combination r1 - r0)
  have q02 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h20 (by linear_combination r2 - r0)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination q02 - q01)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have v4 : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at q01; linear_combination q01
  refine ⟨v2, v4, ?_⟩
  rw [v2, v4] at r0
  linear_combination r0

theorem j_eq [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, v4, v6⟩ := vieta fr
  have h10 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h20 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have v4' : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination v4 / 2
  have v8 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have c4 : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, v4']
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, v4', v6] at v8
      rw [v2, v4', v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * v8
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, c4, hΔ]
  unfold Frame.lam
  have h21' : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one h10]
  field_simp
  ring

end Frames

theorem f3_real (a D k M ν l2 l6 R r0 ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (haD : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (hkν : k * ν ≤ 1) (hl2 : 0 ≤ l2) (hl26 : l2 ≤ l6)
    (hl6 : 1 ≤ l6) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : r0 ≤ D * R)
    (hF1 : R ≤ l2 + 24 * ν * (2 * (h + 1) + 20 * l2))
    (hF2 : ρ ≤ D * (2 * M + l6 + D * R + D ^ 3 * ((10 * (h + 1) + 50 * l6) / k + M)))
    (hU : h ≤ a * (1 + r0 + ρ)) :
    102 * (h + 1) ≤ k * M * l6 := by
  have hk0 : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * l6) / k with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hkZ : k * Z = 10 * (h + 1) + 50 * l6 := by rw [hZ]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have D0 : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + r0 + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + l6 + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have t3 : D * (2 * M + l6) ≤ D ^ 4 * (2 * M + l6) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have t4 : D * (2 * M + l6 + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + l6) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [t4] at hF2
    nlinarith
  have hG0 : 0 ≤ 1 + 2 * R + 3 * M + l6 + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + l6 + Z) := by
    calc h ≤ a * (1 + r0 + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + l6 + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + l6 + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + l6 + Z) := mul_le_mul_of_nonneg_right haD hG0
  have hkR : k * R ≤ k * l6 + 24 * (2 * (h + 1) + 20 * l6) := by
    have s1 : k * R ≤ k * (l2 + 24 * ν * (2 * (h + 1) + 20 * l2)) := mul_le_mul_of_nonneg_left hF1 hk0.le
    have s2 : k * (l2 + 24 * ν * (2 * (h + 1) + 20 * l2)) = k * l2 + (k * ν) * (24 * (2 * (h + 1) + 20 * l2)) := by ring
    have s3 : (k * ν) * (24 * (2 * (h + 1) + 20 * l2)) ≤ 1 * (24 * (2 * (h + 1) + 20 * l2)) :=
      mul_le_mul_of_nonneg_right hkν (by positivity)
    have s4 : k * l2 ≤ k * l6 := mul_le_mul_of_nonneg_left hl26 hk0.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * l6) + 106 * (h + 1) + 1010 * l6 := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * l6 + k * Z := by linarith
    rw [hkZ] at this
    linarith
  have hML : 1 ≤ M * l6 := by nlinarith
  have m1 : M ≤ M * l6 := le_mul_of_one_le_right (by linarith) hl6
  have m2 : l6 ≤ M * l6 := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * l6) ≤ k * (7 * (M * l6)) := mul_le_mul_of_nonneg_left (by linarith) hk0.le
  have h4 : 1024 * (M * l6) ≤ k * (M * l6) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem sixteen_mul_mc_pow_nine_le_pow (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.PowerBoundConstant k) ^ 9 ≤ k ^ k1 := by
  unfold Core.PowerBoundConstant k1
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem height_j_le_pow_mul_log (k : ℕ) (hk : 1024 ≤ k) (hj h l6 : ℝ) (hl6 : 1 ≤ l6)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.PowerBoundConstant k : ℝ) * l6) :
    hj ≤ (k : ℝ) ^ k1 * l6 := by
  have hlog : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have e9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e9]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.PowerBoundConstant k : ℝ) := by
    have : 1 ≤ Core.PowerBoundConstant k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.PowerBoundConstant k : ℝ) with hMdef
  have p0 : 1 ≤ k * M * l6 := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * l6) := by linarith
  have p2 : 15 * (k * M * l6) ≤ k * (k * M * l6) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p3 : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ k1 := by
    have : k * (k * Core.PowerBoundConstant k) ≤ k ^ k1 := by
      unfold Core.PowerBoundConstant k1
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hMdef]
    exact_mod_cast this
  calc hj ≤ k * (k * M * l6) := p1.trans p2
    _ = (k * (k * M)) * l6 := by ring
    _ ≤ (k : ℝ) ^ k1 * l6 := mul_le_mul_of_nonneg_right p3 (by linarith)

theorem one_le_log6 {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end IsogenyEstimate.F.LogarithmicBoundAssembly

namespace IsogenyEstimate.F

open IsogenyEstimate IsogenyEstimate.F IsogenyEstimate.G NumberField IsDedekindDomain

theorem F3b_holds : F3b := by
  intro hFj hA0 A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ IsogenyBoundConstant A B (Module.finrank ℚ K) ^ k1
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := le_isogenyBoundConstant hA B hd
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have hSet : Setting W N T := ⟨hNpos, hT, hσ⟩
    obtain ⟨fr⟩ := FrameEx_holds K W
    have h1 := hA0 A B hA hU K W N T hSet hN fr
    have hj := LogarithmicBoundAssembly.j_eq fr
    have h2 := absHeightFieldMapInvariant_holds K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := hFj (AlgebraicClosure K) fr.lam (LogarithmicBoundAssembly.lam_ne_zero fr) (LogarithmicBoundAssembly.lam_ne_one fr)
    rw [← hj, h2] at h3
    exact LogarithmicBoundAssembly.height_j_le_pow_mul_log _ hk _ _ _ (LogarithmicBoundAssembly.one_le_log6 hNpos) h3 h1

theorem frameHeightBoundAssembly_holds : FrameHeightBoundAssembly := by
  intro hTwoTorsionFieldDegreeLe hRadicalFieldExtensionLe hRad hF1 hF2 A B hA hU K _ _ W _ N T hSet hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := le_isogenyBoundConstant hA B hd
  have hNpos : 0 < N := hSet.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  generalize hkdef : IsogenyBoundConstant A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hl6 := LogarithmicBoundAssembly.one_le_log6 hNpos
  have hM : (1 : ℝ) ≤ (Core.PowerBoundConstant k : ℝ) := by
    have : 1 ≤ Core.PowerBoundConstant k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = hgt fr.lam + 1 := rfl
  have hh := FrameHeightReduction.logHeight_nonneg_of_charZero fr.lam
  have hK0 : fr.lamInTwoTorsionField ≠ 0 := fun h => LogarithmicBoundAssembly.lam_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lamInTwoTorsionField ≠ 1 := fun h => LogarithmicBoundAssembly.lam_ne_one fr (congrArg Subtype.val h)
  let l0 : RatAdjoinSimple fr.lamInTwoTorsionField := ⟨fr.lamInTwoTorsionField, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h00 : l0 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have h01 : l0 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hUl := hU (RatAdjoinSimple fr.lamInTwoTorsionField) l0 h00 h01
  have hh0 : hgt l0 = hgt fr.lam := by
    have a := absHeightFieldMapInvariant_holds (RatAdjoinSimple fr.lamInTwoTorsionField) (TwoTorsionField W) (algebraMap (RatAdjoinSimple fr.lamInTwoTorsionField) (TwoTorsionField W)) l0
    have b := absHeightFieldMapInvariant_holds (TwoTorsionField W) (AlgebraicClosure K) (algebraMap (TwoTorsionField W) (AlgebraicClosure K)) fr.lamInTwoTorsionField
    have a' : hgt fr.lamInTwoTorsionField = hgt l0 := a
    have b' : hgt fr.lam = hgt fr.lamInTwoTorsionField := b
    exact (b'.trans a').symm
  rw [hh0] at hUl
  have hn0 : 1 ≤ Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) := Module.finrank_pos
  have hn0d : Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) ≤ Module.finrank ℚ (TwoTorsionField W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (RatAdjoinSimple fr.lamInTwoTorsionField).val.toLinearMap) Subtype.val_injective
  have hd' := hTwoTorsionFieldDegreeLe K W
  have hfr := hRadicalFieldExtensionLe (RatAdjoinSimple fr.lamInTwoTorsionField) (TwoTorsionField W) (algebraMap (RatAdjoinSimple fr.lamInTwoTorsionField) (TwoTorsionField W)) l0 h00 h01
  have hr0 := (hRad (RatAdjoinSimple fr.lamInTwoTorsionField) l0 h00 h01).1
  have hR := (hRad (TwoTorsionField W) fr.lamInTwoTorsionField hK0 hK1).1
  have hF1' := hF1 K W N T hSet fr
  have hF2' := hF2 K W N T hSet fr k hk
  rw [hH] at hF1' hF2' ⊢
  have hfr' : (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) * radAbc (RatAdjoinSimple fr.lamInTwoTorsionField) l0 ≤
      (Module.finrank ℚ (TwoTorsionField W) : ℝ) * radAbc (TwoTorsionField W) fr.lamInTwoTorsionField := hfr
  generalize Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) = n0 at *
  generalize Module.finrank ℚ (TwoTorsionField W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have hn0' : (1 : ℝ) ≤ n0 := by exact_mod_cast hn0
  have hn0d' : (n0 : ℝ) ≤ d' := by exact_mod_cast hn0d
  have hd'' : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases hF2' with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.PowerBoundConstant k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.PowerBoundConstant k : ℝ) ≤ (Core.PowerBoundConstant k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) hl6
    nlinarith
  · exfalso
    have h1 := LogarithmicBoundAssembly.sixteen_mul_mc_pow_nine_le_pow k hk
    have h2 : (16 * Core.PowerBoundConstant k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.PowerBoundConstant k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have haD : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hn0d' B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) hd'' _
      have c3 : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← hkdef]; exact Nat.le_ceil _
      have c4 : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have c5 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 c4) (by linarith)
      have c6 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have hkν : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hk6 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold k1; norm_num)) hN)
        exact_mod_cast this
      have hkN : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hk6 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 hkN
    have hl2 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hl26 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have hr0' : radAbc (RatAdjoinSimple fr.lamInTwoTorsionField) l0 ≤ (d' : ℝ) * radAbc (TwoTorsionField W) fr.lamInTwoTorsionField := by nlinarith
    have key := LogarithmicBoundAssembly.f3_real (A * (n0 : ℝ) ^ B) d' k (Core.PowerBoundConstant k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (radAbc (TwoTorsionField W) fr.lamInTwoTorsionField) (radAbc (RatAdjoinSimple fr.lamInTwoTorsionField) l0)
      (logRootDiscriminant (RatAdjoinSimple fr.lamInTwoTorsionField)) (hgt fr.lam) (by positivity) (by linarith) haD hk' hM (by positivity) hkν hl2 hl26
      hl6 hh hR hr0' hF1' h hUl
    have : 0 ≤ hgt fr.lam + 1 := by linarith
    linarith

theorem cyclicSubgroupBound_reduction_of_degree_bounds : TwoTorsionFieldDegreeLe → G.RadicalFieldExtensionLe → G.RadSum → G.JInvariantHeightBound₂ → F3 :=
  fun hd hf hr hj _ hF1 hF2 => F3b_holds hj (frameHeightBoundAssembly_holds hd hf hr hF1 hF2)

end IsogenyEstimate.F
