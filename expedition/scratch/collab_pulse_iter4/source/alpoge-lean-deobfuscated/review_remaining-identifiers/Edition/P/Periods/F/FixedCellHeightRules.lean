/- Reading edition
Proves rules for fixed cells and theta height bounds under scaling by ν and torsion
translation, including growth comparisons between section families, yielding the fixed
height rules statement.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix NumberField Height Module ArithmeticThetaSystem

namespace FixedHeightRules

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ}

theorem lattice_section_comp_nsmul {r : ℕ} {F : V (Fin g) → ℂ} (h : IsLatticeSection X.Ω X.lattice (r ^ 2) F) (ν : ℕ) :
    IsLatticeSection X.Ω X.lattice ((r * ν) ^ 2) fun x => F ((ν : ℝ) • x) := by
  have e : (((r * ν) ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 * ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨e ▸ holomorphic_of_scaled_argument h.1 _, fun l hl => by rw [e, translate_scaled_argument, ← withTensor_nsmul2, h.2 _ (nsmul_mem hl ν)]⟩

theorem packed_masks_nsmul {σ : Γ} {a : V (Fin g)} (h : X.ValuesConjugate σ a a) {ν : ℕ} (hPowNeZero4 : ν ≠ 0) :
    X.ValuesConjugate σ (ν • a) (ν • a) := by
  intro r r₀ hr
  obtain ⟨κ, hKappaNe6, e⟩ := h (r * ν) (mul_ne_zero r₀ hPowNeZero4) (hr.mul_right ν)
  refine ⟨κ, hKappaNe6, fun F F' hF hF' c => ?_⟩
  have c' : ConjugateOnRationalClasses σ.1 (X.action σ) (fun x => F ((ν : ℝ) • x)) fun x => F' ((ν : ℝ) • x) := by
    simpa only [Nat.cast_one, div_one] using c.scale_transfer_props ν one_ne_zero
  have := e _ _ (lattice_section_comp_nsmul hF ν) (lattice_section_comp_nsmul hF' ν) c'
  simpa only [Nat.cast_smul_eq_nsmul] using this

theorem nsmul4 {a : V (Fin g)} (h : X.IsGaloisFixed a) {ν : ℕ} (hPowNeZero4 : ν ≠ 0) : X.IsGaloisFixed (ν • a) :=
  fun σ => packed_masks_nsmul (h σ) hPowNeZero4

theorem fixed_cell_of_nsmul_sub_mem (hU : PackedMaskCompatible) {a a' : V (Fin g)} (h : X.IsGaloisFixed a) {ν : ℕ} (hPowNeZero4 : ν ≠ 0)
    (hp : ν • a - a' ∈ X.periodLattice3) : X.IsGaloisFixed a' := fun σ => by
  have m : a' - ν • a ∈ X.periodLattice3 := by rw [← neg_sub]; exact neg_mem hp
  exact ((hU g k Γ X σ).1 _ _ a' a' (packed_masks_nsmul (h σ) hPowNeZero4) m).2 m

theorem matches_class_value_add_period {r : ℕ} {ι L : Type} [Field L] {G : ι → V (Fin g) → ℂ}
    (hG : ∀ l, IsLatticeSection X.Ω X.lattice (r ^ 2) (G l)) {x p : V (Fin g)} (hp : p ∈ X.periodLattice3)
    {i : L →+* ℂ} {y : ι → L} (h : LatticeDescription i y (G · x)) : LatticeDescription i y (G · (x + p)) := by
  obtain ⟨l, hl, rfl⟩ := ArithmeticThetaSystem.mem_periodLattice_iff5.1 hp
  obtain ⟨κ, hKappaNe6, e⟩ := h
  obtain ⟨c, c₀, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ m, G m x = c * G m (x + withTensor l) := by
    refine ⟨ex (((r ^ 2 : ℕ) : ℝ) * sym (withTensor l) x), PiIExponential.ex_ne_zero _, fun m => ?_⟩
    have t := congrFun ((hG m).2 l hl) x
    rw [translateWitt] at t
    exact t.symm
  refine ⟨c⁻¹ * κ, mul_ne_zero (inv_ne_zero c₀) hKappaNe6, funext fun m => ?_⟩
  have e' := congrFun e m
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at e' ⊢
  rw [hc m] at e'
  rw [mul_assoc, ← e', ← mul_assoc, inv_mul_cancel₀ c₀, one_mul]

theorem eventually_le_quadratic (c : ℝ) {K : ℝ} (K₀ : 0 < K) : ∀ᶠ j : ℕ in Filter.atTop, c ≤ K * (j : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / K)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with j hj
  have h1 : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have h2 : c ≤ K * N := by rw [div_le_iff₀ K₀] at hN; linarith
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc c ≤ K * N := h2
    _ ≤ K * j := by gcongr; linarith
    _ ≤ K * j ^ 2 := by gcongr

theorem growth_rate_nonneg_of_quadratic (hC : HeightComparison3) {a : V (Fin g)} {η : ℝ} (ha : X.IsGaloisFixed a) {r : ℕ} {ι : Type} [Fintype ι]
    {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.IsVirtuallyStableFamily r F) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : HasQuadraticHeightGrowth2 F a (r ^ 2 * η)) : 0 ≤ η := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r r ι ι F F hΓ hF hF hz
  by_contra! hη
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have ε₀ : 0 < -(r ^ 2 * η) / 2 := by nlinarith
  obtain ⟨j, hj, j₁⟩ := ((hg _ ε₀).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨x, -, hx, -, -⟩ := hc (j • a) (nsmul4 ha (by omega))
  have b := hj L i x hx
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast j₁
  have n : (r ^ 2 * η + -(r ^ 2 * η) / 2) * (j : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have := mul_neg_of_pos_of_neg d₀ n
  linarith [logHeight_nonneg x]

theorem quadratic_growth_transfer (hH : NormalizedHeightIndependent) (hC : HeightComparison3) {a : V (Fin g)} {η : ℝ} (ha : X.IsGaloisFixed a)
    {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ}
    (hΓ : Γ.index ≠ 0) (hF : X.IsVirtuallyStableFamily r F) (hG : X.IsVirtuallyStableFamily s G) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : HasQuadraticHeightGrowth2 F a (r ^ 2 * η)) : HasQuadraticHeightGrowth2 G a (s ^ 2 * η) := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r s ι κ F G hΓ hF hG hz
  intro ε ε₀
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have s₀ : (0 : ℝ) < s ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hG.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have δ₀ : 0 < r ^ 2 * ε / (2 * s ^ 2) := by positivity
  have K₀ : 0 < r ^ 2 * finrank ℚ L * (ε / 2) := by positivity
  filter_upwards [hg _ δ₀, eventually_le_quadratic c K₀, Filter.eventually_ge_atTop 1] with j hj hb j₁ L' _ _ i' y' hy'
  obtain ⟨x, y, hx, hy, hxy⟩ := hc (j • a) (nsmul4 ha (by omega))
  have e := hH κ L L' i i' (G · (j • a)) y y' hy hy'
  have hjBound := hj L i x hx
  have hScaledHeight3 : r ^ 2 * logHeight y ≤ r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) :=
    calc r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c := hxy
      _ ≤ s ^ 2 * (finrank ℚ L * ((r ^ 2 * η + r ^ 2 * ε / (2 * s ^ 2)) * j ^ 2)) +
          r ^ 2 * finrank ℚ L * (ε / 2) * j ^ 2 := by gcongr
      _ = r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) := by
        have s₁ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne_zero
        field_simp
        ring
  have hHeightLe21 := le_of_mul_le_mul_left hScaledHeight3 r₀
  have hFinrankPos : (0 : ℝ) < finrank ℚ L' := Nat.cast_pos.2 finrank_pos
  have : logHeight y' / finrank ℚ L' ≤ (s ^ 2 * η + ε) * j ^ 2 := by
    rw [← e, div_le_iff₀ d₀]
    linarith
  rw [div_le_iff₀ hFinrankPos] at this
  linarith

theorem theta_height_bound_of_growth (hH : NormalizedHeightIndependent) (hC : HeightComparison3) {a : V (Fin g)} {η : ℝ} (ha : X.IsGaloisFixed a) {r : ℕ}
    {ι : Type} [Fintype ι] {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.IsVirtuallyStableFamily r F)
    (hz : ∀ x, ∃ l, F l x ≠ 0) (hg : HasQuadraticHeightGrowth2 F a (r ^ 2 * η)) : X.HasThetaHeightBound a η :=
  ⟨growth_rate_nonneg_of_quadratic hC ha hΓ hF hz hg, fun _ _ _ _ hG => quadratic_growth_transfer hH hC ha hΓ hF hG hz hg⟩

theorem theta_height_bound_nsmul_sub {a a' : V (Fin g)} {η : ℝ} {ν : ℕ} (hPowNeZero4 : ν ≠ 0) (hp : ν • a - a' ∈ X.periodLattice3)
    (h : X.HasThetaHeightBound a η) : X.HasThetaHeightBound a' (ν ^ 2 * η) := by
  have v₀ : (0 : ℝ) < ν ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hPowNeZero4)) 2
  refine ⟨mul_nonneg v₀.le h.1, fun r ι _ G hG ε ε₀ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2 r ι G hG (ε / ν ^ 2) (div_pos ε₀ v₀))
  refine Filter.eventually_atTop.2 ⟨N, fun j hj L _ _ i y hy => ?_⟩
  have hNLeMul : N ≤ j * ν := le_trans hj (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hPowNeZero4))
  have e : j • a' + j • (ν • a - a') = (j * ν) • a := by rw [← smul_add, add_sub_cancel, mul_smul]
  have := hN _ hNLeMul L i y (e ▸ matches_class_value_add_period hG.form (nsmul_mem hp j) hy)
  calc logHeight y ≤ finrank ℚ L * ((r ^ 2 * η + ε / ν ^ 2) * ((j * ν : ℕ) : ℝ) ^ 2) := this
    _ = finrank ℚ L * ((r ^ 2 * (ν ^ 2 * η) + ε) * j ^ 2) := by push_cast; field_simp

end FixedHeightRules

open FixedHeightRules in
theorem fixed_height_rules : PackedMaskCompatible → NormalizedHeightIndependent → HeightComparison3 → FixedHeightRules := by
  intro hU hH hC g k Γ X a η ha
  exact ⟨fun _ _ _ _ hΓ hF hz hg => theta_height_bound_of_growth hH hC ha hΓ hF hz hg,
    fun _ _ hPowNeZero4 hp => ⟨fixed_cell_of_nsmul_sub_mem hU ha hPowNeZero4 hp, theta_height_bound_nsmul_sub hPowNeZero4 hp⟩⟩

end PeriodLatticeRealization.ConcreteEstimates
