import Ising.Shared.HighField.Virial.BlockTree
import Ising.Shared.HighField.Cavity.CavityEquation
import Ising.Shared.HighField.Virial.Branch
import Ising.Shared.HighField.Virial.Coefficients

/-!
# The scalar block equation: evaluation of the regular-tree block series (stage K4)

On the `(d+1)`-regular tree the rooted connected series `ρ` is given by the cavity equations
`t = λ ((1 + β t)/(1 + t))^d`, `ρ/(1 - ρ) = λ ((1 + β t)/(1 + t))^{d+1}`
(`blockEq_cavity_tree`, `blockEq_cavity_chain`).  Dividing gives
`ρ (1 + t) = (1 - ρ)(1 + β t) t`, solved by `t = ρ/u` with `u = A_K(ρ)` the root of
`u² - (1 - 2ρ) u - β ρ (1 - ρ) = 0` with `u(0) = 1`, whence `λ u^{d+1} = ρ (1 - ρ)^d`
(`blockEq_tree_formal`, pure algebra of formal power series).  With the block-tree identity
`ρ = λ exp(B'(ρ))` this gives `exp(B') (1 - X)^d = Â^{d+1}`, `Â` the Taylor series of `A_K`, so
`exp(B')` is the Taylor series of `exp g`, `g = (d+1) log A_K - d log(1 - ρ)`, and `B'` is the
Taylor series of `g`:

* `blockEq_tree_series_near`: for a host graph with a block-tree identity and cavity equations
  of degree `d`, `Σ_m S_{m+1} ρ^m/m! = (d+1) log A_K(ρ) - d log(1 - ρ)` near `0`;
* `blockRed_tree_hasSum` (Stage 4): on `T₆` the block series sums to `g_K` on `|ρ| < R_K`;
* `blockEq_chain_series`: the series half of the one-dimensional control.
-/

open Filter Topology Metric
open scoped PowerSeries
open PowerSeries

namespace Ising3D

noncomputable section

/-- The regular-tree block function of degree `d + 1`:
`(d + 1) log A_K(ρ) - d log(1 - ρ)`. -/
def blockEq_tree_gd (K : ℝ) (d : ℕ) (ρ : ℂ) : ℂ :=
  ((d : ℂ) + 1) * Complex.log (blockRed_A K ρ) - (d : ℂ) * Complex.log (1 - ρ)

/-- `g_d` is holomorphic on the disc `|ρ| < R_K`. -/
theorem blockEq_tree_gd_differentiableOn {K : ℝ} (hK : 0 ≤ K) (d : ℕ) :
    DifferentiableOn ℂ (blockEq_tree_gd K d) (ball 0 (blockRed_radius K)) := by
  have hA := (blockRed_branches hK).1
  have h1 : DifferentiableOn ℂ (fun ρ ↦ Complex.log (blockRed_A K ρ))
      (ball 0 (blockRed_radius K)) :=
    hA.clog fun ρ hρ ↦ blockEq_branch_A_mem_slitPlane hK (mem_ball_zero_iff.1 hρ)
  have h2 : DifferentiableOn ℂ (fun ρ : ℂ ↦ Complex.log (1 - ρ))
      (ball 0 (blockRed_radius K)) :=
    ((differentiableOn_const 1).sub differentiableOn_id).clog fun ρ hρ ↦
      blockEq_branch_one_sub_mem_slitPlane hK (mem_ball_zero_iff.1 hρ)
  exact (h1.const_mul _).sub (h2.const_mul _)

/-- `g_d(0) = 0`. -/
theorem blockEq_tree_gd_zero (K : ℝ) (d : ℕ) : blockEq_tree_gd K d 0 = 0 := by
  unfold blockEq_tree_gd
  rw [blockEq_A_zero]
  simp

/-- `exp(g_d) (1 - ρ)^d = A_K^{d+1}` on the disc `|ρ| < R_K`. -/
theorem blockEq_tree_exp_gd {K : ℝ} (hK : 0 ≤ K) (d : ℕ) {ρ : ℂ}
    (hρ : ‖ρ‖ < blockRed_radius K) :
    Complex.exp (blockEq_tree_gd K d ρ) * (1 - ρ) ^ d = blockRed_A K ρ ^ (d + 1) := by
  have hA : blockRed_A K ρ ≠ 0 :=
    Complex.slitPlane_ne_zero (blockEq_branch_A_mem_slitPlane hK hρ)
  have h1 := blockEq_one_sub_ne_zero hK hρ
  unfold blockEq_tree_gd
  have e1 : ((d : ℂ) + 1) * Complex.log (blockRed_A K ρ) =
      ((d + 1 : ℕ) : ℂ) * Complex.log (blockRed_A K ρ) := by push_cast; ring
  rw [Complex.exp_sub, e1, Complex.exp_natCast_mul, Complex.exp_natCast_mul, Complex.exp_log hA,
    Complex.exp_log h1]
  field_simp

/-! ### Formal algebra -/

/-- **Elimination of the cavity variable.** In `ℂ⟦X⟧`: if `t (1 + t)^d = X (1 + β t)^d`,
`ρ (1 + t)^{d+1} = (1 - ρ) X (1 + β t)^{d+1}`, `t(0) = 0`, and `u` solves
`u² - (1 - 2ρ) u - β ρ (1 - ρ) = 0` with `u(0) = 1`, then `X u^{d+1} = ρ (1 - ρ)^d`. -/
theorem blockEq_tree_formal {b : ℂ} {d : ℕ} {ρ t u : ℂ⟦X⟧} (ht0 : constantCoeff t = 0)
    (hu0 : constantCoeff u = 1) (h1 : t * (1 + t) ^ d = X * (1 + C b * t) ^ d)
    (h2 : ρ * (1 + t) ^ (d + 1) = (1 - ρ) * X * (1 + C b * t) ^ (d + 1))
    (hq : u * u - (1 - 2 * ρ) * u - C b * ρ * (1 - ρ) = 0) :
    X * u ^ (d + 1) = ρ * (1 - ρ) ^ d := by
  have hne : ∀ p : ℂ⟦X⟧, constantCoeff p = 1 → p ≠ 0 := by
    intro p hp h0
    rw [h0, map_zero] at hp
    exact zero_ne_one hp
  have h1t : (1 + t : ℂ⟦X⟧) ≠ 0 := hne _ (by simp [ht0])
  have hu : u ≠ 0 := hne _ hu0
  -- `ρ (1 + t) = (1 - ρ)(1 + β t) t`
  have e1 : ρ * (1 + t) - (1 - ρ) * (1 + C b * t) * t = 0 := by
    have h : (1 + t) ^ d * (ρ * (1 + t) - (1 - ρ) * (1 + C b * t) * t) = 0 := by
      linear_combination h2 - (1 - ρ) * (1 + C b * t) * h1
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero d h1t)
  -- `t u = ρ`
  have htu : t * u = ρ := by
    have h : (t * u - ρ) * (C b * (1 - ρ) * t + u) = 0 := by
      linear_combination (-u) * e1 + t * hq
    have h3 : C b * (1 - ρ) * t + u ≠ 0 := hne _ (by simp [ht0, hu0])
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right h3)
  -- `(1 + β t)(1 - ρ) = u (1 + t)`
  have e3 : (1 + C b * t) * (1 - ρ) = u * (1 + t) := by
    have h : u * ((1 + C b * t) * (1 - ρ) - u * (1 + t)) = 0 := by
      linear_combination (-1 : ℂ⟦X⟧) * hq + (C b * (1 - ρ) - u) * htu
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hu)
  have e3p : (1 + C b * t) ^ (d + 1) * (1 - ρ) ^ (d + 1) = u ^ (d + 1) * (1 + t) ^ (d + 1) := by
    rw [← mul_pow, ← mul_pow, e3]
  have h : (1 + t) ^ (d + 1) * (ρ * (1 - ρ) ^ d - X * u ^ (d + 1)) = 0 := by
    linear_combination (1 - ρ) ^ d * h2 + X * e3p
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ h1t))).symm

/-- Substitution of a series `φ = c X + O(X²)`, `c ≠ 0`, is injective on `ℂ⟦X⟧`. -/
theorem blockEq_tree_subst_injective {φ : ℂ⟦X⟧} (hφ0 : constantCoeff φ = 0)
    (hφ1 : coeff 1 φ ≠ 0) {F G : ℂ⟦X⟧} (hFG : F.subst φ = G.subst φ) : F = G := by
  have hu : IsUnit (coeff 1 φ) := isUnit_iff_ne_zero.2 hφ1
  have hs : HasSubst φ := HasSubst.of_constantCoeff_zero' hφ0
  have hrs : HasSubst (PowerSeries.substInvOfIsUnit φ hu) := HasSubst.substInvOfIsUnit φ hu
  have key : ∀ H : ℂ⟦X⟧,
      PowerSeries.subst (PowerSeries.substInvOfIsUnit φ hu) (PowerSeries.subst φ H) = H := by
    intro H
    rw [PowerSeries.subst_comp_subst_apply hs hrs, subst_substInvOfIsUnit_right φ hφ0 hu,
      PowerSeries.X_subst]
  rw [← key F, ← key G, hFG]

/-- Substitution fixes constants. -/
theorem blockEq_tree_subst_C (c : ℂ) (a : ℂ⟦X⟧) : (C c : ℂ⟦X⟧).subst a = C c :=
  PowerSeries.subst_C c

/-- Substitution fixes `1`. -/
theorem blockEq_tree_subst_one {a : ℂ⟦X⟧} (ha : HasSubst a) : (1 : ℂ⟦X⟧).subst a = 1 := by
  rw [← coe_substAlgHom ha, map_one]

/-- The Taylor series `Â` of `A_K` solves the quadratic `Â² - (1 - 2X) Â - β X (1 - X) = 0`. -/
theorem blockEq_tree_ASer_quadratic {K : ℝ} (hK : 0 ≤ K) :
    blockEq_series_taylor (blockRed_A K) * blockEq_series_taylor (blockRed_A K) -
        (1 - 2 * X) * blockEq_series_taylor (blockRed_A K) -
        C (blockRed_beta K : ℂ) * X * (1 - X) = 0 := by
  have hA := (blockRed_branches hK).1
  refine blockEq_series_eval_unique (F := fun _ ↦ 0) ?_
    (Eventually.of_forall fun ρ ↦ by simpa using blockEq_series_eval_C 0 ρ)
  filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with ρ hρ
  have hAe := blockEq_series_eval_taylor hA (mem_ball_zero_iff.1 hρ)
  have h2 : BlockEqSeriesEval (2 : ℂ⟦X⟧) ρ 2 := by
    have h := blockEq_series_eval_C 2 ρ
    rwa [map_ofNat] at h
  have h := blockEq_series_eval_sub (blockEq_series_eval_sub (blockEq_series_eval_mul hAe hAe)
    (blockEq_series_eval_mul (blockEq_series_eval_sub (blockEq_series_eval_one ρ)
      (blockEq_series_eval_mul h2 (blockEq_series_eval_X ρ))) hAe))
    (blockEq_series_eval_mul (blockEq_series_eval_mul
      (blockEq_series_eval_C (blockRed_beta K : ℂ) ρ) (blockEq_series_eval_X ρ))
      (blockEq_series_eval_sub (blockEq_series_eval_one ρ) (blockEq_series_eval_X ρ)))
  have h0 : blockRed_A K ρ * blockRed_A K ρ - (1 - 2 * ρ) * blockRed_A K ρ -
      (blockRed_beta K : ℂ) * ρ * (1 - ρ) = 0 := by
    linear_combination blockEq_A_quadratic K ρ
  rwa [h0] at h

/-- Substitution fixes `2`. -/
theorem blockEq_tree_subst_two {a : ℂ⟦X⟧} (ha : HasSubst a) : (2 : ℂ⟦X⟧).subst a = 2 := by
  rw [← coe_substAlgHom ha, map_ofNat]

/-- Substitution fixes `0`. -/
theorem blockEq_tree_subst_zero {a : ℂ⟦X⟧} (ha : HasSubst a) : (0 : ℂ⟦X⟧).subst a = 0 := by
  rw [← coe_substAlgHom ha, map_zero]

/-! ### The block series of a tree-like host -/

/-- **The exponential of the block series is the Taylor series of `exp g_d`.** For a host graph
with a block-tree identity and cavity equations of degree `d`:
`exp(B̂') = Taylor(exp((d+1) log A_K - d log(1 - ρ)))` in `ℂ⟦X⟧`. -/
theorem blockEq_tree_exp_bder {K : ℝ} (hK : 0 ≤ K) {V : Type*} (G : SimpleGraph V) (o : V)
    (d : ℕ)
    (hT : blockRed_rhoSer G o (blockRed_beta K) =
      X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer G o (blockRed_beta K)).subst (blockRed_rhoSer G o (blockRed_beta K))))
    (hcav : ∃ t : ℝ⟦X⟧, constantCoeff t = 0 ∧
      t * (1 + t) ^ d = X * (1 + C (blockRed_beta K) * t) ^ d ∧
      blockRed_rhoSer G o (blockRed_beta K) * (1 + t) ^ (d + 1) =
        (1 - blockRed_rhoSer G o (blockRed_beta K)) * X *
          (1 + C (blockRed_beta K) * t) ^ (d + 1)) :
    (PowerSeries.exp ℂ).subst
        (PowerSeries.map Complex.ofRealHom (blockRed_bderSer G o (blockRed_beta K))) =
      blockEq_series_taylor (fun ρ ↦ Complex.exp (blockEq_tree_gd K d ρ)) := by
  obtain ⟨t, ht0, h1, h2⟩ := hcav
  set β := blockRed_beta K with hβ
  set ρc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom (blockRed_rhoSer G o β) with hρc
  set Bc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom (blockRed_bderSer G o β) with hBc
  set tc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom t with htc
  set As : ℂ⟦X⟧ := blockEq_series_taylor (blockRed_A K) with hAs
  have hA := (blockRed_branches hK).1
  have hexpd : DifferentiableOn ℂ (fun ρ ↦ Complex.exp (blockEq_tree_gd K d ρ))
      (ball 0 (blockRed_radius K)) := (blockEq_tree_gd_differentiableOn hK d).cexp
  have hρ0 : constantCoeff ρc = 0 := by
    rw [hρc, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      blockEq_constantCoeff_rhoSer, map_zero]
  have hB0 : constantCoeff Bc = 0 := by
    rw [hBc, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      blockEq_constantCoeff_bderSer, map_zero]
  have ht0c : constantCoeff tc = 0 := by
    rw [htc, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ht0, map_zero]
  have hρ1 : coeff 1 ρc = 1 := by
    rw [hρc, coeff_map, show (1 : ℕ) = 0 + 1 from rfl, blockEq_coeff_rhoSer_succ,
      blockEq_connSum_zero]
    simp
  have hsρ : HasSubst ρc := HasSubst.of_constantCoeff_zero' hρ0
  have hsB : HasSubst Bc := HasSubst.of_constantCoeff_zero' hB0
  have h1c : tc * (1 + tc) ^ d = X * (1 + C (β : ℂ) * tc) ^ d := by
    have h := congrArg (PowerSeries.map Complex.ofRealHom) h1
    simpa only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C,
      Complex.ofRealHom_eq_coe] using h
  have h2c : ρc * (1 + tc) ^ (d + 1) = (1 - ρc) * X * (1 + C (β : ℂ) * tc) ^ (d + 1) := by
    have h := congrArg (PowerSeries.map Complex.ofRealHom) h2
    simpa only [map_mul, map_pow, map_add, map_sub, map_one, PowerSeries.map_X,
      PowerSeries.map_C, Complex.ofRealHom_eq_coe] using h
  have hTc : ρc = X * (PowerSeries.exp ℂ).subst (Bc.subst ρc) := by
    have h := congrArg (PowerSeries.map Complex.ofRealHom) hT
    rw [map_mul, PowerSeries.map_X,
      blockEq_an_map_subst (constantCoeff_subst_eq_zero
        (blockEq_constantCoeff_rhoSer _ _ _) _ (blockEq_constantCoeff_bderSer _ _ _)),
      blockEq_an_map_subst (blockEq_constantCoeff_rhoSer _ _ _), map_exp] at h
    exact h
  set u : ℂ⟦X⟧ := As.subst ρc with hu
  have hAs0 : constantCoeff As = 1 := by
    rw [hAs, blockEq_series_taylor_constantCoeff, blockEq_A_zero]
  have hu0 : constantCoeff u = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero hρ0 As
    rw [hAs0, map_one] at h
    exact h
  have hq : u * u - (1 - 2 * ρc) * u - C (β : ℂ) * ρc * (1 - ρc) = 0 := by
    have h := congrArg (fun p : ℂ⟦X⟧ ↦ p.subst ρc) (blockEq_tree_ASer_quadratic hK)
    simp only [subst_sub hsρ, subst_mul hsρ, subst_X hsρ, blockEq_tree_subst_one hsρ,
      blockEq_tree_subst_C, blockEq_tree_subst_two hsρ, blockEq_tree_subst_zero hsρ] at h
    exact h
  have hmain : X * u ^ (d + 1) = ρc * (1 - ρc) ^ d :=
    blockEq_tree_formal (b := (β : ℂ)) (d := d) (ρ := ρc) (t := tc) (u := u) ht0c hu0 h1c h2c hq
  set Eb : ℂ⟦X⟧ := (PowerSeries.exp ℂ).subst Bc with hEb
  have hE : Eb.subst ρc = (PowerSeries.exp ℂ).subst (Bc.subst ρc) := by
    rw [hEb, subst_comp_subst_apply hsB hsρ]
  have h3 : u ^ (d + 1) = Eb.subst ρc * (1 - ρc) ^ d := by
    have h4 : X * u ^ (d + 1) =
        X * ((PowerSeries.exp ℂ).subst (Bc.subst ρc) * (1 - ρc) ^ d) :=
      calc X * u ^ (d + 1) = ρc * (1 - ρc) ^ d := hmain
        _ = X * (PowerSeries.exp ℂ).subst (Bc.subst ρc) * (1 - ρc) ^ d :=
            congrArg (fun p : ℂ⟦X⟧ ↦ p * (1 - ρc) ^ d) hTc
        _ = X * ((PowerSeries.exp ℂ).subst (Bc.subst ρc) * (1 - ρc) ^ d) := mul_assoc _ _ _
    rw [hE]
    exact mul_left_cancel₀ X_ne_zero h4
  have h5 : (As ^ (d + 1)).subst ρc = (Eb * (1 - X) ^ d).subst ρc := by
    rw [subst_pow hsρ, subst_mul hsρ, subst_pow hsρ, subst_sub hsρ, blockEq_tree_subst_one hsρ,
      subst_X hsρ]
    exact h3
  have h6 : As ^ (d + 1) = Eb * (1 - X) ^ d :=
    blockEq_tree_subst_injective hρ0 (by rw [hρ1]; exact one_ne_zero) h5
  have h7 : blockEq_series_taylor (fun ρ ↦ Complex.exp (blockEq_tree_gd K d ρ)) * (1 - X) ^ d =
      As ^ (d + 1) := by
    refine blockEq_series_eval_unique (F := fun ρ ↦ blockRed_A K ρ ^ (d + 1)) ?_ ?_
    · filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with ρ hρ
      have hρ' := mem_ball_zero_iff.1 hρ
      have h := blockEq_series_eval_mul (blockEq_series_eval_taylor hexpd hρ')
        (blockEq_series_eval_pow
          (blockEq_series_eval_sub (blockEq_series_eval_one ρ) (blockEq_series_eval_X ρ)) d)
      rwa [blockEq_tree_exp_gd hK d hρ'] at h
    · filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with ρ hρ
      exact blockEq_series_eval_pow
        (blockEq_series_eval_taylor hA (mem_ball_zero_iff.1 hρ)) (d + 1)
  have hne : ((1 : ℂ⟦X⟧) - X) ^ d ≠ 0 := by
    refine pow_ne_zero d fun h0 ↦ ?_
    have h := congrArg constantCoeff h0
    simp at h
  exact mul_right_cancel₀ hne (h6.symm.trans h7.symm)

/-- **The block series of a tree-like host near `0`.** For a host graph with a block-tree
identity and cavity equations of degree `d`:
`Σ_m S_{m+1} ρ^m/m! = (d+1) log A_K(ρ) - d log(1 - ρ)` for `ρ` near `0`. -/
theorem blockEq_tree_series_near {K : ℝ} (hK : 0 ≤ K) {V : Type*} (G : SimpleGraph V) (o : V)
    (d : ℕ)
    (hT : blockRed_rhoSer G o (blockRed_beta K) =
      X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer G o (blockRed_beta K)).subst (blockRed_rhoSer G o (blockRed_beta K))))
    (hcav : ∃ t : ℝ⟦X⟧, constantCoeff t = 0 ∧
      t * (1 + t) ^ d = X * (1 + C (blockRed_beta K) * t) ^ d ∧
      blockRed_rhoSer G o (blockRed_beta K) * (1 + t) ^ (d + 1) =
        (1 - blockRed_rhoSer G o (blockRed_beta K)) * X *
          (1 + C (blockRed_beta K) * t) ^ (d + 1)) :
    ∀ᶠ ρ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦
        ((blockRed_blockSum G o (blockRed_beta K) m / m.factorial : ℝ) : ℂ) * ρ ^ m)
      (blockEq_tree_gd K d ρ) := by
  have hR := blockEq_radius_pos K
  set Bc : ℂ⟦X⟧ :=
    PowerSeries.map Complex.ofRealHom (blockRed_bderSer G o (blockRed_beta K)) with hBc
  set Es : ℂ⟦X⟧ := blockEq_series_taylor (fun ρ ↦ Complex.exp (blockEq_tree_gd K d ρ)) with hEs
  have hB0 : constantCoeff Bc = 0 := by
    rw [hBc, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      blockEq_constantCoeff_bderSer, map_zero]
  have hexp : (PowerSeries.exp ℂ).subst Bc = Es := blockEq_tree_exp_bder hK G o d hT hcav
  have hB : Bc = (PowerSeries.log ℂ).subst (Es - 1) := by
    rw [← hexp, blockEq_an_log_subst_exp_subst hB0]
  have hexpd : DifferentiableOn ℂ (fun ρ ↦ Complex.exp (blockEq_tree_gd K d ρ))
      (ball 0 (blockRed_radius K)) := (blockEq_tree_gd_differentiableOn hK d).cexp
  have hE : ∀ ρ : ℂ, ‖ρ‖ < blockRed_radius K →
      BlockEqSeriesEval (Es - 1) ρ (Complex.exp (blockEq_tree_gd K d ρ) - 1) := fun ρ hρ ↦
    blockEq_series_eval_sub (blockEq_series_eval_taylor hexpd hρ) (blockEq_series_eval_one ρ)
  have h0 : constantCoeff (Es - 1) = 0 := by
    rw [map_sub, hEs, blockEq_series_taylor_constantCoeff, blockEq_tree_gd_zero,
      Complex.exp_zero, map_one, sub_self]
  have hr2 : ‖((blockRed_radius K / 2 : ℝ) : ℂ)‖ = blockRed_radius K / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsumr : Summable fun n ↦ ‖coeff n (Es - 1)‖ * (blockRed_radius K / 2) ^ n := by
    have h := (hE ((blockRed_radius K / 2 : ℝ) : ℂ) (by rw [hr2]; linarith)).1
    rwa [hr2] at h
  have hsmall := blockEq_series_maj_small h0 (r := blockRed_radius K / 2) (by positivity) hsumr
    (ε := 1 / 2) (by norm_num)
  have hcont : ∀ᶠ ρ in 𝓝 (0 : ℂ), ‖blockEq_tree_gd K d ρ‖ < 1 := by
    have hc : ContinuousAt (blockEq_tree_gd K d) 0 :=
      ((blockEq_tree_gd_differentiableOn hK d).differentiableAt
        (ball_mem_nhds 0 hR)).continuousAt
    have h1 : ‖blockEq_tree_gd K d 0‖ < 1 := by
      rw [blockEq_tree_gd_zero, norm_zero]
      exact one_pos
    exact hc.norm.eventually (gt_mem_nhds h1)
  filter_upwards [hsmall, ball_mem_nhds 0 hR, hcont] with ρ hsm hρ hg
  obtain ⟨hsum, hlt⟩ := hsm
  have hρ' := mem_ball_zero_iff.1 hρ
  set Gm : ℝ := ∑' n, ‖coeff n (Es - 1)‖ * ‖ρ‖ ^ n with hGm
  have hG0 : 0 ≤ Gm := tsum_nonneg fun n ↦ by positivity
  have hf : Summable fun k ↦ ‖coeff k (PowerSeries.log ℂ)‖ * Gm ^ k := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
    calc ‖coeff k (PowerSeries.log ℂ)‖ * Gm ^ k ≤ 1 * (1 / 2) ^ k :=
          mul_le_mul (blockEq_an_norm_coeff_log_le k) (pow_le_pow_left₀ hG0 hlt.le k)
            (by positivity) zero_le_one
      _ = (1 / 2) ^ k := one_mul _
  obtain ⟨-, h⟩ := blockEq_series_subst (f := PowerSeries.log ℂ) h0 hsum hf
  rw [(hE ρ hρ').2.tsum_eq] at h
  have hu : ‖Complex.exp (blockEq_tree_gd K d ρ) - 1‖ < 1 :=
    lt_of_le_of_lt (blockEq_series_eval_norm_le (hE ρ hρ')) (by linarith)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hg.le)
  rw [blockEq_an_tsum_log hu, add_sub_cancel,
    Complex.log_exp (by linarith [Real.pi_gt_three, him.1])
      (by linarith [Real.pi_gt_three, him.2]), ← hB] at h
  refine h.congr_fun fun m ↦ ?_
  rw [hBc, coeff_map, blockEq_coeff_bderSer]
  rfl

/-- **Stage 4 (tree evaluation, cavity equations).** On `|ρ| < R_K` the `T₆` block series sums
to `g_K`: `Σ_m S_{m+1,T₆} ρ^m/m! = 6 log A_K(ρ) - 5 log(1 - ρ)`. -/
theorem blockRed_tree_hasSum {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    HasSum (fun m : ℕ ↦ ((blockRed_ST K m / m.factorial : ℝ) : ℂ) * ρ ^ m) (blockRed_g K ρ) := by
  have hnear := blockEq_tree_series_near hK blockRed_treeGraph 1 5 (blockRed_blockTree_tree _)
    (blockEq_cavity_tree _)
  have hg : blockEq_tree_gd K 5 = blockRed_g K := by
    funext z
    unfold blockEq_tree_gd blockRed_g
    norm_num
  rw [hg] at hnear
  have hd := (blockRed_branches hK).2.2
  set Bc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom
    (blockRed_bderSer blockRed_treeGraph 1 (blockRed_beta K)) with hBc
  have hcoeff : ∀ m, coeff m Bc = ((blockRed_blockSum blockRed_treeGraph 1 (blockRed_beta K) m /
      m.factorial : ℝ) : ℂ) := fun m ↦ by
    rw [hBc, coeff_map, blockEq_coeff_bderSer]
    rfl
  have heq : Bc = blockEq_series_taylor (blockRed_g K) := by
    refine blockEq_series_eq_of_eventually (F := blockRed_g K) ?_ ?_
    · filter_upwards [hnear] with z h
      simpa only [hcoeff] using h
    · filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with z hz
      exact blockEq_series_taylor_hasSum hd (mem_ball_zero_iff.1 hz)
  have h := blockEq_series_taylor_hasSum hd hρ
  rw [← heq] at h
  simp only [hcoeff] at h
  exact h

/-- **Claim 5 (one-dimensional control, series half).** On the chain (`D = 2`) the block series
is `2 log A₁(ρ) - log(1 - ρ)` near `0`, `A₁(ρ) = (1 - 2ρ + √(1 + 4(β-1)ρ(1-ρ)))/2`. -/
theorem blockEq_chain_series {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ ρ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦
        ((blockRed_blockSum blockRed_chainGraph 0 (blockRed_beta K) m / m.factorial : ℝ) : ℂ) *
          ρ ^ m)
      (2 * Complex.log
          ((1 - 2 * ρ + (1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ)) ^ (1 / 2 : ℂ)) / 2)
        - Complex.log (1 - ρ)) := by
  have hcav : ∃ t : ℝ⟦X⟧, constantCoeff t = 0 ∧
      t * (1 + t) ^ 1 = X * (1 + C (blockRed_beta K) * t) ^ 1 ∧
      blockRed_rhoSer blockRed_chainGraph 0 (blockRed_beta K) * (1 + t) ^ (1 + 1) =
        (1 - blockRed_rhoSer blockRed_chainGraph 0 (blockRed_beta K)) * X *
          (1 + C (blockRed_beta K) * t) ^ (1 + 1) := by
    obtain ⟨t, h0, h1, h2⟩ := blockEq_cavity_chain (blockRed_beta K)
    exact ⟨t, h0, by rw [pow_one, pow_one]; exact h1, h2⟩
  have hnear := blockEq_tree_series_near hK blockRed_chainGraph 0 1 (blockEq_blockTree_chain _)
    hcav
  filter_upwards [hnear] with ρ h
  have e : blockEq_tree_gd K 1 ρ = 2 * Complex.log
      ((1 - 2 * ρ + (1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ)) ^ (1 / 2 : ℂ)) / 2)
        - Complex.log (1 - ρ) := by
    unfold blockEq_tree_gd blockRed_A blockRed_D
    norm_num
  rwa [e] at h

end

end Ising3D
