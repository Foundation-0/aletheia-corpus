import Ising.Shared.Anisotropic.Domain.SlopeDefinitions

/-!
# The eigenvalue near `1` of a perturbed rank-one projection: existence

Combined manuscript, proof of Lemma `aniso:rationality`: "with a unique eigenvalue in the first
disc". For a square complex matrix `T` with `‖T - |e⟩⟨e|‖ ≤ 1/64` (`ℓ∞` operator norm) this file
produces the eigenvalue `λ` near `1` together with a right and a left eigenvector normalised at
`e`.

Route (the paper's block form, in a division-free variant). Write `T = |e⟩⟨e| + D` with
`‖D‖ ≤ 1/64`. A right eigenvector `v = (1, x)` with eigenvalue `λ = 1 + (D v)_e` is the same as
a fixed point of `x_i ↦ (D v)_i - (D v)_e x_i` (`i ≠ e`); on the closed ball `‖x‖_∞ ≤ 1/32`
this map is a contraction with constant `3/64 ≤ 1/2` and maps the ball into itself
(`combRZ_blk_right`, Banach's fixed point theorem); then `|λ - 1| ≤ |(D v)_e| ≤ 1/64`. A left
eigenvector exists because `det (λ - T) = 0`; any left eigenvector `u` satisfies
`|λ| Σ_{j ≠ e} |u j| ≤ (1/64) Σ_j |u j|`, so `u e ≠ 0` and after normalisation
`Σ_{j ≠ e} |u j| ≤ 1/62` (`combRZ_blk_left`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.Operator

namespace Ising3D

/-- Every entry of `D z` is bounded by `‖D‖ ‖z‖` (`ℓ∞` operator norm, sup norm on vectors). -/
theorem combRZ_blk_norm_mulVec_apply_le {ι : Type*} [Fintype ι] (D : Matrix ι ι ℂ)
    (z : ι → ℂ) (i : ι) : ‖(D *ᵥ z) i‖ ≤ combRZ_opNorm D * ‖z‖ :=
  (norm_le_pi_norm (D *ᵥ z) i).trans (Matrix.linfty_opNorm_mulVec D z)

/-- **Right eigenvector by a contraction.** Let `‖D‖ ≤ 1/64`. For `x` in the closed ball of
radius `1/32` (sup norm) let `w` be `x` with the `e`-entry replaced by `1`; the map sending `x`
to `(D w)_i - (D w)_e x_i` (`i ≠ e`, and `0` at `e`) is a contraction of that ball with constant
`1/2`. Its fixed point gives `v` with `v e = 1`, `|v i| ≤ 1/32` for `i ≠ e`, `‖v‖ ≤ 1` and
`(|e⟩⟨e| + D) v = (1 + (D v)_e) v`. -/
theorem combRZ_blk_right {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (D : Matrix ι ι ℂ)
    (hD : combRZ_opNorm D ≤ 1 / 64) :
    ∃ v : ι → ℂ, v e = 1 ∧ (∀ i, i ≠ e → ‖v i‖ ≤ 1 / 32) ∧ ‖v‖ ≤ 1 ∧
      (Matrix.single e e 1 + D) *ᵥ v = (1 + (D *ᵥ v) e) • v := by
  have hDz : ∀ (z : ι → ℂ) (i : ι), ‖(D *ᵥ z) i‖ ≤ 1 / 64 * ‖z‖ := fun z i ↦
    (combRZ_blk_norm_mulVec_apply_le D z i).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg z))
  let w : (ι → ℂ) → ι → ℂ := fun x j ↦ if j = e then 1 else x j
  let F : (ι → ℂ) → ι → ℂ := fun x i ↦
    if i = e then 0 else (D *ᵥ w x) i - (D *ᵥ w x) e * x i
  let s : Set (ι → ℂ) := Metric.closedBall 0 (1 / 32)
  have hwe : ∀ x, w x e = 1 := fun x ↦ by simp [w]
  have hwi : ∀ x i, i ≠ e → w x i = x i := fun x i hi ↦ by simp [w, hi]
  have hFe : ∀ x, F x e = 0 := fun x ↦ by simp [F]
  have hFi : ∀ x i, i ≠ e → F x i = (D *ᵥ w x) i - (D *ᵥ w x) e * x i :=
    fun x i hi ↦ by simp [F, hi]
  have hxi : ∀ x ∈ s, ∀ i, ‖x i‖ ≤ 1 / 32 := fun x hx i ↦
    (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  have hw : ∀ x ∈ s, ‖w x‖ ≤ 1 := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    by_cases hj : j = e
    · rw [hj, hwe, norm_one]
    · rw [hwi x j hj]
      linarith [hxi x hx j]
  have hwsub : ∀ x y, ‖w x - w y‖ ≤ ‖x - y‖ := by
    intro x y
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    by_cases hj : j = e
    · rw [hj, Pi.sub_apply, hwe, hwe, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [Pi.sub_apply, hwi x j hj, hwi y j hj]
      exact norm_le_pi_norm (x - y) j
  have hDw : ∀ x ∈ s, ∀ i, ‖(D *ᵥ w x) i‖ ≤ 1 / 64 := fun x hx i ↦
    (hDz (w x) i).trans (by linarith [hw x hx])
  have hmaps : Set.MapsTo F s s := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    by_cases hi : i = e
    · rw [hi, hFe, norm_zero]
      norm_num
    · rw [hFi x i hi]
      have h1 := hDw x hx i
      have h2 := hDw x hx e
      have h3 := hxi x hx i
      have h4 := norm_sub_le ((D *ᵥ w x) i) ((D *ᵥ w x) e * x i)
      rw [norm_mul] at h4
      nlinarith [norm_nonneg ((D *ᵥ w x) e), norm_nonneg (x i)]
  have hlip : ∀ x ∈ s, ∀ y ∈ s, ‖F x - F y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    by_cases hi : i = e
    · rw [hi, Pi.sub_apply, hFe, hFe, sub_self, norm_zero]
      positivity
    · have hid : (F x - F y) i = (D *ᵥ (w x - w y)) i - (D *ᵥ w x) e * (x i - y i)
          - (D *ᵥ (w x - w y)) e * y i := by
        rw [Pi.sub_apply, hFi x i hi, hFi y i hi, Matrix.mulVec_sub, Pi.sub_apply,
          Pi.sub_apply]
        ring
      rw [hid]
      have h1 : ‖(D *ᵥ (w x - w y)) i‖ ≤ 1 / 64 * ‖x - y‖ :=
        (hDz _ i).trans (by linarith [hwsub x y])
      have h2 := hDw x hx e
      have h3 : ‖(D *ᵥ (w x - w y)) e‖ ≤ 1 / 64 * ‖x - y‖ :=
        (hDz _ e).trans (by linarith [hwsub x y])
      have h4 : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
      have h5 := hxi y hy i
      have h6 := norm_sub_le ((D *ᵥ (w x - w y)) i - (D *ᵥ w x) e * (x i - y i))
        ((D *ᵥ (w x - w y)) e * y i)
      have h7 := norm_sub_le ((D *ᵥ (w x - w y)) i) ((D *ᵥ w x) e * (x i - y i))
      rw [norm_mul] at h6 h7
      nlinarith [norm_nonneg ((D *ᵥ w x) e), norm_nonneg (x i - y i), norm_nonneg (y i),
        norm_nonneg ((D *ᵥ (w x - w y)) e), norm_nonneg (x - y)]
  have hK : ContractingWith (1 / 2 : NNReal) (hmaps.restrict F s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have := hlip a.1 a.2 b.1 b.2
    simpa using this
  obtain ⟨x, hxs, hfix, -⟩ := hK.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self (by norm_num)) (edist_ne_top _ _)
  have hfx : F x = x := hfix
  refine ⟨w x, hwe x, fun i hi ↦ ?_, hw x hxs, ?_⟩
  · rw [hwi x i hi]
    exact hxi x hxs i
  · ext i
    rw [Matrix.add_mulVec, Matrix.single_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = e
    · rw [hi, Function.update_self, hwe, one_mul, mul_one]
    · have h := congrFun hfx i
      rw [hFi x i hi] at h
      rw [Function.update_of_ne hi, Pi.zero_apply, hwi x i hi, zero_add]
      linear_combination h

/-- **Left eigenvector by an a priori estimate.** Let `‖T - |e⟩⟨e|‖ ≤ 1/64` and let `λ` with
`|λ - 1| ≤ 1/64` be an eigenvalue of `T` with a right eigenvector `v`, `v e = 1`. Then `λ` has a
left eigenvector `u` with `u e = 1` and `Σ_{j ≠ e} |u j| ≤ 1/32`: for any left eigenvector `u`,
`|λ| Σ_{j ≠ e} |u j| ≤ (1/64) Σ_j |u j|`, which forces `u e ≠ 0` and, after normalisation,
`Σ_{j ≠ e} |u j| ≤ 1/62`. -/
theorem combRZ_blk_left {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (lam : ℂ)
    (hlam : ‖lam - 1‖ ≤ 1 / 64) (v : ι → ℂ) (hve : v e = 1) (hv : T *ᵥ v = lam • v) :
    ∃ u : ι → ℂ, u e = 1 ∧ Matrix.vecMul u T = lam • u ∧
      ∑ j ∈ Finset.univ.erase e, ‖u j‖ ≤ 1 / 32 := by
  set D := T - Matrix.single e e 1 with hDdef
  have hrow : ∀ i, ∑ j, ‖D i j‖ ≤ 1 / 64 := (combRZ_opNorm_le_iff D (by norm_num)).mp hT
  have hdet : (lam • (1 : Matrix ι ι ℂ) - T).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, fun h ↦ ?_, ?_⟩
    · have h1 := congrFun h e
      rw [hve, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
  obtain ⟨u0, hu0ne, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hu0T : Matrix.vecMul u0 T = lam • u0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hu0
    exact hu0.symm
  have hcoord : ∀ j, j ≠ e → lam * u0 j = ∑ i, u0 i * D i j := by
    intro j hj
    have h1 := congrFun hu0T j
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hDdef, Matrix.sub_apply, Matrix.single_apply_of_col_ne e i (Ne.symm hj), sub_zero]
  set S := ∑ j ∈ Finset.univ.erase e, ‖u0 j‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlamn : 63 / 64 ≤ ‖lam‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) lam
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have key : ‖lam‖ * S ≤ 1 / 64 * (‖u0 e‖ + S) := by
    calc ‖lam‖ * S = ∑ j ∈ Finset.univ.erase e, ‖lam * u0 j‖ := by
          rw [hS, Finset.mul_sum]
          simp only [norm_mul]
      _ = ∑ j ∈ Finset.univ.erase e, ‖∑ i, u0 i * D i j‖ :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hcoord j (Finset.ne_of_mem_erase hj)]
      _ ≤ ∑ j ∈ Finset.univ.erase e, ∑ i, ‖u0 i‖ * ‖D i j‖ :=
          Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ j, ∑ i, ‖u0 i‖ * ‖D i j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = ∑ i, ‖u0 i‖ * ∑ j, ‖D i j‖ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ i, ‖u0 i‖ * (1 / 64) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg _)
      _ = 1 / 64 * (‖u0 e‖ + S) := by
          rw [← Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hS]
          ring
  have hSle : 62 * S ≤ ‖u0 e‖ := by nlinarith
  have hu0e : u0 e ≠ 0 := by
    intro h0
    apply hu0ne
    have hS1 : S = 0 := by
      rw [h0, norm_zero] at hSle
      linarith
    funext j
    by_cases hj : j = e
    · rw [hj, h0, Pi.zero_apply]
    · have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hS1 j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rw [Pi.zero_apply]
      exact norm_eq_zero.mp h2
  refine ⟨(u0 e)⁻¹ • u0, ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hu0e]
  · rw [Matrix.smul_vecMul, hu0T, smul_comm]
  · have h3 : ∑ j ∈ Finset.univ.erase e, ‖((u0 e)⁻¹ • u0) j‖ = ‖u0 e‖⁻¹ * S := by
      rw [hS, Finset.mul_sum]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [h3, inv_mul_le_iff₀ (norm_pos_iff.mpr hu0e)]
    linarith

/-- **Existence of the eigenvalue near `1`.** If `‖T - |e⟩⟨e|‖ ≤ 1/64` (`ℓ∞` operator norm),
there are `λ` with `|λ - 1| ≤ 1/32`, a right eigenvector `v` and a left eigenvector `u` of `T`
for `λ`, normalised by `v e = u e = 1`, with `|v i| ≤ 1/32` for `i ≠ e` and
`Σ_{j ≠ e} |u j| ≤ 1/32`. -/
theorem combRZ_exists_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    ∃ (lam : ℂ) (v u : ι → ℂ), ‖lam - 1‖ ≤ 1 / 32 ∧ T.mulVec v = lam • v ∧
      Matrix.vecMul u T = lam • u ∧ v e = 1 ∧ u e = 1 ∧ (∀ i, i ≠ e → ‖v i‖ ≤ 1 / 32) ∧
      ∑ j ∈ Finset.univ.erase e, ‖u j‖ ≤ 1 / 32 := by
  set D := T - Matrix.single e e 1 with hDdef
  have hTD : T = Matrix.single e e 1 + D := by
    rw [hDdef]
    abel
  obtain ⟨v, hve, hvb, hvn, hTv⟩ := combRZ_blk_right e D hT
  have hlam : ‖(1 + (D *ᵥ v) e) - 1‖ ≤ 1 / 64 := by
    rw [add_sub_cancel_left]
    refine (combRZ_blk_norm_mulVec_apply_le D v e).trans ?_
    nlinarith [combRZ_opNorm_nonneg D, norm_nonneg v]
  have hTv' : T *ᵥ v = (1 + (D *ᵥ v) e) • v := by
    rw [hTD]
    exact hTv
  obtain ⟨u, hue, hu, hub⟩ := combRZ_blk_left e T hT _ hlam v hve hTv'
  exact ⟨_, v, u, hlam.trans (by norm_num), hTv', hu, hve, hue, hvb, hub⟩

end Ising3D
