/-
Rung 0 (substrate) — NON-ABELIAN AFFINE GAUGE FOLD HIERARCHY, THREE SO(D) INVOLUTIONS WITH S₃
COXETER RELATIONS, SYMPLECTIC / CARTAN TORUS CLOSURE, AND TWO-TIER CHANNEL COMPETITION (Module 24).

Extends already-certified Rung-0 modules (`root := .mathematics`, `rung := 0`, zero substrate-spine
objects):
  - `PlatonicProcrustes` (`IsOrthogonal`),
  - `FoldCoreVirtualMemoryLaws` (Module 22: `bHot`),
  - `FoldCoreGaugeCapitalBridge` (Module 23: `GaugeFoldState`, `gaugeFoldComp`).

Pure finite-dimensional real analysis, discrete index arithmetic, matrix algebra, and exact
calculus. Zero `sorry`, standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (5 registered headline theorems with `NodeMeta` declarations):
1. **Part 1 — Local-Rotation Mean vs. Abelian-Linear Affine Swap Hierarchy
   (`localRotMean_vs_abelianAffine_swap_hierarchy`):**
   - Defines the permutation-invariant fold `localRotMean f = (B : ℝ)⁻¹ • ∑ i, (f i).R *ᵥ (f i).z`
     and proves exact permutation invariance `localRotMean (f ∘ σ) = localRotMean f` for every
     `σ : Equiv.Perm (Fin B)` (intended to mirror the `B2_LOCALROT_MEAN` control formula).
   - Proves the exact two-packet affine swap discrepancy identities:
     `(gaugeFoldComp s₂ s₁).R - (gaugeFoldComp s₁ s₂).R = s₂.R * s₁.R - s₁.R * s₂.R` and
     `(gaugeFoldComp s₂ s₁).z - (gaugeFoldComp s₁ s₂).z = (s₂.R - 1) *ᵥ s₁.z - (s₁.R - 1) *ᵥ s₂.z`.
   - Proves the **Abelian-Linear Affine Separation**: for EVERY `2 ≤ D`, concrete packets
     `s₁ = (1, e₀)` and `s₂ = (planarRot01 D (π/2), e₀)` have commuting `SO(D)` matrices
     (`IsOrthogonal`, `det = 1`, `s₁.R * s₂.R = s₂.R * s₁.R`), yet strictly distinct affine folded
     states (`(gaugeFoldComp s₂ s₁).z 0 = 1 ≠ 2 = (gaugeFoldComp s₁ s₂).z 0` and coord 1 is
     `1 ≠ 0`), whereas `localRotMean ![s₁, s₂] = localRotMean ![s₂, s₁]`.
2. **Part 2 — Rodrigues One-Parameter `SO(D)` Subgroup, Three `SO(D)` Involutions Satisfying the
   `S₃` Coxeter Relations (`4 ≤ D`), & Commuting-Matrix Action Obstruction
   (`so_rodrigues_involution_and_S3_nonabelian_separation`):**
   - For ANY `D : ℕ`, orthonormal pair `u, v : Fin D → ℝ`, and `θ, θ₁, θ₂ : ℝ`, proves all
     one-parameter `SO(D)` subgroup laws for `rodriguesPlane u v θ`: `rodriguesPlane u v 0 = 1`,
     `rodriguesPlane u v (θ₁ + θ₂) = rodriguesPlane u v θ₁ * rodriguesPlane u v θ₂`,
     `IsOrthogonal (rodriguesPlane u v θ)`, **`Matrix.det (rodriguesPlane u v θ) = 1`** (avoiding
     `det = -1` reflections for all `θ`), and `rodriguesPlane u v π` is an exact involution
     (`R² = 1`) flipping `u ↦ -u`, `v ↦ -v` while fixing every vector `w ⟂ u, v`.
   - For EVERY `4 ≤ D` (specific to this 4-coordinate construction; `S₃` also embeds in `SO(3)` as
     `D₃`), builds three `180°` Rodrigues rotations `s3Swap D 0 1`, `s3Swap D 1 2`, `s3Swap D 0 2`
     in **`SO(D)`** (each swaps two of `{e₀, e₁, e₂}` and flips `e₃ ↦ -e₃` to preserve `det = 1`),
     proving `IsOrthogonal`, `det = 1`, `τ * τ = 1`, exact `S₃` Coxeter braid relations
     `τ₀₁ τ₁₂ τ₀₁ = τ₀₂` and `τ₁₂ τ₀₁ τ₁₂ = τ₀₂`, and strict non-commutative action separation
     `(s3Swap D 1 2 * s3Swap D 0 1) *ᵥ e₀ = e₂ ≠ e₁ = (s3Swap D 0 1 * s3Swap D 1 2) *ᵥ e₀`.
   - Proves the **Commuting-Matrix Action Obstruction**: any commuting pair `A * B = B * A` satisfies
     `(A * B) *ᵥ z₀ = (B * A) *ᵥ z₀` for every seed `z₀` (contrapositively, `(A * B) *ᵥ z₀ ≠
     (B * A) *ᵥ z₀ → A * B ≠ B * A`), and any single matrix `R` generates a commuting cyclic
     submonoid (`R ^ a * R ^ b = R ^ b * R ^ a`).
3. **Part 3 — Global Singularity-Free Symplectic Companion on `S^{2m-1}` & Standard Cartan Torus
   `SO(2)^m` Closure (`symplectic_skew_orthogonal_and_cartan_torus_closure_law`):**
   - For ANY `m : ℕ` and ANY `u : Fin (2 * m) → ℝ`, defines `sympJ u` pairing `(2k, 2k+1) ↦ (-u(2k+1), u(2k))`
     and proves `dotVec u (sympJ u) = 0`, `dotVec (sympJ u) (sympJ u) = dotVec u u`, and
     `sympJ (sympJ u) = -u` everywhere (zero collinear singularities on `S^{2m-1}`).
   - For ANY `m : ℕ` and ANY `φ, ψ : Fin m → ℝ`, defines the `2m × 2m` block-diagonal standard Cartan
     torus `cartanTorus m φ` and proves `cartanTorus m 0 = 1`,
     `cartanTorus m (φ + ψ) = cartanTorus m φ * cartanTorus m ψ`, strict commutativity
     `cartanTorus m φ * cartanTorus m ψ = cartanTorus m ψ * cartanTorus m φ`,
     `IsOrthogonal (cartanTorus m φ)`, and `Matrix.det (cartanTorus m φ) = 1`.
4. **Part 4 — Two-Tier Softmax Channel-Competition Shadowing & Exact Ceiling Cold-Block Parity
   (`twoTier_shortcut_shadowing_and_cold_index_parity_law`):**
   - For the exact scalar two-channel softmax readout `twoChannelOut s_F s_U v_F v_U` and quadratic
     loss `twoChannelLoss s_F s_U v_F v_U yStar`:
     (a) Proves `0 < w_U < 1`, exact `deriv` w.r.t. unfolded logit `s_U` and folded logit `s_F`;
     (b) **Coarse-Warmup Gradient-Shadowing (`v_F = yStar`):** `∂L/∂s_U = w_U^2 (1 - w_U) (v_U - yStar)^2 ≥ 0`,
         strictly positive (`0 < ∂L/∂s_U`, pushing `s_U` down under plain gradient descent) whenever
         `v_U ≠ yStar`, and bounded by `w_U^2 (v_U - yStar)^2`;
     (c) **Unfolding-Starvation Dual (`v_U = yStar`):** `∂L/∂s_F = (1 - w_U)^2 w_U (v_F - yStar)^2 ≥ 0`,
         strictly positive (`0 < ∂L/∂s_F`) whenever `v_F ≠ yStar`, and whenever `1 - w_U ≤ δ`
         (`0 ≤ δ`), `|∂L/∂s_F| ≤ δ^2 (v_F - yStar)^2`.
   - Defines `nColdCeil B W_blks Tl := ((Tl + B - 1) / B) - W_blks` and proves for all
     `0 < B`, `1 ≤ W_blks`, `0 < Tl`: `nColdCeil B W_blks Tl = bHot B W_blks (Tl - 1)`,
     every `b < nColdCeil B W_blks Tl` satisfies `(b + 1) * B ≤ Tl` (zero padding contamination),
     and `nColdCeil 16 4 255 = 12` vs `255 / 16 - 4 = 11`.
5. **Part 5 — Concrete Non-Vacuity Witness (`module24_nonvacuity_witness`):**
   - Discharges concrete finite witnesses for Theorems 1–4 at `D = 4, m = 2, B = 16, W_blks = 4, Tl = 255`,
     including an explicit cyclic-shift fixed point `rollVec u4 = u4` at `u4 = ![1/2, 1/2, 1/2, 1/2]`
     alongside `dotVec u4 (sympJ u4) = 0`, `rodriguesPlane u4 (sympJ u4) (π/3)` (`IsOrthogonal`, `det = 1`),
     `S₃` Coxeter witnesses in `SO(4)`, `cartanTorus 2`, exact two-channel shadowing & starvation dual
     derivatives, and `(11 + 1) * 16 ≤ 255`.

HARD BOUNDARY (do not round up):
- Pure finite-dimensional real analysis, discrete arithmetic, and matrix algebra (`root := .mathematics`).
  No PyTorch autograd tape, no AdamW convergence guarantee, no empirical NLL or accuracy, no
  parameter-count matching claim, and no empirical language claim are formalized here. Theorem 2
  proves the `S₃` Coxeter relations and non-abelian action directly rather than constructing a
  bundled Mathlib `Equiv.Perm (Fin 3) →* specialOrthogonalGroup` homomorphism. Theorem 4 formalizes
  the scalar two-channel softmax quadratic loss (`twoChannelLoss`) as an exact analytical model of
  channel competition, not a full multi-layer transformer cross-entropy trajectory.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.PlatonicProcrustes
import Foundation.Rung0_Substrate.FoldCoreVirtualMemoryLaws
import Foundation.Rung0_Substrate.FoldCoreGaugeCapitalBridge

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition

open Foundation.Meta
open Foundation.Rung0.FoldCoreVirtualMemory
open Foundation.Rung0.FoldCoreGaugeCapitalBridge
open Foundation.Rung0.PlatonicProcrustes
open scoped BigOperators Matrix

noncomputable section

/-! ## Shared Helpers: Euclidean Dot Product, Outer Product, Basis Vectors, & 2D Planar Rotations -/

section Helpers

/-- Standard Euclidean dot product on `Fin D → ℝ`. -/
def dotVec {D : ℕ} (a b : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, a i * b i

/-- Rank-1 outer product `a bᵀ` as a `D × D` real matrix. -/
def outer {D : ℕ} (a b : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => a i * b j

/-- Standard basis vector `e_idx` in `Fin D → ℝ` (returns `0` if `D ≤ idx`). -/
def basisVec (D idx : ℕ) : Fin D → ℝ :=
  fun i => if i.val = idx then 1 else 0

/-- 2×2 counter-clockwise rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | _, _ => Real.cos θ

/-- Embedding of a 2D rotation on the `(0, 1)` plane into `Mat_D(ℝ)` (identity on coords `≥ 2`; intended for `2 ≤ D`). -/
def planarRot01 (D : ℕ) (θ : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then Real.cos θ
    else if i.val = 0 ∧ j.val = 1 then -Real.sin θ
    else if i.val = 1 ∧ j.val = 0 then Real.sin θ
    else if i.val = 1 ∧ j.val = 1 then Real.cos θ
    else if i = j then 1 else 0

private lemma dotVec_comm {D : ℕ} (a b : Fin D → ℝ) : dotVec a b = dotVec b a := by
  simp only [dotVec, mul_comm]

private lemma outer_transpose {D : ℕ} (a b : Fin D → ℝ) : (outer a b)ᵀ = outer b a := by
  ext i j
  simp [outer, mul_comm]

private lemma outer_mul_outer {D : ℕ} (a b c d : Fin D → ℝ) :
    outer a b * outer c d = (dotVec b c) • outer a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, outer, Matrix.of_apply, dotVec, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma outer_mulVec {D : ℕ} (a b x : Fin D → ℝ) :
    outer a b *ᵥ x = (dotVec b x) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outer, Matrix.of_apply, Pi.smul_apply, dotVec, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma rot2_det (θ : ℝ) : Matrix.det (rot2 θ) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  have h := Real.cos_sq_add_sin_sq θ
  linarith [sq (Real.cos θ), sq (Real.sin θ)]

/-- Equivalence splitting `Fin D` into `Fin k ⊕ Fin (D - k)` whenever `k ≤ D`. -/
private def splitFinEquiv (k D : ℕ) (hk : k ≤ D) : Fin D ≃ Fin k ⊕ Fin (D - k) where
  toFun i :=
    if h : i.val < k then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - k, by omega⟩
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨k + j.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega
  right_inv x := by
    cases x with
    | inl i =>
        have hi : i.val < k := i.isLt
        simp [hi]
    | inr j =>
        have hj : ¬ (k + j.val < k) := by omega
        simp only [hj, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega

private lemma planarRot01_isOrthogonal {D : ℕ} (hD : 2 ≤ D) (θ : ℝ) :
    IsOrthogonal (planarRot01 D θ) := by
  rw [isOrthogonal_iff_transpose_mul_self]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h0 : 0 < D := by omega
  have h1 : 1 < D := by omega
  have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have h := Real.cos_sq_add_sin_sq θ
    linarith [sq (Real.cos θ), sq (Real.sin θ)]
  by_cases hi0 : i.val = 0
  · have hsum : ∑ k : Fin D, (planarRot01 D θ)ᵀ i k * planarRot01 D θ k j =
        planarRot01 D θ ⟨0, h0⟩ i * planarRot01 D θ ⟨0, h0⟩ j +
        planarRot01 D θ ⟨1, h1⟩ i * planarRot01 D θ ⟨1, h1⟩ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0⟩ : Fin D))]
      have h1mem : (⟨1, h1⟩ : Fin D) ∈ Finset.univ.erase (⟨0, h0⟩ : Fin D) := by
        simp [Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest : ∑ k ∈ (Finset.univ.erase ⟨0, h0⟩).erase ⟨1, h1⟩,
          (planarRot01 D θ)ᵀ i k * planarRot01 D θ k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ ⟨1, h1⟩ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ ⟨0, h0⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk0v : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have hk1v : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        have hki : k ≠ i := fun h => hk0v (by rw [h, hi0])
        simp [Matrix.transpose_apply, planarRot01, hk0v, hk1v, hki]
      rw [hrest, add_zero]
      rfl
    rw [hsum]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [planarRot01, hj0, hij, hcs]
    · have hij : i ≠ j := fun h => hj0 (by rw [← h, hi0])
      by_cases hj1 : j.val = 1
      · simp [planarRot01, hi0, hj1, hij]; ring
      · have h0j : (⟨0, h0⟩ : Fin D) ≠ j := fun h => hj0 (by rw [← h])
        have h1j : (⟨1, h1⟩ : Fin D) ≠ j := fun h => hj1 (by rw [← h])
        simp [planarRot01, hi0, hj0, hj1, hij, h0j, h1j]
  · by_cases hi1 : i.val = 1
    · have hsum : ∑ k : Fin D, (planarRot01 D θ)ᵀ i k * planarRot01 D θ k j =
          planarRot01 D θ ⟨0, h0⟩ i * planarRot01 D θ ⟨0, h0⟩ j +
          planarRot01 D θ ⟨1, h1⟩ i * planarRot01 D θ ⟨1, h1⟩ j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0⟩ : Fin D))]
        have h1mem : (⟨1, h1⟩ : Fin D) ∈ Finset.univ.erase (⟨0, h0⟩ : Fin D) := by
          simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hrest : ∑ k ∈ (Finset.univ.erase ⟨0, h0⟩).erase ⟨1, h1⟩,
            (planarRot01 D θ)ᵀ i k * planarRot01 D θ k j = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k ≠ ⟨1, h1⟩ := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ ⟨0, h0⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hk0v : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          have hk1v : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
          have hki : k ≠ i := fun h => hk1v (by rw [h, hi1])
          simp [Matrix.transpose_apply, planarRot01, hk0v, hk1v, hki]
        rw [hrest, add_zero]
        rfl
      rw [hsum]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => by rw [h] at hi1; omega
        simp [planarRot01, hi1, hj0, hij]; ring
      · by_cases hj1 : j.val = 1
        · have hij : i = j := Fin.ext (by omega)
          simp [planarRot01, hj1, hij]; linarith
        · have hij : i ≠ j := fun h => hj1 (by rw [← h, hi1])
          have h0j : (⟨0, h0⟩ : Fin D) ≠ j := fun h => hj0 (by rw [← h])
          have h1j : (⟨1, h1⟩ : Fin D) ≠ j := fun h => hj1 (by rw [← h])
          simp [planarRot01, hi1, hj0, hj1, hij, h0j, h1j]
    · have hsum : ∑ k : Fin D, (planarRot01 D θ)ᵀ i k * planarRot01 D θ k j =
          planarRot01 D θ i i * planarRot01 D θ i j := by
        refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hki
        simp [Matrix.transpose_apply, planarRot01, hi0, hi1, hki]
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp [planarRot01, hi0, hi1]
      · simp [planarRot01, hi0, hi1, hij]

private lemma planarRot01_det {D : ℕ} (hD : 2 ≤ D) (θ : ℝ) :
    Matrix.det (planarRot01 D θ) = 1 := by
  let e := splitFinEquiv 2 D hD
  have hre : Matrix.reindex e e (planarRot01 D θ) =
      Matrix.fromBlocks (rot2 θ) 0 0 (1 : Matrix (Fin (D - 2)) (Fin (D - 2)) ℝ) := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, splitFinEquiv, planarRot01, rot2]
      | inr b =>
        have hb1 : 2 + b.val ≠ 1 := by omega
        have hne : (⟨a.val, by omega⟩ : Fin D) ≠ ⟨2 + b.val, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h; omega
        fin_cases a <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, splitFinEquiv, planarRot01,
            hb1, hne]
    | inr a =>
      have ha1 : 2 + a.val ≠ 1 := by omega
      cases y with
      | inl b =>
        have hne : (⟨2 + a.val, by omega⟩ : Fin D) ≠ ⟨b.val, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h; omega
        fin_cases b <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, splitFinEquiv, planarRot01,
            ha1, hne]
      | inr b =>
        have hb1 : 2 + b.val ≠ 1 := by omega
        have hiff : ((⟨2 + a.val, by omega⟩ : Fin D) = ⟨2 + b.val, by omega⟩) ↔ a = b := by
          simp [Fin.ext_iff]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e, splitFinEquiv,
          planarRot01, ha1, hb1, hiff]
  have hdet := Matrix.det_reindex_self e (planarRot01 D θ)
  rw [← hdet, hre, Matrix.det_fromBlocks_zero₂₁, rot2_det, Matrix.det_one, mul_one]

end Helpers

/-! ## Part 1: Local-Rotation Mean vs. Abelian-Linear Affine Swap Hierarchy -/

section LocalRotMeanVsAbelianAffine

/-- Permutation-invariant local-rotation mean (intended to mirror the `B2_LOCALROT_MEAN` control):
    rotates each token's own payload by its own matrix `R_i` and averages across the block. -/
def localRotMean {D B : ℕ} (f : Fin B → GaugeFoldState D) : Fin D → ℝ :=
  (B : ℝ)⁻¹ • ∑ i : Fin B, (f i).R *ᵥ (f i).z

private lemma localRotMean_perm_invariant {D B : ℕ} (σ : Equiv.Perm (Fin B))
    (f : Fin B → GaugeFoldState D) :
    localRotMean (f ∘ σ) = localRotMean f := by
  simp only [localRotMean, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv σ (fun i => (f (σ i)).R *ᵥ (f (σ i)).z)
    (fun j => (f j).R *ᵥ (f j).z) (fun _ => rfl)

private lemma gaugeFoldComp_swap_diff {D : ℕ} (s₁ s₂ : GaugeFoldState D) :
    (gaugeFoldComp s₂ s₁).R - (gaugeFoldComp s₁ s₂).R = s₂.R * s₁.R - s₁.R * s₂.R ∧
    (gaugeFoldComp s₂ s₁).z - (gaugeFoldComp s₁ s₂).z =
      (s₂.R - 1) *ᵥ s₁.z - (s₁.R - 1) *ᵥ s₂.z := by
  refine ⟨rfl, ?_⟩
  simp only [gaugeFoldComp, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

private lemma planarRot01_pi_div_two_mulVec_e0 {D : ℕ} (hD : 2 ≤ D) :
    planarRot01 D (Real.pi / 2) *ᵥ basisVec D 0 = basisVec D 1 := by
  ext i
  have h0 : 0 < D := by omega
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin D, planarRot01 D (Real.pi / 2) i j * basisVec D 0 j =
      planarRot01 D (Real.pi / 2) i ⟨0, h0⟩ * basisVec D 0 ⟨0, h0⟩ := by
    refine Finset.sum_eq_single (⟨0, h0⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [basisVec, hj0]
  rw [hsum]
  by_cases hi0 : i.val = 0
  · simp [planarRot01, basisVec, hi0, Real.cos_pi_div_two]
  · by_cases hi1 : i.val = 1
    · simp [planarRot01, basisVec, hi1, Real.sin_pi_div_two]
    · have hi0' : i ≠ ⟨0, h0⟩ := fun h => hi0 (by rw [h])
      simp [planarRot01, basisVec, hi0, hi1, hi0']

/-- **Theorem 1 (Module 24, Part 1):** Local-rotation mean vs. Abelian-linear affine swap hierarchy. -/
theorem localRotMean_vs_abelianAffine_swap_hierarchy :
    (∀ {D B : ℕ} (σ : Equiv.Perm (Fin B)) (f : Fin B → GaugeFoldState D),
      localRotMean (f ∘ σ) = localRotMean f) ∧
    (∀ {D : ℕ} (s₁ s₂ : GaugeFoldState D),
      (gaugeFoldComp s₂ s₁).R - (gaugeFoldComp s₁ s₂).R = s₂.R * s₁.R - s₁.R * s₂.R ∧
      (gaugeFoldComp s₂ s₁).z - (gaugeFoldComp s₁ s₂).z =
        (s₂.R - 1) *ᵥ s₁.z - (s₁.R - 1) *ᵥ s₂.z) ∧
    (∀ {D : ℕ} (hD : 2 ≤ D),
      let s₁ : GaugeFoldState D := ⟨1, basisVec D 0⟩
      let s₂ : GaugeFoldState D := ⟨planarRot01 D (Real.pi / 2), basisVec D 0⟩
      IsOrthogonal s₁.R ∧ Matrix.det s₁.R = 1 ∧
      IsOrthogonal s₂.R ∧ Matrix.det s₂.R = 1 ∧
      s₁.R * s₂.R = s₂.R * s₁.R ∧
      (gaugeFoldComp s₂ s₁).z ⟨0, by omega⟩ = 1 ∧
      (gaugeFoldComp s₁ s₂).z ⟨0, by omega⟩ = 2 ∧
      (gaugeFoldComp s₂ s₁).z ⟨1, by omega⟩ = 1 ∧
      (gaugeFoldComp s₁ s₂).z ⟨1, by omega⟩ = 0 ∧
      (gaugeFoldComp s₂ s₁).z ≠ (gaugeFoldComp s₁ s₂).z ∧
      localRotMean ![s₁, s₂] = localRotMean ![s₂, s₁]) := by
  refine ⟨fun σ f => localRotMean_perm_invariant σ f,
          fun s₁ s₂ => gaugeFoldComp_swap_diff s₁ s₂, ?_⟩
  intro D hD s₁ s₂
  have h1_orth : IsOrthogonal s₁.R := by
    rw [isOrthogonal_iff_transpose_mul_self]; simp [s₁]
  have h1_det : Matrix.det s₁.R = 1 := Matrix.det_one
  have h2_orth : IsOrthogonal s₂.R := planarRot01_isOrthogonal hD (Real.pi / 2)
  have h2_det : Matrix.det s₂.R = 1 := planarRot01_det hD (Real.pi / 2)
  have hcomm : s₁.R * s₂.R = s₂.R * s₁.R := by simp [s₁]
  have hrot : s₂.R *ᵥ s₁.z = basisVec D 1 := planarRot01_pi_div_two_mulVec_e0 hD
  have hz21_0 : (gaugeFoldComp s₂ s₁).z ⟨0, by omega⟩ = 1 := by
    simp only [gaugeFoldComp, Pi.add_apply, hrot]
    simp [s₂, basisVec]
  have hz12_0 : (gaugeFoldComp s₁ s₂).z ⟨0, by omega⟩ = 2 := by
    simp only [gaugeFoldComp, s₁, s₂, Matrix.one_mulVec, Pi.add_apply]
    simp [basisVec]; norm_num
  have hz21_1 : (gaugeFoldComp s₂ s₁).z ⟨1, by omega⟩ = 1 := by
    simp only [gaugeFoldComp, Pi.add_apply, hrot]
    simp [s₂, basisVec]
  have hz12_1 : (gaugeFoldComp s₁ s₂).z ⟨1, by omega⟩ = 0 := by
    simp only [gaugeFoldComp, s₁, s₂, Matrix.one_mulVec, Pi.add_apply]
    simp [basisVec]
  have hne : (gaugeFoldComp s₂ s₁).z ≠ (gaugeFoldComp s₁ s₂).z := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    rw [hz21_0, hz12_0] at h0
    norm_num at h0
  have hswap : localRotMean ![s₁, s₂] = localRotMean ![s₂, s₁] := by
    have hperm := localRotMean_perm_invariant (Equiv.swap (0 : Fin 2) 1) ![s₁, s₂]
    have hcomp : (![s₁, s₂] ∘ Equiv.swap (0 : Fin 2) 1) = ![s₂, s₁] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp] at hperm
    exact hperm.symm
  exact ⟨h1_orth, h1_det, h2_orth, h2_det, hcomm, hz21_0, hz12_0, hz21_1, hz12_1, hne, hswap⟩

end LocalRotMeanVsAbelianAffine

/-! ## Part 2: Rodrigues One-Parameter `SO(D)` Subgroup, Three `SO(D)` Involutions with `S₃` Coxeter Relations (`4 ≤ D`), & Commuting-Matrix Obstruction -/

section RodriguesAndS3

/-- Rodrigues planar rotation matrix in the orthonormal 2-plane spanned by `(u, v)` by angle `θ`. -/
def rodriguesPlane {D : ℕ} (u v : Fin D → ℝ) (θ : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  1 + Real.sin θ • (outer v u - outer u v) + (Real.cos θ - 1) • (outer u u + outer v v)

private lemma rodriguesPlane_zero {D : ℕ} (u v : Fin D → ℝ) :
    rodriguesPlane u v 0 = 1 := by
  simp [rodriguesPlane]

private lemma rodriguesPlane_transpose {D : ℕ} (u v : Fin D → ℝ) (θ : ℝ) :
    (rodriguesPlane u v θ)ᵀ = rodriguesPlane u v (-θ) := by
  simp only [rodriguesPlane, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_sub, outer_transpose, Real.sin_neg, Real.cos_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma rodriguesPlane_add {D : ℕ} {u v : Fin D → ℝ}
    (huu : dotVec u u = 1) (hvv : dotVec v v = 1) (huv : dotVec u v = 0)
    (θ₁ θ₂ : ℝ) :
    rodriguesPlane u v (θ₁ + θ₂) = rodriguesPlane u v θ₁ * rodriguesPlane u v θ₂ := by
  have hvu : dotVec v u = 0 := by rw [dotVec_comm, huv]
  -- Expand RHS using bilinearity and outer_mul_outer
  simp only [rodriguesPlane]
  have hJ2 : (outer v u - outer u v) * (outer v u - outer u v) = -(outer u u + outer v v) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, outer_mul_outer, huu, hvv, huv, hvu, zero_smul,
      one_smul]
    ext i j; simp; ring
  have hP2 : (outer u u + outer v v) * (outer u u + outer v v) = outer u u + outer v v := by
    simp only [Matrix.add_mul, Matrix.mul_add, outer_mul_outer, huu, hvv, huv, hvu, zero_smul,
      one_smul, add_zero, zero_add]
  have hJP : (outer v u - outer u v) * (outer u u + outer v v) = outer v u - outer u v := by
    simp only [Matrix.sub_mul, Matrix.mul_add, outer_mul_outer, huu, hvv, huv, hvu, zero_smul,
      one_smul]
    ext i j; simp; ring
  have hPJ : (outer u u + outer v v) * (outer v u - outer u v) = outer v u - outer u v := by
    simp only [Matrix.add_mul, Matrix.mul_sub, outer_mul_outer, huu, hvv, huv, hvu, zero_smul,
      one_smul, zero_add, add_zero]
  set J := outer v u - outer u v
  set P := outer u u + outer v v
  have hrhs : (1 + Real.sin θ₁ • J + (Real.cos θ₁ - 1) • P) *
      (1 + Real.sin θ₂ • J + (Real.cos θ₂ - 1) • P) =
      1 + (Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂) • J +
      (Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ - 1) • P := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hJ2, hP2, hJP, hPJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hrhs, Real.sin_add, Real.cos_add]

private lemma rodriguesPlane_isOrthogonal {D : ℕ} {u v : Fin D → ℝ}
    (huu : dotVec u u = 1) (hvv : dotVec v v = 1) (huv : dotVec u v = 0) (θ : ℝ) :
    IsOrthogonal (rodriguesPlane u v θ) := by
  rw [isOrthogonal_iff_transpose_mul_self, rodriguesPlane_transpose,
    ← rodriguesPlane_add huu hvv huv (-θ) θ, neg_add_cancel, rodriguesPlane_zero]

private lemma rodriguesPlane_det {D : ℕ} {u v : Fin D → ℝ}
    (huu : dotVec u u = 1) (hvv : dotVec v v = 1) (huv : dotVec u v = 0) (θ : ℝ) :
    Matrix.det (rodriguesPlane u v θ) = 1 := by
  have horth := (isOrthogonal_iff_transpose_mul_self _).mp
    (rodriguesPlane_isOrthogonal huu hvv huv θ)
  have hsq : Matrix.det (rodriguesPlane u v θ) * Matrix.det (rodriguesPlane u v θ) = 1 := by
    have hd := congrArg Matrix.det horth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hhalf : rodriguesPlane u v θ =
      rodriguesPlane u v (θ / 2) * rodriguesPlane u v (θ / 2) := by
    rw [← rodriguesPlane_add huu hvv huv (θ / 2) (θ / 2), add_halves]
  have hnn : 0 ≤ Matrix.det (rodriguesPlane u v θ) := by
    rw [hhalf, Matrix.det_mul]
    exact mul_self_nonneg _
  nlinarith

private lemma rodriguesPlane_pi_props {D : ℕ} {u v : Fin D → ℝ}
    (huu : dotVec u u = 1) (hvv : dotVec v v = 1) (huv : dotVec u v = 0) :
    rodriguesPlane u v Real.pi * rodriguesPlane u v Real.pi = 1 ∧
    rodriguesPlane u v Real.pi *ᵥ u = -u ∧
    rodriguesPlane u v Real.pi *ᵥ v = -v ∧
    (∀ w : Fin D → ℝ, dotVec u w = 0 → dotVec v w = 0 →
      rodriguesPlane u v Real.pi *ᵥ w = w) := by
  have hpi : rodriguesPlane u v Real.pi = 1 + (-2 : ℝ) • (outer u u + outer v v) := by
    simp only [rodriguesPlane, Real.sin_pi, zero_smul, add_zero, Real.cos_pi]
    norm_num
  have hvu : dotVec v u = 0 := by rw [dotVec_comm, huv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← rodriguesPlane_add huu hvv huv Real.pi Real.pi]
    simp only [rodriguesPlane, show Real.pi + Real.pi = 2 * Real.pi by ring,
      Real.sin_two_mul, Real.sin_pi, Real.cos_two_mul, Real.cos_pi]
    norm_num
  · rw [hpi]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      outer_mulVec, huu, hvu, one_smul, zero_smul, add_zero]
    ext i; simp; ring
  · rw [hpi]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      outer_mulVec, huv, hvv, one_smul, zero_smul, zero_add]
    ext i; simp; ring
  · intro w huw hvw
    rw [hpi]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      outer_mulVec, huw, hvw, zero_smul, add_zero, smul_zero]

/-- Unit difference vector `(e_a - e_b) / √2` (intended for distinct `a, b < D`). -/
def diffUnitVec (D a b : ℕ) : Fin D → ℝ :=
  (Real.sqrt 2)⁻¹ • (basisVec D a - basisVec D b)

/-- `180°` Rodrigues planar rotation `rodriguesPlane ((e_a - e_b)/√2) e₃ π` (intended for distinct
    `a, b < 3` and `4 ≤ D`, where it lies in `SO(D)`, swaps coordinates `a ↔ b`, and flips `e₃ ↦ -e₃`
    to preserve `det = 1`). -/
def s3Swap (D a b : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  rodriguesPlane (diffUnitVec D a b) (basisVec D 3) Real.pi

private lemma dotVec_basisVec {D a b : ℕ} (ha : a < D) :
    dotVec (basisVec D a) (basisVec D b) = if a = b then 1 else 0 := by
  simp only [dotVec]
  have hsum : ∑ i : Fin D, basisVec D a i * basisVec D b i =
      basisVec D a ⟨a, ha⟩ * basisVec D b ⟨a, ha⟩ := by
    refine Finset.sum_eq_single (⟨a, ha⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro i _ hia
    have hi : i.val ≠ a := fun h => hia (Fin.ext h)
    simp [basisVec, hi]
  rw [hsum]
  by_cases hab : a = b
  · simp [basisVec, hab]
  · simp [basisVec, hab]

private lemma diffUnitVec_orthonormal {D a b : ℕ} (ha : a < D) (hb : b < D) (h3 : 3 < D)
    (hab : a ≠ b) (ha3 : a ≠ 3) (hb3 : b ≠ 3) :
    dotVec (diffUnitVec D a b) (diffUnitVec D a b) = 1 ∧
    dotVec (basisVec D 3) (basisVec D 3) = 1 ∧
    dotVec (diffUnitVec D a b) (basisVec D 3) = 0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : dotVec (diffUnitVec D a b) (diffUnitVec D a b) =
        ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
        (dotVec (basisVec D a) (basisVec D a) - 2 * dotVec (basisVec D a) (basisVec D b) +
         dotVec (basisVec D b) (basisVec D b)) := by
      simp only [dotVec, diffUnitVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsq2, dotVec_basisVec ha, dotVec_basisVec ha, dotVec_basisVec hb]
    simp [hab]
    norm_num
  · rw [dotVec_basisVec h3]; simp
  · have h2 : dotVec (diffUnitVec D a b) (basisVec D 3) =
        (Real.sqrt 2)⁻¹ * (dotVec (basisVec D a) (basisVec D 3) - dotVec (basisVec D b) (basisVec D 3)) := by
      simp only [dotVec, diffUnitVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, dotVec_basisVec ha, dotVec_basisVec hb]
    simp [ha3, hb3]

private lemma s3Swap_entry {D a b : ℕ} (hab : a ≠ b) (ha3 : a ≠ 3) (hb3 : b ≠ 3) (i j : Fin D) :
    s3Swap D a b i j =
      if i.val = a then (if j.val = b then 1 else 0)
      else if i.val = b then (if j.val = a then 1 else 0)
      else if i.val = 3 then (if j.val = 3 then -1 else 0)
      else if i = j then 1 else 0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [s3Swap, rodriguesPlane, Real.sin_pi, zero_smul, add_zero, Real.cos_pi,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, outer, Matrix.of_apply,
    diffUnitVec, Pi.smul_apply, Pi.sub_apply, basisVec, smul_eq_mul]
  have hmul : ∀ x y : ℝ,
      ((Real.sqrt 2)⁻¹ * x) * ((Real.sqrt 2)⁻¹ * y) = (2 : ℝ)⁻¹ * (x * y) := by
    intro x y
    calc ((Real.sqrt 2)⁻¹ * x) * ((Real.sqrt 2)⁻¹ * y)
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (x * y) := by ring
      _ = (2 : ℝ)⁻¹ * (x * y) := by rw [hsq2]
  rw [hmul]
  have hba : b ≠ a := hab.symm
  by_cases hia : i.val = a
  · by_cases hjb : j.val = b
    · have hij : i ≠ j := fun h => hab (by rw [← hia, h, hjb])
      simp [hia, hjb, hij, hab, hba, ha3, hb3]; norm_num
    · by_cases hja : j.val = a
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp [hia, hab, ha3]; norm_num
      · have hij : i ≠ j := fun h => hja (by rw [← h, hia])
        by_cases hj3 : j.val = 3 <;> simp [hia, hja, hjb, hj3, hij, hab, ha3, ha3.symm, hb3.symm]
  · by_cases hib : i.val = b
    · by_cases hja : j.val = a
      · have hij : i ≠ j := fun h => hba (by rw [← hib, h, hja])
        simp [hib, hja, hij, hab, hba, ha3, hb3]; norm_num
      · by_cases hjb : j.val = b
        · have hij : i = j := Fin.ext (by omega)
          subst hij
          simp [hib, hba, hb3]; norm_num
        · have hij : i ≠ j := fun h => hjb (by rw [← h, hib])
          by_cases hj3 : j.val = 3 <;> simp [hib, hja, hjb, hj3, hij, hba, hb3, ha3.symm, hb3.symm]
    · by_cases hi3 : i.val = 3
      · by_cases hj3 : j.val = 3
        · have hij : i = j := Fin.ext (by omega)
          subst hij
          simp [hi3, ha3.symm, hb3.symm]
        · have hij : i ≠ j := fun h => hj3 (by rw [← h, hi3])
          by_cases hja : j.val = a <;> by_cases hjb : j.val = b <;>
            simp [hi3, hja, hjb, hj3, hij, ha3, hb3, ha3.symm, hb3.symm]
      · by_cases hij : i = j
        · subst hij
          simp [hia, hib, hi3]
        · by_cases hja : j.val = a <;> by_cases hjb : j.val = b <;> by_cases hj3 : j.val = 3 <;>
            simp [hia, hib, hi3, hja, hjb, hj3, hij]

private lemma s3Swap_mulVec_basis {D a b c : ℕ} (hc : c < D)
    (hab : a ≠ b) (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hc3 : c ≠ 3) :
    s3Swap D a b *ᵥ basisVec D c =
      if c = a then basisVec D b else if c = b then basisVec D a else basisVec D c := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin D, s3Swap D a b i j * basisVec D c j =
      s3Swap D a b i ⟨c, hc⟩ * basisVec D c ⟨c, hc⟩ := by
    refine Finset.sum_eq_single (⟨c, hc⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro j _ hjc
    have hj : j.val ≠ c := fun h => hjc (Fin.ext h)
    simp [basisVec, hj]
  rw [hsum, s3Swap_entry hab ha3 hb3]
  have hc1 : basisVec D c ⟨c, hc⟩ = 1 := by simp [basisVec]
  rw [hc1, mul_one]
  have hiff : (i = ⟨c, hc⟩) ↔ i.val = c := by simp [Fin.ext_iff]
  by_cases hca : c = a
  · subst hca
    by_cases hic : i.val = c
    · simp [basisVec, hic, hab]
    · by_cases hib : i.val = b
      · simp [basisVec, hib, hab.symm]
      · simp [basisVec, hic, hib, ha3, hiff]
  · by_cases hcb : c = b
    · subst hcb
      by_cases hia : i.val = a
      · simp [basisVec, hia, hca]
      · by_cases hic : i.val = c
        · simp [basisVec, hic, hca]
        · simp [basisVec, hia, hic, hca, hb3, hiff]
    · by_cases hia : i.val = a
      · simp [basisVec, hia, hca, Ne.symm hca, hcb]
      · by_cases hib : i.val = b
        · simp [basisVec, hib, hca, hcb, Ne.symm hcb]
        · by_cases hi3 : i.val = 3
          · simp [basisVec, hi3, hca, hcb, hc3, hc3.symm]
          · simp [basisVec, hia, hib, hi3, hca, hcb, hiff]

private lemma s3_braid_12_23_12 {D : ℕ} (hD : 4 ≤ D) :
    s3Swap D 0 1 * s3Swap D 1 2 * s3Swap D 0 1 = s3Swap D 0 2 ∧
    s3Swap D 1 2 * s3Swap D 0 1 * s3Swap D 1 2 = s3Swap D 0 2 := by
  have h0 : 0 < D := by omega
  have h1 : 1 < D := by omega
  have h2 : 2 < D := by omega
  have h3 : 3 < D := by omega
  have hrow : ∀ (M N : Matrix (Fin D) (Fin D) ℝ),
      (∀ k : Fin D, M *ᵥ basisVec D k.val = N *ᵥ basisVec D k.val) → M = N := by
    intro M N h
    ext i j
    have hj := congrFun (h j) i
    have hsimp : ∀ A : Matrix (Fin D) (Fin D) ℝ, (A *ᵥ basisVec D j.val) i = A i j := by
      intro A
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp [basisVec]
      · intro k _ hkj
        have hkv : k.val ≠ j.val := fun hv => hkj (Fin.ext hv)
        simp [basisVec, hkv]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    simpa [hsimp] using hj
  have hswap_e3 : ∀ a b : ℕ, a < 3 → b < 3 → a ≠ b →
      s3Swap D a b *ᵥ basisVec D 3 = -basisVec D 3 := by
    intro a b ha hb hab
    have horth := diffUnitVec_orthonormal (show a < D by omega) (show b < D by omega) h3
      hab (by omega) (by omega)
    exact (rodriguesPlane_pi_props horth.1 horth.2.1 horth.2.2).2.2.1
  have hswap_ge4 : ∀ a b c : ℕ, a < 3 → b < 3 → a ≠ b → 4 ≤ c → c < D →
      s3Swap D a b *ᵥ basisVec D c = basisVec D c := by
    intro a b c ha hb hab hc4 hcD
    have h := s3Swap_mulVec_basis hcD hab (by omega) (by omega) (by omega)
    simpa [show c ≠ a by omega, show c ≠ b by omega] using h
  refine ⟨hrow _ _ fun k => ?_, hrow _ _ fun k => ?_⟩
  · by_cases hk0 : k.val = 0
    · rw [hk0]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]; simp only [↓reduceIte]
      rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]; simp only [↓reduceIte]
      rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
      rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
      simp
    · by_cases hk1 : k.val = 1
      · rw [hk1]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
        simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
        rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
        rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
        simp
      · by_cases hk2 : k.val = 2
        · rw [hk2]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
          simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
          simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
          rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
          simp
        · by_cases hk3 : k.val = 3
          · rw [hk3]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            rw [hswap_e3 0 1 (by omega) (by omega) (by omega), Matrix.mulVec_neg,
              hswap_e3 1 2 (by omega) (by omega) (by omega), neg_neg,
              hswap_e3 0 1 (by omega) (by omega) (by omega),
              hswap_e3 0 2 (by omega) (by omega) (by omega)]
          · have hk4 : 4 ≤ k.val := by omega
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            rw [hswap_ge4 0 1 k.val (by omega) (by omega) (by omega) hk4 k.isLt,
              hswap_ge4 1 2 k.val (by omega) (by omega) (by omega) hk4 k.isLt,
              hswap_ge4 0 1 k.val (by omega) (by omega) (by omega) hk4 k.isLt,
              hswap_ge4 0 2 k.val (by omega) (by omega) (by omega) hk4 k.isLt]
  · by_cases hk0 : k.val = 0
    · rw [hk0]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
      simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]; simp only [↓reduceIte]
      rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
      rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
      simp
    · by_cases hk1 : k.val = 1
      · rw [hk1]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]; simp only [↓reduceIte]
        rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
        simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
        rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
        simp
      · by_cases hk2 : k.val = 2
        · rw [hk2]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
          simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
          rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
          rw [s3Swap_mulVec_basis h2 (by omega) (by omega) (by omega) (by omega)]
          simp
        · by_cases hk3 : k.val = 3
          · rw [hk3]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            rw [hswap_e3 1 2 (by omega) (by omega) (by omega), Matrix.mulVec_neg,
              hswap_e3 0 1 (by omega) (by omega) (by omega), neg_neg,
              hswap_e3 1 2 (by omega) (by omega) (by omega),
              hswap_e3 0 2 (by omega) (by omega) (by omega)]
          · have hk4 : 4 ≤ k.val := by omega
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            rw [hswap_ge4 1 2 k.val (by omega) (by omega) (by omega) hk4 k.isLt,
              hswap_ge4 0 1 k.val (by omega) (by omega) (by omega) hk4 k.isLt,
              hswap_ge4 1 2 k.val (by omega) (by omega) (by omega) hk4 k.isLt,
              hswap_ge4 0 2 k.val (by omega) (by omega) (by omega) hk4 k.isLt]

/-- **Theorem 2 (Module 24, Part 2):** For any orthonormal pair `u, v : Fin D → ℝ`
    (`dotVec u u = 1`, `dotVec v v = 1`, `dotVec u v = 0`), proves the Rodrigues one-parameter
    `SO(D)` subgroup laws (`det = 1` for all `θ`) and `π`-involution; constructs three `SO(D)`
    involutions satisfying the `S₃` Coxeter relations with non-abelian action for all `4 ≤ D`
    (swapping two of `{e₀, e₁, e₂}` and flipping `e₃ ↦ -e₃`); and proves the commuting-matrix
    linear-action & single-matrix cyclic commutativity identities. -/
theorem so_rodrigues_involution_and_S3_nonabelian_separation :
    (∀ {D : ℕ} (u v : Fin D → ℝ), dotVec u u = 1 → dotVec v v = 1 → dotVec u v = 0 →
      rodriguesPlane u v 0 = 1 ∧
      (∀ θ₁ θ₂ : ℝ, rodriguesPlane u v (θ₁ + θ₂) = rodriguesPlane u v θ₁ * rodriguesPlane u v θ₂) ∧
      (∀ θ : ℝ, IsOrthogonal (rodriguesPlane u v θ)) ∧
      (∀ θ : ℝ, Matrix.det (rodriguesPlane u v θ) = 1) ∧
      rodriguesPlane u v Real.pi * rodriguesPlane u v Real.pi = 1 ∧
      rodriguesPlane u v Real.pi *ᵥ u = -u ∧
      rodriguesPlane u v Real.pi *ᵥ v = -v ∧
      (∀ w : Fin D → ℝ, dotVec u w = 0 → dotVec v w = 0 →
        rodriguesPlane u v Real.pi *ᵥ w = w)) ∧
    (∀ {D : ℕ}, 4 ≤ D →
      IsOrthogonal (s3Swap D 0 1) ∧ Matrix.det (s3Swap D 0 1) = 1 ∧ s3Swap D 0 1 * s3Swap D 0 1 = 1 ∧
      IsOrthogonal (s3Swap D 1 2) ∧ Matrix.det (s3Swap D 1 2) = 1 ∧ s3Swap D 1 2 * s3Swap D 1 2 = 1 ∧
      IsOrthogonal (s3Swap D 0 2) ∧ Matrix.det (s3Swap D 0 2) = 1 ∧ s3Swap D 0 2 * s3Swap D 0 2 = 1 ∧
      s3Swap D 0 1 * s3Swap D 1 2 * s3Swap D 0 1 = s3Swap D 0 2 ∧
      s3Swap D 1 2 * s3Swap D 0 1 * s3Swap D 1 2 = s3Swap D 0 2 ∧
      (s3Swap D 1 2 * s3Swap D 0 1) *ᵥ basisVec D 0 = basisVec D 2 ∧
      (s3Swap D 0 1 * s3Swap D 1 2) *ᵥ basisVec D 0 = basisVec D 1 ∧
      (s3Swap D 1 2 * s3Swap D 0 1) *ᵥ basisVec D 0 ≠
        (s3Swap D 0 1 * s3Swap D 1 2) *ᵥ basisVec D 0) ∧
    (∀ {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ),
      (A * B = B * A → (A * B) *ᵥ z₀ = (B * A) *ᵥ z₀) ∧
      ((A * B) *ᵥ z₀ ≠ (B * A) *ᵥ z₀ → A * B ≠ B * A)) ∧
    (∀ {D : ℕ} (R : Matrix (Fin D) (Fin D) ℝ) (a b : ℕ),
      R ^ a * R ^ b = R ^ b * R ^ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D u v huu hvv huv
    have hpi := rodriguesPlane_pi_props huu hvv huv
    exact ⟨rodriguesPlane_zero u v, fun θ₁ θ₂ => rodriguesPlane_add huu hvv huv θ₁ θ₂,
           fun θ => rodriguesPlane_isOrthogonal huu hvv huv θ,
           fun θ => rodriguesPlane_det huu hvv huv θ,
           hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2⟩
  · intro D hD
    have h0 : 0 < D := by omega
    have h1 : 1 < D := by omega
    have h2 : 2 < D := by omega
    have h3 : 3 < D := by omega
    have ho01 := diffUnitVec_orthonormal h0 h1 h3 (by omega) (by omega) (by omega)
    have ho12 := diffUnitVec_orthonormal h1 h2 h3 (by omega) (by omega) (by omega)
    have ho02 := diffUnitVec_orthonormal h0 h2 h3 (by omega) (by omega) (by omega)
    have hbraid := s3_braid_12_23_12 hD
    have hact1 : (s3Swap D 1 2 * s3Swap D 0 1) *ᵥ basisVec D 0 = basisVec D 2 := by
      rw [← Matrix.mulVec_mulVec,
        s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
      simp only [↓reduceIte]
      rw [s3Swap_mulVec_basis h1 (by omega) (by omega) (by omega) (by omega)]
      simp
    have hact2 : (s3Swap D 0 1 * s3Swap D 1 2) *ᵥ basisVec D 0 = basisVec D 1 := by
      rw [← Matrix.mulVec_mulVec,
        s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
      simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rw [s3Swap_mulVec_basis h0 (by omega) (by omega) (by omega) (by omega)]
      simp
    have hne : (s3Swap D 1 2 * s3Swap D 0 1) *ᵥ basisVec D 0 ≠
        (s3Swap D 0 1 * s3Swap D 1 2) *ᵥ basisVec D 0 := by
      rw [hact1, hact2]
      intro h
      have hc := congrFun h ⟨2, h2⟩
      simp [basisVec] at hc
    exact ⟨rodriguesPlane_isOrthogonal ho01.1 ho01.2.1 ho01.2.2 Real.pi,
           rodriguesPlane_det ho01.1 ho01.2.1 ho01.2.2 Real.pi,
           (rodriguesPlane_pi_props ho01.1 ho01.2.1 ho01.2.2).1,
           rodriguesPlane_isOrthogonal ho12.1 ho12.2.1 ho12.2.2 Real.pi,
           rodriguesPlane_det ho12.1 ho12.2.1 ho12.2.2 Real.pi,
           (rodriguesPlane_pi_props ho12.1 ho12.2.1 ho12.2.2).1,
           rodriguesPlane_isOrthogonal ho02.1 ho02.2.1 ho02.2.2 Real.pi,
           rodriguesPlane_det ho02.1 ho02.2.1 ho02.2.2 Real.pi,
           (rodriguesPlane_pi_props ho02.1 ho02.2.1 ho02.2.2).1,
           hbraid.1, hbraid.2, hact1, hact2, hne⟩
  · intro D A B z₀
    exact ⟨fun hcomm => by rw [hcomm], fun hne hcomm => hne (by rw [hcomm])⟩
  · intro D R a b
    rw [← pow_add, add_comm, pow_add]

end RodriguesAndS3

/-! ## Part 3: Global Symplectic Companion `J u` on `S^{2m-1}` & Cartan Torus `SO(2)^m` Closure -/

section SymplecticAndCartan

/-- Cyclic coordinate roll `(rollVec u) i = u ((i + 1) % D)` on `Fin D → ℝ`; used in Theorem 5 to
    show that a roll-based orthogonal companion collapses onto `u` at constant fixed points
    (`rollVec u = u`), whereas `sympJ u` remains strictly orthogonal with equal norm everywhere. -/
def rollVec {D : ℕ} (u : Fin D → ℝ) : Fin D → ℝ :=
  fun i => if h : 0 < D then u ⟨(i.val + 1) % D, Nat.mod_lt _ h⟩ else 0

/-- Global singularity-free symplectic skew-pair `J u` on `ℝ^{2m}`:
    maps `(u_{2k}, u_{2k+1}) ↦ (-u_{2k+1}, u_{2k})`. -/
def sympJ {m : ℕ} (u : Fin (2 * m) → ℝ) : Fin (2 * m) → ℝ :=
  fun i =>
    if h : i.val % 2 = 0 then -u ⟨i.val + 1, by omega⟩
    else u ⟨i.val - 1, by omega⟩

/-- Canonical pairing equivalence `Fin m × Fin 2 ≃ Fin (2 * m)` mapping `(k, b) ↦ 2k + b`. -/
private def pairEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨k, b⟩
    ext <;> dsimp <;> omega
  right_inv i := by
    ext; dsimp; omega

private lemma sympJ_laws {m : ℕ} (u : Fin (2 * m) → ℝ) :
    dotVec u (sympJ u) = 0 ∧
    dotVec (sympJ u) (sympJ u) = dotVec u u ∧
    sympJ (sympJ u) = -u := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotVec]
    rw [← Fintype.sum_equiv (pairEquiv m) _ (fun i => u i * sympJ u i) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : (pairEquiv m (k, 0)).val = 2 * k.val := by simp [pairEquiv]
    have h1 : (pairEquiv m (k, 1)).val = 2 * k.val + 1 := by simp [pairEquiv]
    have he0 : (pairEquiv m (k, 0)).val % 2 = 0 := by omega
    have he1 : ¬ ((pairEquiv m (k, 1)).val % 2 = 0) := by omega
    simp only [sympJ, he0, he1, ↓reduceDIte]
    have hidx0 : (⟨(pairEquiv m (k, 0)).val + 1, by omega⟩ : Fin (2 * m)) = pairEquiv m (k, 1) := by
      ext; simp [pairEquiv]
    have hidx1 : (⟨(pairEquiv m (k, 1)).val - 1, by omega⟩ : Fin (2 * m)) = pairEquiv m (k, 0) := by
      ext; simp [pairEquiv]
    rw [hidx0, hidx1]
    ring
  · simp only [dotVec]
    rw [← Fintype.sum_equiv (pairEquiv m) _ (fun i => sympJ u i * sympJ u i) (fun _ => rfl)]
    rw [← Fintype.sum_equiv (pairEquiv m) _ (fun i => u i * u i) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (pairEquiv m (k, 0)).val = 2 * k.val := by simp [pairEquiv]
    have h1 : (pairEquiv m (k, 1)).val = 2 * k.val + 1 := by simp [pairEquiv]
    have he0 : (pairEquiv m (k, 0)).val % 2 = 0 := by omega
    have he1 : ¬ ((pairEquiv m (k, 1)).val % 2 = 0) := by omega
    simp only [sympJ, he0, he1, ↓reduceDIte]
    have hidx0 : (⟨(pairEquiv m (k, 0)).val + 1, by omega⟩ : Fin (2 * m)) = pairEquiv m (k, 1) := by
      ext; simp [pairEquiv]
    have hidx1 : (⟨(pairEquiv m (k, 1)).val - 1, by omega⟩ : Fin (2 * m)) = pairEquiv m (k, 0) := by
      ext; simp [pairEquiv]
    rw [hidx0, hidx1]
    ring
  · ext i
    simp only [Pi.neg_apply, sympJ]
    by_cases h : i.val % 2 = 0
    · have h1 : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp only [h, h1, ↓reduceDIte]
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * m)) = i := by ext; simp
      rw [heq]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * m)) = i := by ext; dsimp; omega
      rw [heq]

/-- Block-diagonal standard Cartan torus matrix in `SO(2)^m ⊂ SO(2m)` with angles `φ : Fin m → ℝ`. -/
def cartanTorus (m : ℕ) (φ : Fin m → ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j =>
    if h : i.val / 2 = j.val / 2 then
      rot2 (φ ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
    else 0

private lemma cartanTorus_zero (m : ℕ) : cartanTorus m 0 = 1 := by
  ext i j
  simp only [cartanTorus, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply]
  by_cases h : i.val / 2 = j.val / 2
  · simp only [h, ↓reduceDIte, rot2, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero]
    have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · have heq : i = j := Fin.ext (by omega)
      subst heq; simp [hi0]
    · have hne : i ≠ j := fun heq => by rw [heq] at hi0; omega
      simp [hi0, hj1, hne]
    · have hne : i ≠ j := fun heq => by rw [heq] at hi1; omega
      simp [hi1, hj0, hne]
    · have heq : i = j := Fin.ext (by omega)
      subst heq; simp [hi1]
  · have hne : i ≠ j := fun heq => h (by rw [heq])
    simp [h, hne]

private lemma rot2_add (a b : ℝ) : rot2 (a + b) = rot2 a * rot2 b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Real.cos_add, Real.sin_add] <;> ring

private lemma rot2_transpose (a : ℝ) : (rot2 a)ᵀ = rot2 (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2, Real.cos_neg, Real.sin_neg]

private lemma cartanTorus_add (m : ℕ) (φ ψ : Fin m → ℝ) :
    cartanTorus m (φ + ψ) = cartanTorus m φ * cartanTorus m ψ := by
  ext i j
  rw [Matrix.mul_apply]
  rw [← Fintype.sum_equiv (pairEquiv m) _ (fun k => cartanTorus m φ i k * cartanTorus m ψ k j) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  set bi : Fin m := ⟨i.val / 2, by omega⟩
  have hsum : ∑ p : Fin m, ∑ b : Fin 2,
      cartanTorus m φ i (pairEquiv m (p, b)) * cartanTorus m ψ (pairEquiv m (p, b)) j =
      ∑ b : Fin 2, cartanTorus m φ i (pairEquiv m (bi, b)) *
        cartanTorus m ψ (pairEquiv m (bi, b)) j := by
    refine Finset.sum_eq_single bi ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro p _ hp
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : i.val / 2 ≠ (pairEquiv m (p, b)).val / 2 := by
      have hpv : (pairEquiv m (p, b)).val / 2 = p.val := by simp [pairEquiv]; omega
      rw [hpv]
      intro h
      exact hp (Fin.ext h.symm)
    simp [cartanTorus, hne]
  rw [hsum]
  by_cases h : i.val / 2 = j.val / 2
  · simp only [cartanTorus, Matrix.of_apply, Pi.add_apply]
    rw [dif_pos h]
    have hinner : ∑ b : Fin 2,
        (if h1 : i.val / 2 = (pairEquiv m (bi, b)).val / 2 then
          rot2 (φ ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩ ⟨(pairEquiv m (bi, b)).val % 2, by omega⟩
        else 0) *
        (if h2 : (pairEquiv m (bi, b)).val / 2 = j.val / 2 then
          rot2 (ψ ⟨(pairEquiv m (bi, b)).val / 2, by omega⟩) ⟨(pairEquiv m (bi, b)).val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
        else 0) =
        ∑ b : Fin 2, rot2 (φ bi) ⟨i.val % 2, by omega⟩ b * rot2 (ψ bi) b ⟨j.val % 2, by omega⟩ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hd : (pairEquiv m (bi, b)).val / 2 = i.val / 2 := by simp [pairEquiv, bi]; omega
      have hm : (pairEquiv m (bi, b)).val % 2 = b.val := by simp [pairEquiv, bi]; omega
      have h1 : i.val / 2 = (pairEquiv m (bi, b)).val / 2 := hd.symm
      have h2 : (pairEquiv m (bi, b)).val / 2 = j.val / 2 := by omega
      rw [dif_pos h1, dif_pos h2]
      have hbi : (⟨(pairEquiv m (bi, b)).val / 2, by omega⟩ : Fin m) = bi := Fin.ext hd
      have hbm : (⟨(pairEquiv m (bi, b)).val % 2, by omega⟩ : Fin 2) = b := Fin.ext hm
      rw [hbi, hbm]
    rw [hinner]
    have hmul := congrFun (congrFun (rot2_add (φ bi) (ψ bi)) ⟨i.val % 2, by omega⟩) ⟨j.val % 2, by omega⟩
    simpa [Matrix.mul_apply, bi] using hmul
  · simp only [cartanTorus, Matrix.of_apply]
    rw [dif_neg h]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have h2 : (pairEquiv m (bi, b)).val / 2 ≠ j.val / 2 := by
      have hd : (pairEquiv m (bi, b)).val / 2 = i.val / 2 := by simp [pairEquiv, bi]; omega
      omega
    rw [dif_neg h2, mul_zero]

private lemma cartanTorus_transpose (m : ℕ) (φ : Fin m → ℝ) :
    (cartanTorus m φ)ᵀ = cartanTorus m (-φ) := by
  ext i j
  simp only [Matrix.transpose_apply, cartanTorus, Matrix.of_apply, Pi.neg_apply]
  by_cases h : j.val / 2 = i.val / 2
  · have h' : i.val / 2 = j.val / 2 := h.symm
    rw [dif_pos h, dif_pos h']
    have hidx : (⟨j.val / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ := Fin.ext h
    rw [hidx]
    have ht := congrFun (congrFun (rot2_transpose (φ ⟨i.val / 2, by omega⟩)) ⟨i.val % 2, by omega⟩)
      ⟨j.val % 2, by omega⟩
    simpa [Matrix.transpose_apply] using ht
  · have h' : ¬ (i.val / 2 = j.val / 2) := fun hh => h hh.symm
    rw [dif_neg h, dif_neg h']

private lemma cartanTorus_isOrthogonal (m : ℕ) (φ : Fin m → ℝ) :
    IsOrthogonal (cartanTorus m φ) := by
  rw [isOrthogonal_iff_transpose_mul_self, cartanTorus_transpose, ← cartanTorus_add,
    neg_add_cancel, cartanTorus_zero]

/-- Explicit head-block split equivalence `Fin (2 * (m + 1)) ≃ Fin 2 ⊕ Fin (2 * m)`. -/
private def splitTwoEquiv (m : ℕ) : Fin (2 * (m + 1)) ≃ Fin 2 ⊕ Fin (2 * m) where
  toFun i :=
    if h : i.val < 2 then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - 2, by omega⟩
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨2 + j.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < 2
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
  right_inv x := by
    cases x with
    | inl i =>
      have hi : i.val < 2 := i.isLt
      simp [hi]
    | inr j =>
      have hj : ¬ (2 + j.val < 2) := by omega
      simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma cartanTorus_det : ∀ (m : ℕ) (φ : Fin m → ℝ), Matrix.det (cartanTorus m φ) = 1
  | 0, φ => by
      have h : cartanTorus 0 φ = 1 := by ext i; exact Fin.elim0 i
      rw [h, Matrix.det_one]
  | m + 1, φ => by
      let e := splitTwoEquiv m
      let φTail : Fin m → ℝ := fun k => φ k.succ
      have hre : Matrix.reindex e e (cartanTorus (m + 1) φ) =
          Matrix.fromBlocks (rot2 (φ 0)) 0 0 (cartanTorus m φTail) := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
              e, splitTwoEquiv, Equiv.coe_fn_symm_mk, cartanTorus, Matrix.of_apply]
            have ha : a.val / 2 = 0 := by omega
            have hdiv : a.val / 2 = b.val / 2 := by omega
            rw [dif_pos hdiv]
            have h0 : (⟨a.val / 2, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext ha
            have ha' : (⟨a.val % 2, by omega⟩ : Fin 2) = a := Fin.ext (by dsimp; have := a.isLt; omega)
            have hb' : (⟨b.val % 2, by omega⟩ : Fin 2) = b := Fin.ext (by dsimp; have := b.isLt; omega)
            rw [h0, ha', hb']
          | inr b =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply, e, splitTwoEquiv, Equiv.coe_fn_symm_mk, cartanTorus, Matrix.of_apply]
            have hne : a.val / 2 ≠ (2 + b.val) / 2 := by omega
            rw [dif_neg hne]
        | inr a =>
          cases y with
          | inl b =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply, e, splitTwoEquiv, Equiv.coe_fn_symm_mk, cartanTorus, Matrix.of_apply]
            have hne : (2 + a.val) / 2 ≠ b.val / 2 := by omega
            rw [dif_neg hne]
          | inr b =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
              e, splitTwoEquiv, Equiv.coe_fn_symm_mk, cartanTorus, Matrix.of_apply, φTail]
            by_cases h : a.val / 2 = b.val / 2
            · have h' : (2 + a.val) / 2 = (2 + b.val) / 2 := by omega
              rw [dif_pos h', dif_pos h]
              have hidx : (⟨(2 + a.val) / 2, by omega⟩ : Fin (m + 1)) =
                  (⟨a.val / 2, by omega⟩ : Fin m).succ := by ext; simp
              have ha' : (⟨(2 + a.val) % 2, by omega⟩ : Fin 2) = ⟨a.val % 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb' : (⟨(2 + b.val) % 2, by omega⟩ : Fin 2) = ⟨b.val % 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx, ha', hb']
            · have h' : ¬ ((2 + a.val) / 2 = (2 + b.val) / 2) := by omega
              rw [dif_neg h', dif_neg h]
      have hdet := Matrix.det_reindex_self e (cartanTorus (m + 1) φ)
      rw [← hdet, hre, Matrix.det_fromBlocks_zero₂₁, rot2_det, cartanTorus_det m φTail, mul_one]

/-- **Theorem 3 (Module 24, Part 3):** Singularity-free symplectic companion `J u` on `S^{2m-1}`
    and standard Abelian `SO(2)^m` Cartan torus closure (`IsOrthogonal`, `det = 1`, commuting). -/
theorem symplectic_skew_orthogonal_and_cartan_torus_closure_law :
    (∀ {m : ℕ} (u : Fin (2 * m) → ℝ),
      dotVec u (sympJ u) = 0 ∧
      dotVec (sympJ u) (sympJ u) = dotVec u u ∧
      sympJ (sympJ u) = -u) ∧
    (∀ (m : ℕ) (φ ψ : Fin m → ℝ),
      cartanTorus m 0 = 1 ∧
      cartanTorus m (φ + ψ) = cartanTorus m φ * cartanTorus m ψ ∧
      cartanTorus m φ * cartanTorus m ψ = cartanTorus m ψ * cartanTorus m φ ∧
      IsOrthogonal (cartanTorus m φ) ∧
      Matrix.det (cartanTorus m φ) = 1) := by
  refine ⟨fun u => sympJ_laws u, ?_⟩
  intro m φ ψ
  refine ⟨cartanTorus_zero m, cartanTorus_add m φ ψ, ?_,
          cartanTorus_isOrthogonal m φ, cartanTorus_det m φ⟩
  rw [← cartanTorus_add, add_comm, cartanTorus_add]

end SymplecticAndCartan

/-! ## Part 4: Two-Tier Softmax Channel-Competition Shadowing & Exact Ceiling Cold-Block Parity -/

section ChannelCompetitionAndColdCount

/-- Softmax weight on the unfolded channel (`U`) vs. coarse folded channel (`F`). -/
def twoChannelWeightU (s_F s_U : ℝ) : ℝ :=
  Real.exp s_U / (Real.exp s_F + Real.exp s_U)

/-- Two-tier convex readout `y = (1 - w_U) * v_F + w_U * v_U`. -/
def twoChannelOut (s_F s_U v_F v_U : ℝ) : ℝ :=
  (1 - twoChannelWeightU s_F s_U) * v_F + twoChannelWeightU s_F s_U * v_U

/-- Quadratic supervision loss `(1/2) * (y - yStar)^2` for two-tier channel competition analysis. -/
def twoChannelLoss (s_F s_U v_F v_U yStar : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (twoChannelOut s_F s_U v_F v_U - yStar) ^ 2

/-- Ceiling cold-block count `max(0, ⌈Tl / B⌉ - W_blks)` (with ℕ-truncated subtraction), matching
    `bHot B W_blks (Tl - 1)` for all `0 < B` and `0 < Tl`, and guaranteeing `(b + 1) * B ≤ Tl` for
    all `b < nColdCeil B W_blks Tl` when additionally `1 ≤ W_blks`. -/
def nColdCeil (B W_blks Tl : ℕ) : ℕ :=
  ((Tl + B - 1) / B) - W_blks

private lemma twoChannelWeightU_bounds (s_F s_U : ℝ) :
    0 < twoChannelWeightU s_F s_U ∧ twoChannelWeightU s_F s_U < 1 := by
  have hF : 0 < Real.exp s_F := Real.exp_pos s_F
  have hU : 0 < Real.exp s_U := Real.exp_pos s_U
  have hden : 0 < Real.exp s_F + Real.exp s_U := by linarith
  refine ⟨div_pos hU hden, ?_⟩
  rw [twoChannelWeightU, div_lt_one hden]
  linarith

private lemma hasDerivAt_twoChannelWeightU_sU (s_F s_U : ℝ) :
    HasDerivAt (fun s => twoChannelWeightU s_F s)
      (twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U)) s_U := by
  have hden : Real.exp s_F + Real.exp s_U ≠ 0 := ne_of_gt (by positivity)
  have hnum : HasDerivAt (fun s => Real.exp s) (Real.exp s_U) s_U := Real.hasDerivAt_exp s_U
  have hbot : HasDerivAt (fun s => Real.exp s_F + Real.exp s) (0 + Real.exp s_U) s_U :=
    (hasDerivAt_const s_U (Real.exp s_F)).add (Real.hasDerivAt_exp s_U)
  have hq := hnum.div hbot hden
  convert hq using 1
  simp only [twoChannelWeightU]
  field_simp [hden]
  ring

private lemma hasDerivAt_twoChannelWeightU_sF (s_F s_U : ℝ) :
    HasDerivAt (fun s => twoChannelWeightU s s_U)
      (-(twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U))) s_F := by
  have hden : Real.exp s_F + Real.exp s_U ≠ 0 := ne_of_gt (by positivity)
  have hnum : HasDerivAt (fun _ : ℝ => Real.exp s_U) 0 s_F := hasDerivAt_const s_F (Real.exp s_U)
  have hbot : HasDerivAt (fun s => Real.exp s + Real.exp s_U) (Real.exp s_F + 0) s_F :=
    (Real.hasDerivAt_exp s_F).add (hasDerivAt_const s_F (Real.exp s_U))
  have hq := hnum.div hbot hden
  convert hq using 1
  simp only [twoChannelWeightU]
  field_simp [hden]
  ring

private lemma deriv_twoChannelLoss_sU (s_F s_U v_F v_U yStar : ℝ) :
    deriv (fun s => twoChannelLoss s_F s v_F v_U yStar) s_U =
      (twoChannelOut s_F s_U v_F v_U - yStar) *
      twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U) * (v_U - v_F) := by
  have hw := hasDerivAt_twoChannelWeightU_sU s_F s_U
  have hout : HasDerivAt (fun s => twoChannelOut s_F s v_F v_U - yStar)
      (twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U) * (v_U - v_F)) s_U := by
    have h1 : (fun s => twoChannelOut s_F s v_F v_U - yStar) =
        fun s => (v_F - yStar) + (v_U - v_F) * twoChannelWeightU s_F s := by
      ext s; simp only [twoChannelOut]; ring
    rw [h1]
    have hd := (hasDerivAt_const s_U (v_F - yStar)).add (hw.const_mul (v_U - v_F))
    convert hd using 1; ring
  have hsq : HasDerivAt (fun s => (twoChannelOut s_F s v_F v_U - yStar) ^ 2)
      ((2 : ℕ) * (twoChannelOut s_F s_U v_F v_U - yStar) ^ (2 - 1) *
        (twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U) * (v_U - v_F))) s_U :=
    hout.pow 2
  have hloss := hsq.const_mul (1 / 2 : ℝ)
  have heq : (fun s => twoChannelLoss s_F s v_F v_U yStar) =
      fun s => (1 / 2 : ℝ) * (twoChannelOut s_F s v_F v_U - yStar) ^ 2 := rfl
  rw [heq, hloss.deriv]
  norm_num
  ring

private lemma deriv_twoChannelLoss_sF (s_F s_U v_F v_U yStar : ℝ) :
    deriv (fun s => twoChannelLoss s s_U v_F v_U yStar) s_F =
      -((twoChannelOut s_F s_U v_F v_U - yStar) *
        twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U) * (v_U - v_F)) := by
  have hw := hasDerivAt_twoChannelWeightU_sF s_F s_U
  have hout : HasDerivAt (fun s => twoChannelOut s s_U v_F v_U - yStar)
      (-(twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U) * (v_U - v_F))) s_F := by
    have h1 : (fun s => twoChannelOut s s_U v_F v_U - yStar) =
        fun s => (v_F - yStar) + (v_U - v_F) * twoChannelWeightU s s_U := by
      ext s; simp only [twoChannelOut]; ring
    rw [h1]
    have hd := (hasDerivAt_const s_F (v_F - yStar)).add (hw.const_mul (v_U - v_F))
    convert hd using 1; ring
  have hsq : HasDerivAt (fun s => (twoChannelOut s s_U v_F v_U - yStar) ^ 2)
      ((2 : ℕ) * (twoChannelOut s_F s_U v_F v_U - yStar) ^ (2 - 1) *
        (-(twoChannelWeightU s_F s_U * (1 - twoChannelWeightU s_F s_U) * (v_U - v_F)))) s_F :=
    hout.pow 2
  have hloss := hsq.const_mul (1 / 2 : ℝ)
  have heq : (fun s => twoChannelLoss s s_U v_F v_U yStar) =
      fun s => (1 / 2 : ℝ) * (twoChannelOut s s_U v_F v_U - yStar) ^ 2 := rfl
  rw [heq, hloss.deriv]
  norm_num
  ring

private lemma nColdCeil_eq_bHot (B W_blks Tl : ℕ) (hB : 0 < B) (hTl : 0 < Tl) :
    nColdCeil B W_blks Tl = bHot B W_blks (Tl - 1) := by
  simp only [nColdCeil, bHot]
  have hdiv : (Tl + B - 1) / B = (Tl - 1) / B + 1 := by
    have h1 : Tl + B - 1 = (Tl - 1) + B := by omega
    rw [h1, Nat.add_div_right _ hB]
  omega

private lemma nColdCeil_no_padding (B W_blks Tl b : ℕ)
    (hB : 0 < B) (hW : 1 ≤ W_blks) (hTl : 0 < Tl) (hb : b < nColdCeil B W_blks Tl) :
    (b + 1) * B ≤ Tl := by
  have hdiv : (Tl + B - 1) / B = (Tl - 1) / B + 1 := by
    have h1 : Tl + B - 1 = (Tl - 1) + B := by omega
    rw [h1, Nat.add_div_right _ hB]
  have hb' : b + W_blks < (Tl - 1) / B + 1 := by
    simp only [nColdCeil, hdiv] at hb
    omega
  have hb1 : b + 1 ≤ (Tl - 1) / B := by omega
  have hmul : (b + 1) * B ≤ ((Tl - 1) / B) * B := Nat.mul_le_mul_right B hb1
  have hle : ((Tl - 1) / B) * B ≤ Tl - 1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (Tl - 1) B
  omega

/-- **Theorem 4 (Module 24, Part 4):** Two-tier softmax gradient-shadowing & unfolding-starvation
    duality, plus exact ceiling cold-block count `max(0, ⌈Tl / B⌉ - W_blks) = bHot B W_blks (Tl - 1)`
    with zero padding contamination `(b + 1) * B ≤ Tl` for all `0 < B`, `1 ≤ W_blks`, `0 < Tl`. -/
theorem twoTier_shortcut_shadowing_and_cold_index_parity_law :
    (∀ s_F s_U v_F v_U yStar : ℝ,
      let w := twoChannelWeightU s_F s_U
      0 < w ∧ w < 1 ∧
      deriv (fun s => twoChannelLoss s_F s v_F v_U yStar) s_U =
        (twoChannelOut s_F s_U v_F v_U - yStar) * w * (1 - w) * (v_U - v_F) ∧
      deriv (fun s => twoChannelLoss s s_U v_F v_U yStar) s_F =
        -((twoChannelOut s_F s_U v_F v_U - yStar) * w * (1 - w) * (v_U - v_F))) ∧
    (∀ s_F s_U v_U yStar : ℝ,
      let w := twoChannelWeightU s_F s_U
      deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U =
        w ^ 2 * (1 - w) * (v_U - yStar) ^ 2 ∧
      0 ≤ deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U ∧
      (v_U ≠ yStar → 0 < deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U) ∧
      |deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U| ≤
        w ^ 2 * (v_U - yStar) ^ 2) ∧
    (∀ s_F s_U v_F yStar δ : ℝ,
      let w := twoChannelWeightU s_F s_U
      1 - w ≤ δ → 0 ≤ δ →
      deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F =
        (1 - w) ^ 2 * w * (v_F - yStar) ^ 2 ∧
      0 ≤ deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F ∧
      (v_F ≠ yStar → 0 < deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F) ∧
      |deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F| ≤
        δ ^ 2 * (v_F - yStar) ^ 2) ∧
    (∀ B W_blks Tl : ℕ, 0 < B → 1 ≤ W_blks → 0 < Tl →
      nColdCeil B W_blks Tl = bHot B W_blks (Tl - 1) ∧
      (∀ b < nColdCeil B W_blks Tl, (b + 1) * B ≤ Tl)) ∧
    (nColdCeil 16 4 255 = 12 ∧ 255 / 16 - 4 = 11) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro s_F s_U v_F v_U yStar
    have hb := twoChannelWeightU_bounds s_F s_U
    exact ⟨hb.1, hb.2, deriv_twoChannelLoss_sU s_F s_U v_F v_U yStar,
           deriv_twoChannelLoss_sF s_F s_U v_F v_U yStar⟩
  · intro s_F s_U v_U yStar
    have hb := twoChannelWeightU_bounds s_F s_U
    set w := twoChannelWeightU s_F s_U
    have hderiv : deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U =
        w ^ 2 * (1 - w) * (v_U - yStar) ^ 2 := by
      rw [deriv_twoChannelLoss_sU]
      simp only [twoChannelOut]
      change ((1 - w) * yStar + w * v_U - yStar) * w * (1 - w) * (v_U - yStar) = _
      ring
    have hnn : 0 ≤ deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U := by
      rw [hderiv]
      have _ : 0 ≤ 1 - w := by linarith [hb.2]
      positivity
    have hpos : v_U ≠ yStar → 0 < deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U := by
      intro hne
      rw [hderiv]
      have _ : 0 < w := hb.1
      have _ : 0 < 1 - w := by linarith [hb.2]
      have _ : 0 < (v_U - yStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      positivity
    have hle : |deriv (fun s => twoChannelLoss s_F s yStar v_U yStar) s_U| ≤
        w ^ 2 * (v_U - yStar) ^ 2 := by
      rw [abs_of_nonneg hnn, hderiv]
      have h1 : 1 - w ≤ 1 := by linarith [hb.1]
      have hsq : 0 ≤ w ^ 2 * (v_U - yStar) ^ 2 := by positivity
      calc w ^ 2 * (1 - w) * (v_U - yStar) ^ 2
          = (1 - w) * (w ^ 2 * (v_U - yStar) ^ 2) := by ring
        _ ≤ 1 * (w ^ 2 * (v_U - yStar) ^ 2) := mul_le_mul_of_nonneg_right h1 hsq
        _ = w ^ 2 * (v_U - yStar) ^ 2 := one_mul _
    exact ⟨hderiv, hnn, hpos, hle⟩
  · intro s_F s_U v_F yStar δ
    dsimp only
    intro hδ hδ0
    have hb := twoChannelWeightU_bounds s_F s_U
    set w := twoChannelWeightU s_F s_U
    have hderiv : deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F =
        (1 - w) ^ 2 * w * (v_F - yStar) ^ 2 := by
      rw [deriv_twoChannelLoss_sF]
      simp only [twoChannelOut]
      change -(((1 - w) * v_F + w * yStar - yStar) * w * (1 - w) * (yStar - v_F)) = _
      ring
    have hnn : 0 ≤ deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F := by
      rw [hderiv]
      have _ : 0 ≤ w := le_of_lt hb.1
      positivity
    have hpos : v_F ≠ yStar → 0 < deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F := by
      intro hne
      rw [hderiv]
      have _ : 0 < w := hb.1
      have _ : 0 < 1 - w := by linarith [hb.2]
      have _ : 0 < (v_F - yStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      positivity
    have hle : |deriv (fun s => twoChannelLoss s s_U v_F yStar yStar) s_F| ≤
        δ ^ 2 * (v_F - yStar) ^ 2 := by
      rw [abs_of_nonneg hnn, hderiv]
      have _ : 0 ≤ 1 - w := by linarith [hb.2]
      have hsq1 : (1 - w) ^ 2 ≤ δ ^ 2 := by nlinarith
      have hw1 : w ≤ 1 := le_of_lt hb.2
      have hsq2 : 0 ≤ (v_F - yStar) ^ 2 := sq_nonneg _
      calc (1 - w) ^ 2 * w * (v_F - yStar) ^ 2
          ≤ (1 - w) ^ 2 * 1 * (v_F - yStar) ^ 2 := by
            have hmw : (1 - w) ^ 2 * w ≤ (1 - w) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right hmw hsq2
        _ = (1 - w) ^ 2 * (v_F - yStar) ^ 2 := by ring
        _ ≤ δ ^ 2 * (v_F - yStar) ^ 2 := mul_le_mul_of_nonneg_right hsq1 hsq2
    exact ⟨hderiv, hnn, hpos, hle⟩
  · intro B W_blks Tl hB hW hTl
    exact ⟨nColdCeil_eq_bHot B W_blks Tl hB hTl,
           fun b hb => nColdCeil_no_padding B W_blks Tl b hB hW hTl hb⟩

end ChannelCompetitionAndColdCount

/-! ## Part 5: Concrete Non-Vacuity Witness (Discharging Hypotheses of Theorems 1–4) -/

section NonVacuityWitness

/-- **Theorem 5 (Module 24, Part 5):** Concrete finite non-vacuity witnesses for Theorems 1–4 at
    `D = 4, m = 2, B = 16, W_blks = 4, Tl = 255`. -/
theorem module24_nonvacuity_witness :
    -- (1) Theorem 1 at D = 4: commuting SO(4) packets (IsOrthogonal, det=1) with strict affine swap separation vs 0-gap localRotMean
    (let s₁ : GaugeFoldState 4 := ⟨1, basisVec 4 0⟩
     let s₂ : GaugeFoldState 4 := ⟨planarRot01 4 (Real.pi / 2), basisVec 4 0⟩
     IsOrthogonal s₁.R ∧ Matrix.det s₁.R = 1 ∧
     IsOrthogonal s₂.R ∧ Matrix.det s₂.R = 1 ∧
     s₁.R * s₂.R = s₂.R * s₁.R ∧
     (gaugeFoldComp s₂ s₁).z 0 = 1 ∧ (gaugeFoldComp s₁ s₂).z 0 = 2 ∧
     localRotMean ![s₁, s₂] = localRotMean ![s₂, s₁]) ∧
    -- (2) Theorem 2 at D = 4: S₃ Coxeter generators in SO(4) (IsOrthogonal, det = 1, braid, e₂ ≠ e₁)
    (IsOrthogonal (s3Swap 4 0 1) ∧ Matrix.det (s3Swap 4 0 1) = 1 ∧
     IsOrthogonal (s3Swap 4 1 2) ∧ Matrix.det (s3Swap 4 1 2) = 1 ∧
     s3Swap 4 0 1 * s3Swap 4 1 2 * s3Swap 4 0 1 = s3Swap 4 0 2 ∧
     (s3Swap 4 1 2 * s3Swap 4 0 1) *ᵥ basisVec 4 0 = basisVec 4 2 ∧
     (s3Swap 4 0 1 * s3Swap 4 1 2) *ᵥ basisVec 4 0 = basisVec 4 1) ∧
    -- (3) Theorem 3 + Theorem 2(1) at m = 2 (D = 4): cyclic-roll fixed point rollVec u = u alongside
    --     symplectic companion J u, Rodrigues SO(4) rotation in span{u, J u}, and SO(2)^2 Cartan torus
    (let u : Fin (2 * 2) → ℝ := ![1/2, 1/2, 1/2, 1/2]
     rollVec u = u ∧
     dotVec u u = 1 ∧ dotVec u (sympJ u) = 0 ∧ dotVec (sympJ u) (sympJ u) = 1 ∧
     IsOrthogonal (rodriguesPlane u (sympJ u) (Real.pi / 3)) ∧
     Matrix.det (rodriguesPlane u (sympJ u) (Real.pi / 3)) = 1 ∧
     IsOrthogonal (cartanTorus 2 ![Real.pi / 3, Real.pi / 4]) ∧
     Matrix.det (cartanTorus 2 ![Real.pi / 3, Real.pi / 4]) = 1) ∧
    -- (4) Theorem 4: exact shadowing & starvation dual derivatives (= 1/2 > 0) and dual bound,
    --     ceiling cold-block count 12 = bHot 16 4 254, and no-padding check for all b < nColdCeil 16 4 255
    (deriv (fun s => twoChannelLoss 0 s 0 2 0) 0 = (1 / 2 : ℝ) ∧
     0 < deriv (fun s => twoChannelLoss 0 s 0 2 0) 0 ∧
     deriv (fun s => twoChannelLoss s 0 2 0 0) 0 = (1 / 2 : ℝ) ∧
     0 < deriv (fun s => twoChannelLoss s 0 2 0 0) 0 ∧
     |deriv (fun s => twoChannelLoss s 0 2 0 0) 0| ≤ (1 / 2 : ℝ) ^ 2 * (2 - 0) ^ 2 ∧
     nColdCeil 16 4 255 = 12 ∧ nColdCeil 16 4 255 = bHot 16 4 254 ∧
     (∀ b < nColdCeil 16 4 255, (b + 1) * 16 ≤ 255)) := by
  let u4 : Fin (2 * 2) → ℝ := ![1/2, 1/2, 1/2, 1/2]
  have h1 := localRotMean_vs_abelianAffine_swap_hierarchy.2.2 (D := 4) (by omega)
  have h2 := so_rodrigues_involution_and_S3_nonabelian_separation.2.1 (D := 4) (by omega)
  have h3a := symplectic_skew_orthogonal_and_cartan_torus_closure_law.1 (m := 2) u4
  have h3b := symplectic_skew_orthogonal_and_cartan_torus_closure_law.2 2
    ![Real.pi / 3, Real.pi / 4] ![Real.pi / 3, Real.pi / 4]
  have h4a := twoTier_shortcut_shadowing_and_cold_index_parity_law.2.1 0 0 2 0
  have hw0 : twoChannelWeightU 0 0 = (1 / 2 : ℝ) := by
    simp [twoChannelWeightU]; norm_num
  have h4dual := twoTier_shortcut_shadowing_and_cold_index_parity_law.2.2.1 0 0 2 0 (1 / 2 : ℝ)
    (by rw [hw0]; norm_num) (by norm_num)
  have h4b := twoTier_shortcut_shadowing_and_cold_index_parity_law.2.2.2.1 16 4 255
    (by omega) (by omega) (by omega)
  have hroll : rollVec u4 = u4 := by
    ext i
    fin_cases i <;> simp [rollVec, u4]
  have huu : dotVec u4 u4 = 1 := by
    simp [u4, dotVec, Fin.sum_univ_four]; norm_num
  have hju : dotVec (sympJ u4) (sympJ u4) = 1 := by
    rw [h3a.2.1, huu]
  have hrod := so_rodrigues_involution_and_S3_nonabelian_separation.1 u4 (sympJ u4) huu hju h3a.1
  have hderiv0 : deriv (fun s => twoChannelLoss 0 s 0 2 0) 0 = (1 / 2 : ℝ) := by
    rw [h4a.1, hw0]; norm_num
  have hpos0 : 0 < deriv (fun s => twoChannelLoss 0 s 0 2 0) 0 := h4a.2.2.1 (by norm_num)
  have hdual0 : deriv (fun s => twoChannelLoss s 0 2 0 0) 0 = (1 / 2 : ℝ) := by
    rw [h4dual.1, hw0]; norm_num
  have hdualpos0 : 0 < deriv (fun s => twoChannelLoss s 0 2 0 0) 0 := h4dual.2.2.1 (by norm_num)
  rcases h2 with ⟨ho01, hd01, _, ho12, hd12, _, _, _, _, hbr1, _, hact1, hact2, _⟩
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
           h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2⟩,
          ⟨ho01, hd01, ho12, hd12, hbr1, hact1, hact2⟩,
          ⟨hroll, huu, h3a.1, hju, hrod.2.2.1 (Real.pi / 3), hrod.2.2.2.1 (Real.pi / 3),
           h3b.2.2.2.1, h3b.2.2.2.2⟩,
          ⟨hderiv0, hpos0, hdual0, hdualpos0, h4dual.2.2.2, by decide, h4b.1, h4b.2⟩⟩

end NonVacuityWitness

/-! ## Foundation NodeMeta Declarations (Module 24 — 5 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_localRotMean_vs_abelianAffine_swap_hierarchy : NodeMeta :=
  { decl := ``localRotMean_vs_abelianAffine_swap_hierarchy,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "LOCAL-ROTATION MEAN VS. ABELIAN-LINEAR AFFINE SWAP HIERARCHY: proves exact permutation invariance localRotMean (f ∘ σ) = localRotMean f, exact two-packet affine swap discrepancy (R₂ - 1)z₁ - (R₁ - 1)z₂, and for every D ≥ 2 constructs commuting SO(D) packets (1, e₀) and (planarRot01 D (π/2), e₀) (IsOrthogonal, det=1) whose affine fold separates swap order (coord 0: 1 ≠ 2, coord 1: 1 ≠ 0) while localRotMean has zero swap gap",
    paper := "Foundation/Rung0_Substrate/NonAbelianGaugeFoldAndChannelCompetition.lean (Module 24, Part 1)" }

def node_so_rodrigues_involution_and_S3_nonabelian_separation : NodeMeta :=
  { decl := ``so_rodrigues_involution_and_S3_nonabelian_separation,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "RODRIGUES ONE-PARAMETER SO(D) SUBGROUP, THREE SO(D) INVOLUTIONS WITH S₃ COXETER RELATIONS (D ≥ 4), & COMMUTING-MATRIX OBSTRUCTION: for orthonormal u, v (dotVec u u = dotVec v v = 1, dotVec u v = 0), proves rodriguesPlane u v identity/additivity/IsOrthogonal/det=1 for all θ and π-involution; constructs three 180° Rodrigues involutions in SO(D) (swapping two of e₀,e₁,e₂ and flipping e₃ ↦ -e₃) satisfying IsOrthogonal, det=1, τ²=1, S₃ braid relations, and (τ₁₂τ₀₁)e₀ = e₂ ≠ e₁ = (τ₀₁τ₁₂)e₀ for every D ≥ 4; proves commuting-matrix linear-action obstruction (A*B = B*A => (A*B)*ᵥz₀ = (B*A)*ᵥz₀, contrapositively (A*B)*ᵥz₀ ≠ (B*A)*ᵥz₀ => A*B ≠ B*A) and cyclic single-matrix commutativity R^a R^b = R^b R^a",
    paper := "Foundation/Rung0_Substrate/NonAbelianGaugeFoldAndChannelCompetition.lean (Module 24, Part 2)" }

def node_symplectic_skew_orthogonal_and_cartan_torus_closure_law : NodeMeta :=
  { decl := ``symplectic_skew_orthogonal_and_cartan_torus_closure_law,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GLOBAL SINGULARITY-FREE SYMPLECTIC COMPANION J u ON S^{2m-1} & STANDARD CARTAN TORUS SO(2)^m CLOSURE: proves sympJ satisfies dot u (J u) = 0, dot (J u) (J u) = dot u u, and J² u = -u everywhere on ℝ^{2m}; proves 2m×2m block-diagonal cartanTorus m φ satisfies identity, additivity, commutativity, IsOrthogonal, and det = 1 for all m : ℕ",
    paper := "Foundation/Rung0_Substrate/NonAbelianGaugeFoldAndChannelCompetition.lean (Module 24, Part 3)" }

def node_twoTier_shortcut_shadowing_and_cold_index_parity_law : NodeMeta :=
  { decl := ``twoTier_shortcut_shadowing_and_cold_index_parity_law,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TWO-TIER SOFTMAX CHANNEL-COMPETITION SHADOWING & CEILING COLD-BLOCK PARITY: proves exact ∂L/∂s_U and ∂L/∂s_F derivatives for scalar two-channel softmax quadratic loss, coarse-warmup gradient shadowing (v_F = y* => ∂L/∂s_U = w_U²(1-w_U)(v_U-y*)² ≥ 0, strictly > 0 when v_U ≠ y*), symmetric unfolding-starvation dual (v_U = y*, 1-w_U ≤ δ, 0 ≤ δ => ∂L/∂s_F > 0 when v_F ≠ y* and |∂L/∂s_F| ≤ δ²(v_F-y*)²), and for all 0 < B, 1 ≤ W_blks, 0 < Tl proves max(0, ⌈Tl/B⌉ - W_blks) = nColdCeil B W_blks Tl = bHot B W_blks (Tl - 1) with zero padding contamination (∀ b < nColdCeil, (b+1)*B ≤ Tl) and nColdCeil 16 4 255 = 12 vs floor 11",
    paper := "Foundation/Rung0_Substrate/NonAbelianGaugeFoldAndChannelCompetition.lean (Module 24, Part 4)" }

def node_module24_nonvacuity_witness : NodeMeta :=
  { decl := ``module24_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODULE 24 CONCRETE NON-VACUITY WITNESS (D = 4, m = 2, B = 16, W_blks = 4, Tl = 255): discharges commuting SO(4) affine swap separation (IsOrthogonal, det=1) vs 0-gap localRotMean, S₃ Coxeter SO(4) witnesses, cyclic-roll fixed point rollVec u = u at u = (1/2,1/2,1/2,1/2) alongside sympJ u, Rodrigues SO(4) rotation in span{u, J u}, SO(2)² Cartan torus, exact shadowing & starvation dual derivatives (= 1/2 > 0) and dual bound, and nColdCeil 16 4 255 = 12 = bHot 16 4 254 with ∀ b < 12, (b+1)*16 ≤ 255",
    paper := "Foundation/Rung0_Substrate/NonAbelianGaugeFoldAndChannelCompetition.lean (Module 24, Part 5)" }

end RegisteredNodes

end

end Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition

#print axioms Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition.localRotMean_vs_abelianAffine_swap_hierarchy
#print axioms Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition.so_rodrigues_involution_and_S3_nonabelian_separation
#print axioms Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition.symplectic_skew_orthogonal_and_cartan_torus_closure_law
#print axioms Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition.twoTier_shortcut_shadowing_and_cold_index_parity_law
#print axioms Foundation.Rung0.NonAbelianGaugeFoldAndChannelCompetition.module24_nonvacuity_witness
