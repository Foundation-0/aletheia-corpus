/-
Rung 0 (substrate) — OUT-OF-SAMPLE SPECTRAL TRANSFER & DIAGONAL-FILTER PARTICIPATION-RATIO
OBSTRUCTION LAWS (Module 18 v2 — Fable 5.2 Round-1 Remediated):
EXACT PYTHAGOREAN OFF-DIAGONAL PR COLLAPSE, FILTER-INVARIANT MODE-CORRELATION MATRIX,
UNIVERSAL HADAMARD-SQUARE CEILING OVER ALL POSITIVE DIAGONAL FILTERS VS. STRICTLY
NON-DIAGONAL WHITENING, AND DIAGONAL-COMMUTATOR OFF-DIAGONAL ENERGY LOWER BOUND.

Pure finite-dimensional real matrix-algebra laws (`root := .mathematics`, `rung := 0`, zero
substrate-spine objects; imports only `Mathlib` and `Foundation.Meta`). Zero `sorry`, zero
warnings, standard axioms only (`[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (8 registered headline theorems, kernel-checked):
1. **Part 1 — Exact Pythagorean Off-Diagonal Participation-Ratio Collapse:**
   - `matFrobSq_pythagorean_and_pr_collapse_identity`: for ANY real `D × D` matrix `C` with
     `0 < diagFrobSq C`:
     (a) `matFrobSq C = diagFrobSq C + offDiagFrobSq C` and `0 ≤ offDiagFrobSq C`;
     (b) exact collapse identity `matPR C = diagPR C / (1 + offDiagRatio C)` and `matPR C ≤ diagPR C`;
     (c) whenever `matTrace C ≠ 0`, exact strict-collapse biconditional
         `matPR C < diagPR C ↔ ∃ i j : Fin D, i ≠ j ∧ C i j ≠ 0`.
   - `diagPR_le_dim_and_matPR_ceiling`: for ANY `C` with `0 < diagFrobSq C`, proves
     `diagPR C ≤ (D : ℝ)`, `matPR C ≤ (D : ℝ) / (1 + offDiagRatio C)`, and equality
     `diagPR C = (D : ℝ)` whenever `C` has constant nonzero diagonal.
2. **Part 2 — Filter-Invariant Mode-Correlation Matrix & Exact Hadamard-Square PR Formula:**
   - `diagFilter_preserves_corrMat_and_hadamard_pr`: for ANY `0 < D`, ANY `M` with strictly
     positive diagonal (`∀ i, 0 < M i i`), and ANY strictly positive diagonal filter
     `g : Fin D → ℝ` (`∀ i, 0 < g i`):
     (a) **Exact filter invariance:** `∀ i j, corrMat (diagCong g M) i j = corrMat M i j` and
         `∀ i, corrMat M i i = 1`;
     (b) positive simplex weights `∀ i, 0 < filterWeights g M i` and `∑ i, filterWeights g M i = 1`;
     (c) **Exact Hadamard-square PR formula:**
         `matPR (diagCong g M) = 1 / ∑ i, ∑ j, filterWeights g M i * filterWeights g M j * (corrMat M i j) ^ 2`.
   - `diagWhitening_exact_pr_value`: for `0 < D` and `∀ i, 0 < M i i`, setting the exact diagonal
     whitener `gStar i := 1 / √(M i i)` (which maximizes `diagPR = D`, though not necessarily
     `matPR` over all diagonal filters):
     (a) `(diagCong gStar M) i i = 1` for all `i`, and `diagPR (diagCong gStar M) = (D : ℝ)`;
     (b) `matPR (diagCong gStar M) = (D : ℝ) ^ 2 / ∑ i, ∑ j, (corrMat M i j) ^ 2`;
     (c) exact strict-gap biconditional
         `matPR (diagCong gStar M) < (D : ℝ) ↔ ∃ i j : Fin D, i ≠ j ∧ M i j ≠ 0`.
3. **Part 3 — Universal Diagonal-Filter Obstruction vs. Strictly Non-Diagonal Whitening Cure:**
   - `universal_diagFilter_pr_obstruction`: for ANY `0 < D`, ANY `M` with `∀ i, 0 < M i i`, and
     ANY off-diagonal correlation floor `r : ℝ` with `r ^ 2 ≤ 1` and
     `∀ i j, i ≠ j → r ^ 2 ≤ (corrMat M i j) ^ 2`, for EVERY positive diagonal filter `g > 0`:
     (a) `matPR (diagCong g M) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2)`;
     (b) whenever `0 < r ^ 2` and `r ^ 2 < 1`, strictly `matPR (diagCong g M) < 1 / r ^ 2`
         (a dimension-independent ceiling regardless of ambient dimension `D`).
   - `equicorrelated_spd_vs_nondiag_whitening_cure`: for ANY `2 ≤ D` and `0 < r < 1`, on
     the explicit equicorrelated matrix `equiMat D r i j := if i = j then 1 else r`:
     (a) strictly positive definite quadratic form (`∀ v ≠ 0, 0 < ∑ i, ∑ j, v i * equiMat D r i j * v j`);
     (b) EVERY positive diagonal filter `g > 0` satisfies
         `matPR (diagCong g (equiMat D r)) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) < (D : ℝ)`,
         with literal sharpness `matPR (diagCong (fun _ => 1) (equiMat D r)) = (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2)`;
     (c) explicit closed-form symmetric strictly non-diagonal whitener `W := equiWhitener D r`
         (`Matrix.transpose W = W`, `∀ i ≠ j, W i j < 0`) satisfies `W * equiMat D r * W = 1` and
         restores exact `matPR (W * equiMat D r * W) = (D : ℝ)`.
4. **Part 4 — Diagonal-Commutator Off-Diagonal Energy Lower Bound:**
   - `commutator_diag_frobSq_and_mode_coupling_lower_bound`: for `comm := Matrix.diagonal lam * M - M * Matrix.diagonal lam`:
     (a) entrywise `comm i j = (lam i - lam j) * M i j` and
         `matFrobSq comm = ∑ i, ∑ j, (lam i - lam j) ^ 2 * (M i j) ^ 2`;
     (b) on any simple spectrum (`∀ i j, i ≠ j → lam i ≠ lam j`), `comm = 0 ↔ offDiagFrobSq M = 0`;
     (c) for any diameter bound `∀ i j, |lam i - lam j| ≤ L`, `matFrobSq comm ≤ L ^ 2 * offDiagFrobSq M`;
     (d) whenever `0 < L`, `∀ i j, |lam i - lam j| ≤ L`, and `comm ≠ 0`, proves
         `0 < matFrobSq comm / L ^ 2`, `matFrobSq comm / L ^ 2 ≤ offDiagFrobSq M`, and
         `0 < offDiagFrobSq M`; AND additionally, whenever `∀ i, 0 < M i i`, proves
         `matPR (diagCong g M) < diagPR (diagCong g M)` for EVERY positive diagonal filter `g > 0`.
5. **Part 5 — Non-Vacuity Witness (`module18_nonvacuity_witness`):**
   - Explicitly instantiates Theorems 1a, 1b, 2a, 2b (on a non-unit-diagonal scaled matrix where
     `gStar` is strictly non-identity), 3a (with binding dimension-independent ceiling `1 / r² = 4 < 5 = D`
     on `D = 5, r = 1 / 2`), 3b (including literal `diagCong (fun _ => 1)` sharpness and `W i j < 0`
     strict non-diagonality), and 4a (including the simple-spectrum biconditional and off-diagonal
     energy lower bound).

HARD BOUNDARY (do not round up):
- (i) Pure finite-dimensional deterministic matrix-algebra laws (`root := .mathematics`) on the
      literal trace/Frobenius functional `matPR C := (Tr C)² / ‖C‖_F²` over arbitrary real `D × D`
      matrices (no symmetry or PSD assumption except where proved explicitly in Theorem 3b). The
      identity of `matPR C` with the eigenvalue participation ratio `(∑ λ_i)² / ∑ λ_i²` for
      symmetric matrices, row-wise `ℓ²` spherical renormalization, and finite-sample statistical
      estimation are NOT formalized here.
- (ii) Exact scope of the PR bounds: Theorem 4a proves only that `comm ≠ 0` (with positive diagonal
       `∀ i, 0 < M i i` and positive filter `∀ i, 0 < g i`) forces the pointwise strict gap
       `matPR (diagCong g M) < diagPR (diagCong g M)`. By contrast, a `g`-independent quantitative
       upper bound (`matPR ≤ D / (1 + (D - 1) r²)` and `< 1 / r²`) is proved only in Theorem 3a
       under a uniform pairwise off-diagonal correlation floor `r² ≤ (corrMat M i j)²`, which
       `comm ≠ 0` alone does not imply. Moreover, `diagWhitening_exact_pr_value` (Theorem 2b)
       evaluates `matPR` at the single filter `gStar` that maximizes `diagPR = D`; `gStar` is NOT
       in general the maximizer of `matPR` over positive diagonal filters.
- (iii) **Unformalized modelling dictionary:** terms such as "out-of-sample", "anchor kernel
        `K_tt`", "query cross-Gram `H_fr`", and "anchor eigenbasis `U`" are an external modelling
        dictionary motivating these matrix identities, NOT Lean objects; nothing in this file
        formalizes `[K_tt, H_fr]` or links `matPR` to downstream semantic retrieval accuracy (high
        `matPR` is a linear-algebraic isotropy measure and should not be conflated with recovered
        semantic information).
-/
import Mathlib
import Foundation.Meta

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.OutOfSampleSpectralTransfer

open Foundation.Meta
open scoped BigOperators

/-! ## Part 1: Exact Pythagorean Off-Diagonal Participation-Ratio Collapse -/

section PythagoreanPRCollapse

/-- Matrix trace `∑ i, C i i` on `Fin D × Fin D`. -/
def matTrace {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ∑ i : Fin D, C i i

/-- Squared Frobenius norm `∑ i, ∑ j, (C i j)^2`. -/
def matFrobSq {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D, (C i j) ^ 2

/-- Diagonal squared Frobenius norm `∑ i, (C i i)^2`. -/
def diagFrobSq {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ∑ i : Fin D, (C i i) ^ 2

/-- Off-diagonal squared Frobenius norm `∑ i, ∑ j, if i = j then 0 else (C i j)^2`. -/
def offDiagFrobSq {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D, if i = j then 0 else (C i j) ^ 2

/-- Trace/Frobenius Participation Ratio `matPR C = (Tr C)^2 / ‖C‖_F^2`. -/
noncomputable def matPR {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  (matTrace C) ^ 2 / matFrobSq C

/-- Diagonal-only Participation Ratio `diagPR C = (Tr C)^2 / ‖diag(C)‖_F^2`. -/
noncomputable def diagPR {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  (matTrace C) ^ 2 / diagFrobSq C

/-- Off-diagonal energy ratio `‖off(C)‖_F^2 / ‖diag(C)‖_F^2`. -/
noncomputable def offDiagRatio {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  offDiagFrobSq C / diagFrobSq C

lemma offDiagFrobSq_nonneg {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) :
    0 ≤ offDiagFrobSq C := by
  unfold offDiagFrobSq
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma offDiagFrobSq_pos_iff {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) :
    0 < offDiagFrobSq C ↔ ∃ i j : Fin D, i ≠ j ∧ C i j ≠ 0 := by
  unfold offDiagFrobSq
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : (∑ i : Fin D, ∑ j : Fin D, if i = j then (0 : ℝ) else (C i j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rfl
      · rw [hnone i j hij]; ring
    linarith
  · rintro ⟨i₀, j₀, hij, hne⟩
    have hterm_pos : 0 < (if i₀ = j₀ then (0 : ℝ) else (C i₀ j₀) ^ 2) := by
      rw [if_neg hij]; exact sq_pos_of_ne_zero hne
    have hinner_ge : (if i₀ = j₀ then (0 : ℝ) else (C i₀ j₀) ^ 2) ≤
        ∑ j : Fin D, if i₀ = j then (0 : ℝ) else (C i₀ j) ^ 2 :=
      Finset.single_le_sum (f := fun j => if i₀ = j then (0 : ℝ) else (C i₀ j) ^ 2)
        (fun j _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (Finset.mem_univ j₀)
    have houter_ge : (∑ j : Fin D, if i₀ = j then (0 : ℝ) else (C i₀ j) ^ 2) ≤
        ∑ i : Fin D, ∑ j : Fin D, if i = j then (0 : ℝ) else (C i j) ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin D, if i = j then (0 : ℝ) else (C i j) ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (Finset.mem_univ i₀)
    linarith

lemma matFrobSq_eq_diag_add_offDiag {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) :
    matFrobSq C = diagFrobSq C + offDiagFrobSq C := by
  unfold matFrobSq diagFrobSq offDiagFrobSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : ∑ j : Fin D, (C i j) ^ 2 =
      (∑ j : Fin D, if i = j then (C i j) ^ 2 else 0) +
      (∑ j : Fin D, if i = j then 0 else (C i j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Theorem 1a (Exact Pythagorean Off-Diagonal Participation-Ratio Collapse Identity):**
    For ANY real `D × D` matrix `C` with `0 < diagFrobSq C`:
    1. `matFrobSq C = diagFrobSq C + offDiagFrobSq C` and `0 ≤ offDiagFrobSq C`;
    2. `matPR C = diagPR C / (1 + offDiagRatio C)` and `matPR C ≤ diagPR C`;
    3. Whenever `matTrace C ≠ 0`, strict collapse `matPR C < diagPR C` holds **if and only if**
       `∃ i j, i ≠ j ∧ C i j ≠ 0`. -/
theorem matFrobSq_pythagorean_and_pr_collapse_identity {D : ℕ}
    (C : Matrix (Fin D) (Fin D) ℝ) (hdiag : 0 < diagFrobSq C) :
    matFrobSq C = diagFrobSq C + offDiagFrobSq C ∧
    0 ≤ offDiagFrobSq C ∧
    matPR C = diagPR C / (1 + offDiagRatio C) ∧
    matPR C ≤ diagPR C ∧
    (matTrace C ≠ 0 → (matPR C < diagPR C ↔ ∃ i j : Fin D, i ≠ j ∧ C i j ≠ 0)) := by
  have hpyth := matFrobSq_eq_diag_add_offDiag C
  have hoff_nn := offDiagFrobSq_nonneg C
  have hratio_nn : 0 ≤ offDiagRatio C := div_nonneg hoff_nn (le_of_lt hdiag)
  have h1r_pos : 0 < 1 + offDiagRatio C := by linarith
  have hpr_eq : matPR C = diagPR C / (1 + offDiagRatio C) := by
    unfold matPR diagPR offDiagRatio
    rw [hpyth]
    have hd_ne : diagFrobSq C ≠ 0 := ne_of_gt hdiag
    have hf_ne : diagFrobSq C + offDiagFrobSq C ≠ 0 := by linarith
    field_simp [hd_ne, hf_ne]
  have hpr_le : matPR C ≤ diagPR C := by
    rw [hpr_eq]
    have hdiagPR_nn : 0 ≤ diagPR C := div_nonneg (sq_nonneg _) (le_of_lt hdiag)
    exact div_le_self hdiagPR_nn (by linarith)
  refine ⟨hpyth, hoff_nn, hpr_eq, hpr_le, ?_⟩
  intro htr
  have hdiagPR_pos : 0 < diagPR C := div_pos (sq_pos_of_ne_zero htr) hdiag
  rw [hpr_eq, div_lt_iff₀ h1r_pos]
  constructor
  · intro hlt
    have hr_pos : 0 < offDiagRatio C := by nlinarith
    have hoff_pos : 0 < offDiagFrobSq C := by
      unfold offDiagRatio at hr_pos
      exact (div_pos_iff_of_pos_right hdiag).mp hr_pos
    exact (offDiagFrobSq_pos_iff C).mp hoff_pos
  · intro hex
    have hoff_pos : 0 < offDiagFrobSq C := (offDiagFrobSq_pos_iff C).mpr hex
    have hr_pos : 0 < offDiagRatio C := div_pos hoff_pos hdiag
    nlinarith

/-- **Theorem 1b (Cauchy–Schwarz Diagonal PR Bound & Off-Diagonal Penalized Ceiling):**
    For ANY real `D × D` matrix `C` with `0 < diagFrobSq C`:
    1. `diagPR C ≤ (D : ℝ)`;
    2. `matPR C ≤ (D : ℝ) / (1 + offDiagRatio C)`;
    3. If `C` has constant nonzero diagonal (`∃ c ≠ 0, ∀ i, C i i = c`), then `diagPR C = (D : ℝ)`. -/
theorem diagPR_le_dim_and_matPR_ceiling {D : ℕ}
    (C : Matrix (Fin D) (Fin D) ℝ) (hdiag : 0 < diagFrobSq C) :
    diagPR C ≤ (D : ℝ) ∧
    matPR C ≤ (D : ℝ) / (1 + offDiagRatio C) ∧
    ((∃ c : ℝ, c ≠ 0 ∧ ∀ i : Fin D, C i i = c) → diagPR C = (D : ℝ)) := by
  have hcs : (matTrace C) ^ 2 ≤ (D : ℝ) * diagFrobSq C := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun _ => (1 : ℝ)) (fun i => C i i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hdiagPR_le : diagPR C ≤ (D : ℝ) := by
    unfold diagPR
    rw [div_le_iff₀ hdiag]
    exact hcs
  have hoff_nn : 0 ≤ offDiagFrobSq C := offDiagFrobSq_nonneg C
  have h1r_pos : 0 < 1 + offDiagRatio C := by
    have : 0 ≤ offDiagRatio C := div_nonneg hoff_nn (le_of_lt hdiag)
    linarith
  have hpr_eq := (matFrobSq_pythagorean_and_pr_collapse_identity C hdiag).2.2.1
  have hmatPR_le : matPR C ≤ (D : ℝ) / (1 + offDiagRatio C) := by
    rw [hpr_eq]
    exact div_le_div_of_nonneg_right hdiagPR_le (le_of_lt h1r_pos)
  refine ⟨hdiagPR_le, hmatPR_le, ?_⟩
  rintro ⟨c, hc, hconst⟩
  unfold diagPR matTrace diagFrobSq
  have htr : ∑ i : Fin D, C i i = (D : ℝ) * c := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdf : ∑ i : Fin D, (C i i) ^ 2 = (D : ℝ) * c ^ 2 := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htr, hdf]
  have hD_ne : (D : ℝ) ≠ 0 := by
    intro h0
    unfold diagFrobSq at hdiag
    rw [hdf, h0, zero_mul] at hdiag
    exact lt_irrefl 0 hdiag
  field_simp [hD_ne, hc]

end PythagoreanPRCollapse

/-! ## Part 2: Filter-Invariant Mode-Correlation Matrix & Exact Hadamard-Square PR Formula -/

section DiagonalFilterInvariance

/-- Congruence of `M` by a diagonal filter `diag(g)`: `(diagCong g M) i j = g i * M i j * g j`. -/
def diagCong {D : ℕ} (g : Fin D → ℝ) (M : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => g i * M i j * g j

/-- Scale-invariant mode-correlation matrix `R_{ij}(M) = M_{ij} / √(M_{ii} M_{jj})`. -/
noncomputable def corrMat {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => M i j / Real.sqrt (M i i * M j j)

/-- Normalized diagonal variance-share simplex weights `w_i = g_i² M_{ii} / ∑_k g_k² M_{kk}`. -/
noncomputable def filterWeights {D : ℕ} (g : Fin D → ℝ) (M : Matrix (Fin D) (Fin D) ℝ) : Fin D → ℝ :=
  fun i => (g i) ^ 2 * M i i / ∑ k : Fin D, (g k) ^ 2 * M k k

/-- **Theorem 2a (Filter Invariance of `corrMat` & Exact Hadamard-Square PR Formula):**
    For ANY `0 < D`, ANY `M : Matrix (Fin D) (Fin D) ℝ` with strictly positive diagonal
    (`∀ i, 0 < M i i`), and ANY strictly positive diagonal filter `g : Fin D → ℝ` (`∀ i, 0 < g i`):
    1. **Exact invariance:** `∀ i j, corrMat (diagCong g M) i j = corrMat M i j` and
       `∀ i, corrMat M i i = 1`;
    2. **Simplex weights:** `∀ i, 0 < filterWeights g M i` and `∑ i, filterWeights g M i = 1`;
    3. **Exact Hadamard-square PR formula:**
       `matPR (diagCong g M) = 1 / ∑ i, ∑ j, filterWeights g M i * filterWeights g M j * (corrMat M i j) ^ 2`. -/
theorem diagFilter_preserves_corrMat_and_hadamard_pr {D : ℕ} (hD : 0 < D)
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i : Fin D, 0 < M i i)
    (g : Fin D → ℝ) (hg : ∀ i : Fin D, 0 < g i) :
    (∀ i j : Fin D, corrMat (diagCong g M) i j = corrMat M i j) ∧
    (∀ i : Fin D, corrMat M i i = 1) ∧
    (∀ i : Fin D, 0 < filterWeights g M i) ∧
    (∑ i : Fin D, filterWeights g M i = 1) ∧
    (matPR (diagCong g M) =
      1 / ∑ i : Fin D, ∑ j : Fin D,
        filterWeights g M i * filterWeights g M j * (corrMat M i j) ^ 2) := by
  have hinv : ∀ i j : Fin D, corrMat (diagCong g M) i j = corrMat M i j := by
    intro i j
    unfold corrMat diagCong
    have hprod : (g i * M i i * g i) * (g j * M j j * g j) = (g i * g j) ^ 2 * (M i i * M j j) := by
      ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (mul_pos (hg i) (hg j)))]
    have hgj_ne : g i * g j ≠ 0 := ne_of_gt (mul_pos (hg i) (hg j))
    have hnum : g i * M i j * g j = (g i * g j) * M i j := by ring
    rw [hnum, mul_div_mul_left _ _ hgj_ne]
  have hdiag1 : ∀ i : Fin D, corrMat M i i = 1 := by
    intro i
    unfold corrMat
    rw [Real.sqrt_mul_self (le_of_lt (hM i)), div_self (ne_of_gt (hM i))]
  let S : ℝ := ∑ k : Fin D, (g k) ^ 2 * M k k
  have hS_pos : 0 < S := by
    have i0 : Fin D := ⟨0, hD⟩
    have h0 : 0 < (g i0) ^ 2 * M i0 i0 := mul_pos (sq_pos_of_pos (hg i0)) (hM i0)
    have hle : (g i0) ^ 2 * M i0 i0 ≤ S :=
      Finset.single_le_sum (fun k _ => le_of_lt (mul_pos (sq_pos_of_pos (hg k)) (hM k)))
        (Finset.mem_univ i0)
    linarith
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hw_pos : ∀ i : Fin D, 0 < filterWeights g M i := by
    intro i
    unfold filterWeights
    exact div_pos (mul_pos (sq_pos_of_pos (hg i)) (hM i)) hS_pos
  have hw_sum : ∑ i : Fin D, filterWeights g M i = 1 := by
    unfold filterWeights
    rw [← Finset.sum_div, div_self hS_ne]
  have hpr : matPR (diagCong g M) =
      1 / ∑ i : Fin D, ∑ j : Fin D,
        filterWeights g M i * filterWeights g M j * (corrMat M i j) ^ 2 := by
    have htr : matTrace (diagCong g M) = S := by
      unfold matTrace diagCong
      refine Finset.sum_congr rfl fun i _ => by ring
    have hfrob_div : matFrobSq (diagCong g M) / S ^ 2 =
        ∑ i : Fin D, ∑ j : Fin D,
          filterWeights g M i * filterWeights g M j * (corrMat M i j) ^ 2 := by
      unfold matFrobSq diagCong filterWeights corrMat
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hMi : 0 < M i i := hM i
      have hMj : 0 < M j j := hM j
      rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hMi hMj))]
      change (g i * M i j * g j) ^ 2 / S ^ 2 =
        (g i ^ 2 * M i i / S) * (g j ^ 2 * M j j / S) * (M i j ^ 2 / (M i i * M j j))
      field_simp [hS_ne, ne_of_gt hMi, ne_of_gt hMj]
    unfold matPR
    rw [htr, ← hfrob_div]
    have hS2_ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
    have hf_ne : matFrobSq (diagCong g M) ≠ 0 := by
      have i0 : Fin D := ⟨0, hD⟩
      have h0 : 0 < ((diagCong g M) i0 i0) ^ 2 :=
        sq_pos_of_pos (by unfold diagCong; positivity [hg i0, hM i0])
      have hle1 : ((diagCong g M) i0 i0) ^ 2 ≤ ∑ j : Fin D, ((diagCong g M) i0 j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
      have hle2 : (∑ j : Fin D, ((diagCong g M) i0 j) ^ 2) ≤ matFrobSq (diagCong g M) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (Finset.mem_univ i0)
      linarith
    field_simp [hS2_ne, hf_ne]
  exact ⟨hinv, hdiag1, hw_pos, hw_sum, hpr⟩

/-- **Theorem 2b (Exact Diagonal-Whitening PR Value):**
    For `0 < D` and `∀ i, 0 < M i i`, the exact diagonal whitener `gStar i := 1 / √(M i i)`
    achieves unit diagonal (`diagPR = D`, maximizing `diagPR`, though not necessarily maximizing
    `matPR` over all diagonal filters), with exact value
    `matPR (diagCong gStar M) = D^2 / ∑ i, ∑ j, (corrMat M i j)^2`, which is strictly `< D`
    **if and only if** `M` has at least one nonzero off-diagonal entry (`∃ i ≠ j, M i j ≠ 0`). -/
theorem diagWhitening_exact_pr_value {D : ℕ} (hD : 0 < D)
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i : Fin D, 0 < M i i) :
    let gStar : Fin D → ℝ := fun i => 1 / Real.sqrt (M i i)
    (∀ i : Fin D, (diagCong gStar M) i i = 1) ∧
    (diagPR (diagCong gStar M) = (D : ℝ)) ∧
    (matPR (diagCong gStar M) = (D : ℝ) ^ 2 / ∑ i : Fin D, ∑ j : Fin D, (corrMat M i j) ^ 2) ∧
    (matPR (diagCong gStar M) < (D : ℝ) ↔ ∃ i j : Fin D, i ≠ j ∧ M i j ≠ 0) := by
  intro gStar
  have hg : ∀ i : Fin D, 0 < gStar i := fun i =>
    div_pos one_pos (Real.sqrt_pos.mpr (hM i))
  have hdiag1 : ∀ i : Fin D, (diagCong gStar M) i i = 1 := by
    intro i
    unfold diagCong
    dsimp only [gStar]
    have hmul : (1 / Real.sqrt (M i i)) * M i i * (1 / Real.sqrt (M i i)) =
        M i i / (Real.sqrt (M i i)) ^ 2 := by ring
    rw [hmul, Real.sq_sqrt (le_of_lt (hM i)), div_self (ne_of_gt (hM i))]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hdf : diagFrobSq (diagCong gStar M) = (D : ℝ) := by
    unfold diagFrobSq
    simp only [hdiag1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have htr : matTrace (diagCong gStar M) = (D : ℝ) := by
    unfold matTrace
    simp only [hdiag1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hdpr : diagPR (diagCong gStar M) = (D : ℝ) := by
    unfold diagPR
    rw [htr, hdf]
    field_simp [hD_ne]
  have h2a := diagFilter_preserves_corrMat_and_hadamard_pr hD M hM gStar hg
  have hw_const : ∀ i : Fin D, filterWeights gStar M i = 1 / (D : ℝ) := by
    intro i
    unfold filterWeights
    have hterm : ∀ k : Fin D, (gStar k) ^ 2 * M k k = 1 := by
      intro k
      have hk := hdiag1 k
      unfold diagCong at hk
      linarith
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmpr : matPR (diagCong gStar M) =
      (D : ℝ) ^ 2 / ∑ i : Fin D, ∑ j : Fin D, (corrMat M i j) ^ 2 := by
    rw [h2a.2.2.2.2]
    have hsum : (∑ i : Fin D, ∑ j : Fin D,
        filterWeights gStar M i * filterWeights gStar M j * (corrMat M i j) ^ 2) =
        (1 / (D : ℝ) ^ 2) * ∑ i : Fin D, ∑ j : Fin D, (corrMat M i j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_const i, hw_const j]; ring
    rw [hsum]
    have hR_pos : 0 < ∑ i : Fin D, ∑ j : Fin D, (corrMat M i j) ^ 2 := by
      have i0 : Fin D := ⟨0, hD⟩
      have h0 : 0 < (corrMat M i0 i0) ^ 2 := by rw [h2a.2.1 i0]; norm_num
      have h1 : (corrMat M i0 i0) ^ 2 ≤ ∑ j : Fin D, (corrMat M i0 j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
      have h2 : (∑ j : Fin D, (corrMat M i0 j) ^ 2) ≤
          ∑ i : Fin D, ∑ j : Fin D, (corrMat M i j) ^ 2 :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (Finset.mem_univ i0)
      linarith
    field_simp [hD_ne, ne_of_gt hR_pos]
  have hiff : matPR (diagCong gStar M) < (D : ℝ) ↔ ∃ i j : Fin D, i ≠ j ∧ M i j ≠ 0 := by
    have h1a := (matFrobSq_pythagorean_and_pr_collapse_identity (diagCong gStar M)
      (by rw [hdf]; exact hD_pos)).2.2.2.2 (by rw [htr]; exact hD_ne)
    rw [hdpr] at h1a
    rw [h1a]
    constructor <;> rintro ⟨i, j, hij, hne⟩ <;> refine ⟨i, j, hij, ?_⟩
    · intro h0; apply hne; unfold diagCong; rw [h0]; ring
    · unfold diagCong
      exact mul_ne_zero (mul_ne_zero (ne_of_gt (hg i)) hne) (ne_of_gt (hg j))
  exact ⟨hdiag1, hdpr, hmpr, hiff⟩

end DiagonalFilterInvariance

/-! ## Part 3: Universal Diagonal-Filter Obstruction vs. Strictly Non-Diagonal Whitening Cure -/

section UniversalDiagObstruction

/-- **Theorem 3a (Universal Hard Ceiling Over ALL Positive Diagonal Filters):**
    For ANY `0 < D`, ANY `M` with `∀ i, 0 < M i i`, and ANY off-diagonal correlation floor `r : ℝ`
    with `r ^ 2 ≤ 1` and `∀ i j, i ≠ j → r ^ 2 ≤ (corrMat M i j) ^ 2`:
    For **EVERY** strictly positive diagonal filter `g : Fin D → ℝ` (`∀ i, 0 < g i`):
    1. `matPR (diagCong g M) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2)`;
    2. Whenever `0 < r ^ 2` and `r ^ 2 < 1`, strictly **`matPR (diagCong g M) < 1 / r ^ 2`**
       (a dimension-independent ceiling regardless of ambient dimension `D`). -/
theorem universal_diagFilter_pr_obstruction {D : ℕ} (hD : 0 < D)
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i : Fin D, 0 < M i i)
    (r : ℝ) (hr1 : r ^ 2 ≤ 1)
    (hcorr : ∀ i j : Fin D, i ≠ j → r ^ 2 ≤ (corrMat M i j) ^ 2)
    (g : Fin D → ℝ) (hg : ∀ i : Fin D, 0 < g i) :
    matPR (diagCong g M) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) ∧
    (0 < r ^ 2 → r ^ 2 < 1 → matPR (diagCong g M) < 1 / r ^ 2) := by
  have h2a := diagFilter_preserves_corrMat_and_hadamard_pr hD M hM g hg
  let w := filterWeights g M
  have hw_pos : ∀ i : Fin D, 0 < w i := h2a.2.2.1
  have hw_sum : ∑ i : Fin D, w i = 1 := h2a.2.2.2.1
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hcs : 1 / (D : ℝ) ≤ ∑ i : Fin D, (w i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hw_sum] at h
    rw [div_le_iff₀ hD_pos]; linarith
  have hquad_ge : (1 - r ^ 2) * (∑ i : Fin D, (w i) ^ 2) + r ^ 2 ≤
      ∑ i : Fin D, ∑ j : Fin D, w i * w j * (corrMat M i j) ^ 2 := by
    have hsum_ww : ∑ i : Fin D, ∑ j : Fin D, w i * w j = 1 := by
      have hfac : ∑ i : Fin D, ∑ j : Fin D, w i * w j =
          (∑ i : Fin D, w i) * (∑ j : Fin D, w j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hfac, hw_sum, mul_one]
    have hsplit : (1 - r ^ 2) * (∑ i : Fin D, (w i) ^ 2) + r ^ 2 =
        ∑ i : Fin D, ∑ j : Fin D,
          if i = j then w i * w j * (1 : ℝ) else w i * w j * r ^ 2 := by
      have hdecomp : ∑ i : Fin D, ∑ j : Fin D,
          (if i = j then w i * w j * (1 : ℝ) else w i * w j * r ^ 2) =
          (∑ i : Fin D, ∑ j : Fin D, if i = j then (1 - r ^ 2) * (w i * w j) else 0) +
          (∑ i : Fin D, ∑ j : Fin D, w i * w j * r ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hdecomp]
      have h1 : (∑ i : Fin D, ∑ j : Fin D, if i = j then (1 - r ^ 2) * (w i * w j) else 0) =
          (1 - r ^ 2) * ∑ i : Fin D, (w i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      have h2 : (∑ i : Fin D, ∑ j : Fin D, w i * w j * r ^ 2) = r ^ 2 := by
        have hfac : ∑ i : Fin D, ∑ j : Fin D, w i * w j * r ^ 2 =
            (∑ i : Fin D, ∑ j : Fin D, w i * w j) * r ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
        rw [hfac, hsum_ww, one_mul]
      rw [h1, h2]
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · subst hij; rw [h2a.2.1 i]; norm_num
    · exact mul_le_mul_of_nonneg_left (hcorr i j hij) (le_of_lt (mul_pos (hw_pos i) (hw_pos j)))
  have hden_ge : (1 + ((D : ℝ) - 1) * r ^ 2) / (D : ℝ) ≤
      ∑ i : Fin D, ∑ j : Fin D, w i * w j * (corrMat M i j) ^ 2 := by
    have hstep : (1 - r ^ 2) * (1 / (D : ℝ)) + r ^ 2 ≤
        (1 - r ^ 2) * (∑ i : Fin D, (w i) ^ 2) + r ^ 2 := by
      nlinarith [hr1, hcs]
    have hEq : (1 - r ^ 2) * (1 / (D : ℝ)) + r ^ 2 = (1 + ((D : ℝ) - 1) * r ^ 2) / (D : ℝ) := by
      field_simp [ne_of_gt hD_pos]; ring
    linarith
  have hden_pos : 0 < (1 + ((D : ℝ) - 1) * r ^ 2) / (D : ℝ) := by
    have hnum : 0 < 1 + ((D : ℝ) - 1) * r ^ 2 := by nlinarith [sq_nonneg r]
    exact div_pos hnum hD_pos
  have hbound : matPR (diagCong g M) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) := by
    rw [h2a.2.2.2.2]
    have hrec := one_div_le_one_div_of_le hden_pos hden_ge
    have hinv : 1 / ((1 + ((D : ℝ) - 1) * r ^ 2) / (D : ℝ)) =
        (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) := by
      have hnum_ne : 1 + ((D : ℝ) - 1) * r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]
      field_simp [ne_of_gt hD_pos, hnum_ne]
    linarith
  refine ⟨hbound, ?_⟩
  intro hr_pos hr_lt1
  have hnum_pos : 0 < 1 + ((D : ℝ) - 1) * r ^ 2 := by nlinarith
  have hstrict : (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) < 1 / r ^ 2 := by
    rw [div_lt_div_iff₀ hnum_pos hr_pos]
    nlinarith
  exact lt_of_le_of_lt hbound hstrict

/-- Explicit equicorrelated `D × D` matrix `(equiMat D r) i j = 1` if `i = j` else `r`. -/
def equiMat (D : ℕ) (r : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => if i = j then 1 else r

/-- Closed-form symmetric strictly non-diagonal whitener `W` of `equiMat D r`:
    `W = a I + b 1 1^T` with `a = (1 - r)^{-1/2}` and
    `b = ((1 + (D - 1) r)^{-1/2} - (1 - r)^{-1/2}) / D`. -/
noncomputable def equiWhitener (D : ℕ) (r : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let a : ℝ := 1 / Real.sqrt (1 - r)
  let b : ℝ := (1 / Real.sqrt (1 + ((D : ℝ) - 1) * r) - 1 / Real.sqrt (1 - r)) / (D : ℝ)
  fun i j => (if i = j then a else 0) + b

/-- **Theorem 3b (Strictly Positive Definite Equicorrelated Family: Sharp Diagonal Ceiling vs. Strictly Non-Diagonal Whitening Cure):**
    For ANY `2 ≤ D` and ANY `0 < r < 1`:
    1. **Strictly positive definite quadratic form:**
       `∀ v : Fin D → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * equiMat D r i j * v j`;
    2. **Sharp universal diagonal-filter ceiling:** for EVERY positive diagonal filter `g > 0`,
       `matPR (diagCong g (equiMat D r)) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) < (D : ℝ)`,
       with literal equality `matPR (diagCong (fun _ => 1) (equiMat D r)) = (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2)`;
    3. **Symmetric strictly non-diagonal whitening cure:** `W := equiWhitener D r` satisfies
       `Matrix.transpose W = W`, `∀ i j, i ≠ j → W i j < 0` (strictly non-diagonal),
       **`W * equiMat D r * W = 1`**, and **`matPR (W * equiMat D r * W) = (D : ℝ)`**. -/
theorem equicorrelated_spd_vs_nondiag_whitening_cure {D : ℕ} (hD2 : 2 ≤ D)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ v : Fin D → ℝ, v ≠ 0 → 0 < ∑ i : Fin D, ∑ j : Fin D, v i * equiMat D r i j * v j) ∧
    (∀ g : Fin D → ℝ, (∀ i : Fin D, 0 < g i) →
      matPR (diagCong g (equiMat D r)) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2)) ∧
    ((D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) < (D : ℝ)) ∧
    (matPR (diagCong (fun _ => 1) (equiMat D r)) = (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2)) ∧
    Matrix.transpose (equiWhitener D r) = equiWhitener D r ∧
    (∀ i j : Fin D, i ≠ j → equiWhitener D r i j < 0) ∧
    (equiWhitener D r * equiMat D r * equiWhitener D r = 1) ∧
    (matPR (equiWhitener D r * equiMat D r * equiWhitener D r) = (D : ℝ)) := by
  have hD : 0 < D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have h1mr_pos : 0 < 1 - r := by linarith
  have htop_pos : 0 < 1 + ((D : ℝ) - 1) * r := by nlinarith
  have hM_diag : ∀ i : Fin D, 0 < equiMat D r i i := by intro i; unfold equiMat; simp
  have hcorr_eq : ∀ i j : Fin D, corrMat (equiMat D r) i j = equiMat D r i j := by
    intro i j; unfold corrMat equiMat; simp
  -- (1) Strict positive definiteness
  have hpd : ∀ v : Fin D → ℝ, v ≠ 0 →
      0 < ∑ i : Fin D, ∑ j : Fin D, v i * equiMat D r i j * v j := by
    intro v hv
    have hdecomp : (∑ i : Fin D, ∑ j : Fin D, v i * equiMat D r i j * v j) =
        (1 - r) * (∑ i : Fin D, (v i) ^ 2) + r * (∑ i : Fin D, v i) ^ 2 := by
      have hinner : ∀ i : Fin D,
          (∑ j : Fin D, v i * equiMat D r i j * v j) =
          (1 - r) * (v i) ^ 2 + r * (v i * ∑ j : Fin D, v j) := by
        intro i
        have hstep : ∑ j : Fin D, v i * equiMat D r i j * v j =
            (∑ j : Fin D, if i = j then (1 - r) * (v i * v j) else 0) +
            (∑ j : Fin D, r * (v i * v j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold equiMat; split_ifs <;> ring
        rw [hstep, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hdecomp]
    have hne : ∃ i0 : Fin D, v i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hne with ⟨i0, hi0⟩
    have hvsq_pos : 0 < ∑ i : Fin D, (v i) ^ 2 := by
      have h0 : 0 < (v i0) ^ 2 := sq_pos_of_ne_zero hi0
      have hle : (v i0) ^ 2 ≤ ∑ i : Fin D, (v i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
      linarith
    have hsum_nn : 0 ≤ r * (∑ i : Fin D, v i) ^ 2 := mul_nonneg (le_of_lt hr0) (sq_nonneg _)
    nlinarith
  -- (2) Universal diagonal-filter bound
  have hdiag_ub : ∀ g : Fin D → ℝ, (∀ i : Fin D, 0 < g i) →
      matPR (diagCong g (equiMat D r)) ≤ (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) := by
    intro g hg
    refine (universal_diagFilter_pr_obstruction hD (equiMat D r) hM_diag r (by nlinarith) ?_ g hg).1
    intro i j hij
    rw [hcorr_eq i j]; unfold equiMat; rw [if_neg hij]
  -- (3) Strict < D
  have hltD : (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) < (D : ℝ) := by
    have hden : 1 < 1 + ((D : ℝ) - 1) * r ^ 2 := by nlinarith [sq_pos_of_pos hr0]
    exact div_lt_self hD_pos hden
  -- (4) Literal equality at diagCong (fun _ => 1)
  have heq1 : matPR (diagCong (fun _ => 1) (equiMat D r)) =
      (D : ℝ) / (1 + ((D : ℝ) - 1) * r ^ 2) := by
    have hcong1 : diagCong (fun _ => 1) (equiMat D r) = equiMat D r := by
      ext i j; unfold diagCong; ring
    rw [hcong1]
    have htr : matTrace (equiMat D r) = (D : ℝ) := by
      unfold matTrace equiMat; simp
    have hfrob : matFrobSq (equiMat D r) = (D : ℝ) * (1 + ((D : ℝ) - 1) * r ^ 2) := by
      unfold matFrobSq equiMat
      have hrow : ∀ i : Fin D, ∑ j : Fin D, (if i = j then (1 : ℝ) else r) ^ 2 =
          1 + ((D : ℝ) - 1) * r ^ 2 := by
        intro i
        have hstep : ∑ j : Fin D, (if i = j then (1 : ℝ) else r) ^ 2 =
            (∑ j : Fin D, if i = j then (1 - r ^ 2) else 0) + (∑ _j : Fin D, r ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [hstep, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      simp_rw [hrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold matPR
    rw [htr, hfrob]
    have hden_ne : 1 + ((D : ℝ) - 1) * r ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hr0]
    field_simp [hD_ne, hden_ne]
  -- (5) Symmetry of equiWhitener
  have hsym : Matrix.transpose (equiWhitener D r) = equiWhitener D r := by
    ext i j; unfold equiWhitener; simp [Matrix.transpose_apply, eq_comm]
  -- (6) Strict non-diagonality: off-diagonal entries W i j = b < 0!
  have hnondiag : ∀ i j : Fin D, i ≠ j → equiWhitener D r i j < 0 := by
    intro i j hij
    unfold equiWhitener
    rw [if_neg hij, zero_add]
    have hlt_rad : 1 - r < 1 + ((D : ℝ) - 1) * r := by nlinarith
    have hsqrt_lt : Real.sqrt (1 - r) < Real.sqrt (1 + ((D : ℝ) - 1) * r) :=
      Real.sqrt_lt_sqrt (le_of_lt h1mr_pos) hlt_rad
    have hrec_lt : 1 / Real.sqrt (1 + ((D : ℝ) - 1) * r) < 1 / Real.sqrt (1 - r) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr h1mr_pos) hsqrt_lt
    exact div_neg_of_neg_of_pos (by linarith) hD_pos
  -- (7) Exact algebra: W * M * W = 1
  have hWMW : equiWhitener D r * equiMat D r * equiWhitener D r = 1 := by
    let a : ℝ := 1 / Real.sqrt (1 - r)
    let c : ℝ := 1 / Real.sqrt (1 + ((D : ℝ) - 1) * r)
    let b : ℝ := (c - a) / (D : ℝ)
    have ha_sq : a ^ 2 * (1 - r) = 1 := by
      dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h1mr_pos),
        div_mul_cancel₀ _ (ne_of_gt h1mr_pos)]
    have hc_sq : c ^ 2 * (1 + ((D : ℝ) - 1) * r) = 1 := by
      dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt htop_pos),
        div_mul_cancel₀ _ (ne_of_gt htop_pos)]
    have hDb : a + (D : ℝ) * b = c := by
      dsimp only [b]; field_simp [hD_ne]; ring
    have hWM : ∀ i k : Fin D, (equiWhitener D r * equiMat D r) i k =
        (if i = k then a * (1 - r) else 0) + (a * r + b * (1 + ((D : ℝ) - 1) * r)) := by
      intro i k
      rw [Matrix.mul_apply]
      have hterm : ∀ j : Fin D, equiWhitener D r i j * equiMat D r j k =
          (if i = j then a else 0) * (if j = k then (1 - r) else 0) +
          (if i = j then a * r else 0) +
          (if j = k then b * (1 - r) else 0) +
          b * r := by
        intro j
        unfold equiWhitener equiMat
        change ((if i = j then a else 0) + b) * (if j = k then 1 else r) = _
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have s1 : (∑ j : Fin D, (if i = j then a else 0) * (if j = k then (1 - r) else 0)) =
          if i = k then a * (1 - r) else 0 := by
        have : ∀ j : Fin D, (if i = j then a else 0) * (if j = k then (1 - r) else 0) =
            if i = j then (if i = k then a * (1 - r) else 0) else 0 := by
          intro j; by_cases h1 : i = j
          · subst h1; by_cases h2 : i = k <;> simp [h2]
          · simp [h1]
        simp [this]
      have s2 : (∑ j : Fin D, if i = j then a * r else 0) = a * r := by
        simp [Finset.sum_ite_eq]
      have s3 : (∑ j : Fin D, if j = k then b * (1 - r) else 0) = b * (1 - r) := by
        simp [Finset.sum_ite_eq']
      have s4 : (∑ _j : Fin D, b * r) = (D : ℝ) * (b * r) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [s1, s2, s3, s4]; ring
    ext i j
    rw [Matrix.mul_apply]
    let α : ℝ := a * (1 - r)
    let β : ℝ := a * r + b * (1 + ((D : ℝ) - 1) * r)
    have hterm2 : ∀ k : Fin D, (equiWhitener D r * equiMat D r) i k * equiWhitener D r k j =
        (if i = k then α else 0) * (if k = j then a else 0) +
        (if i = k then α * b else 0) +
        (if k = j then β * a else 0) +
        β * b := by
      intro k
      rw [hWM i k]
      change ((if i = k then α else 0) + β) * ((if k = j then a else 0) + b) = _
      split_ifs <;> ring
    simp_rw [hterm2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have t1 : (∑ k : Fin D, (if i = k then α else 0) * (if k = j then a else 0)) =
        if i = j then α * a else 0 := by
      have : ∀ k : Fin D, (if i = k then α else 0) * (if k = j then a else 0) =
          if i = k then (if i = j then α * a else 0) else 0 := by
        intro k; by_cases h1 : i = k
        · subst h1; by_cases h2 : i = j <;> simp [h2]
        · simp [h1]
      simp [this]
    have t2 : (∑ k : Fin D, if i = k then α * b else 0) = α * b := by simp [Finset.sum_ite_eq]
    have t3 : (∑ k : Fin D, if k = j then β * a else 0) = β * a := by simp [Finset.sum_ite_eq']
    have t4 : (∑ _k : Fin D, β * b) = (D : ℝ) * (β * b) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [t1, t2, t3, t4]
    have hdiag_val : α * a = 1 := by dsimp only [α]; linarith [ha_sq]
    have hoff_val : α * b + β * a + (D : ℝ) * (β * b) = 0 := by
      have hfactor : α * b + β * a + (D : ℝ) * (β * b) =
          ((a + (D : ℝ) * b) ^ 2 * (1 + ((D : ℝ) - 1) * r) - a ^ 2 * (1 - r)) / (D : ℝ) := by
        dsimp only [α, β]
        field_simp [hD_ne]; ring
      rw [hfactor, hDb, hc_sq, ha_sq, sub_self, zero_div]
    rw [hdiag_val, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij] <;> linarith [hoff_val]
  -- (8) Exact full isotropy matPR (1) = D
  have hpr_id : matPR (equiWhitener D r * equiMat D r * equiWhitener D r) = (D : ℝ) := by
    rw [hWMW]
    unfold matPR matTrace matFrobSq
    have htr1 : ∑ i : Fin D, (1 : Matrix (Fin D) (Fin D) ℝ) i i = (D : ℝ) := by
      simp
    have hfrob1 : ∑ i : Fin D, ∑ j : Fin D, ((1 : Matrix (Fin D) (Fin D) ℝ) i j) ^ 2 = (D : ℝ) := by
      have hrow : ∀ i : Fin D, ∑ j : Fin D, ((1 : Matrix (Fin D) (Fin D) ℝ) i j) ^ 2 = 1 := by
        intro i
        have : ∀ j : Fin D, ((1 : Matrix (Fin D) (Fin D) ℝ) i j) ^ 2 = if i = j then 1 else 0 := by
          intro j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        simp [this]
      simp_rw [hrow]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [htr1, hfrob1]; field_simp [hD_ne]
  exact ⟨hpd, hdiag_ub, hltD, heq1, hsym, hnondiag, hWMW, hpr_id⟩

end UniversalDiagObstruction

/-! ## Part 4: Diagonal-Commutator Off-Diagonal Energy Lower Bound -/

section NonCommutativityBridge

/-- **Theorem 4a (Diagonal-Commutator Off-Diagonal Energy Lower Bound & Pointwise PR Collapse):**
    For any real vector `lam : Fin D → ℝ` and matrix `M : Matrix (Fin D) (Fin D) ℝ`, define
    `comm := Matrix.diagonal lam * M - M * Matrix.diagonal lam`. Then:
    1. Entrywise `comm i j = (lam i - lam j) * M i j` and
       `matFrobSq comm = ∑ i, ∑ j, (lam i - lam j) ^ 2 * (M i j) ^ 2`;
    2. **Simple-spectrum commutativity biconditional:** if `∀ i j, i ≠ j → lam i ≠ lam j`, then
       `comm = 0 ↔ offDiagFrobSq M = 0`;
    3. **Upper bound on commutator / lower bound on off-diagonal energy:** for any spectral diameter
       bound `L : ℝ` satisfying `∀ i j, |lam i - lam j| ≤ L`, `matFrobSq comm ≤ L ^ 2 * offDiagFrobSq M`;
    4. **Non-commuting collapse corollary:** if `0 < L`, `∀ i j, |lam i - lam j| ≤ L`, and
       `comm ≠ 0`, then `0 < matFrobSq comm / L ^ 2`, `matFrobSq comm / L ^ 2 ≤ offDiagFrobSq M`,
       and `0 < offDiagFrobSq M`; AND if additionally `∀ i, 0 < M i i`, then for EVERY strictly
       positive diagonal filter `g > 0`, strictly `matPR (diagCong g M) < diagPR (diagCong g M)`. -/
theorem commutator_diag_frobSq_and_mode_coupling_lower_bound {D : ℕ}
    (lam : Fin D → ℝ) (M : Matrix (Fin D) (Fin D) ℝ) :
    let comm := Matrix.diagonal lam * M - M * Matrix.diagonal lam
    (∀ i j : Fin D, comm i j = (lam i - lam j) * M i j) ∧
    (matFrobSq comm = ∑ i : Fin D, ∑ j : Fin D, (lam i - lam j) ^ 2 * (M i j) ^ 2) ∧
    ((∀ i j : Fin D, i ≠ j → lam i ≠ lam j) → (comm = 0 ↔ offDiagFrobSq M = 0)) ∧
    (∀ L : ℝ, (∀ i j : Fin D, |lam i - lam j| ≤ L) → matFrobSq comm ≤ L ^ 2 * offDiagFrobSq M) ∧
    (∀ L : ℝ, 0 < L → (∀ i j : Fin D, |lam i - lam j| ≤ L) → comm ≠ 0 →
      0 < matFrobSq comm / L ^ 2 ∧
      matFrobSq comm / L ^ 2 ≤ offDiagFrobSq M ∧
      0 < offDiagFrobSq M ∧
      ((∀ i : Fin D, 0 < M i i) →
        ∀ g : Fin D → ℝ, (∀ i : Fin D, 0 < g i) →
          matPR (diagCong g M) < diagPR (diagCong g M))) := by
  intro comm
  have hentry : ∀ i j : Fin D, comm i j = (lam i - lam j) * M i j := by
    intro i j
    dsimp only [comm]
    simp [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hfrob : matFrobSq comm = ∑ i : Fin D, ∑ j : Fin D, (lam i - lam j) ^ 2 * (M i j) ^ 2 := by
    unfold matFrobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hentry i j, mul_pow]
  have hsimple : (∀ i j : Fin D, i ≠ j → lam i ≠ lam j) → (comm = 0 ↔ offDiagFrobSq M = 0) := by
    intro hdist
    constructor
    · intro h0
      unfold offDiagFrobSq
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rfl
      · have hc : comm i j = 0 := by rw [h0]; rfl
        rw [hentry i j] at hc
        have hdiff : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hdist i j hij)
        have hMij : M i j = 0 := (mul_eq_zero.mp hc).resolve_left hdiff
        rw [hMij]; ring
    · intro hoff0
      ext i j
      rw [hentry i j]
      by_cases hij : i = j
      · subst hij; simp
      · have hnot : ¬(∃ a b : Fin D, a ≠ b ∧ M a b ≠ 0) := by
          intro hex
          have hpos := (offDiagFrobSq_pos_iff M).mpr hex
          linarith
        push Not at hnot
        rw [hnot i j hij]; simp
  have hdiam : ∀ L : ℝ, (∀ i j : Fin D, |lam i - lam j| ≤ L) →
      matFrobSq comm ≤ L ^ 2 * offDiagFrobSq M := by
    intro L hL
    rw [hfrob]
    unfold offDiagFrobSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      have hsq : (lam i - lam j) ^ 2 ≤ L ^ 2 := by
        have h1 := hL i j
        have h2 : |lam i - lam j| ^ 2 ≤ L ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs]; exact le_trans h1 (le_abs_self L))
        simpa [sq_abs] using h2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine ⟨hentry, hfrob, hsimple, hdiam, ?_⟩
  intro L hL_pos hL hcomm_ne
  have hcomm_pos : 0 < matFrobSq comm := by
    have hex : ∃ i j : Fin D, comm i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hcomm_ne (Matrix.ext fun i j => hall i j)
    rcases hex with ⟨i0, j0, hc0⟩
    have h0 : 0 < (comm i0 j0) ^ 2 := sq_pos_of_ne_zero hc0
    have h1 : (comm i0 j0) ^ 2 ≤ ∑ j : Fin D, (comm i0 j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (comm i0 j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j0)
    have h2 : (∑ j : Fin D, (comm i0 j) ^ 2) ≤ matFrobSq comm := by
      unfold matFrobSq
      exact Finset.single_le_sum (f := fun i => ∑ j : Fin D, (comm i j) ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i0)
    linarith
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hdiv_pos : 0 < matFrobSq comm / L ^ 2 := div_pos hcomm_pos hL2_pos
  have hdiv_le : matFrobSq comm / L ^ 2 ≤ offDiagFrobSq M := by
    rw [div_le_iff₀ hL2_pos]
    linarith [hdiam L hL]
  have hoff_pos : 0 < offDiagFrobSq M := lt_of_lt_of_le hdiv_pos hdiv_le
  rcases (offDiagFrobSq_pos_iff M).mp hoff_pos with ⟨i0, j0, hij0, hM0⟩
  refine ⟨hdiv_pos, hdiv_le, hoff_pos, ?_⟩
  intro hM g hg
  have hdiag_pos : 0 < diagFrobSq (diagCong g M) := by
    have h0 : 0 < ((diagCong g M) i0 i0) ^ 2 :=
      sq_pos_of_pos (by unfold diagCong; positivity [hg i0, hM i0])
    have hle : ((diagCong g M) i0 i0) ^ 2 ≤ diagFrobSq (diagCong g M) := by
      unfold diagFrobSq
      exact Finset.single_le_sum (f := fun i => ((diagCong g M) i i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
    linarith
  have htr_pos : 0 < matTrace (diagCong g M) := by
    have h0 : 0 < (diagCong g M) i0 i0 := by unfold diagCong; positivity [hg i0, hM i0]
    have hle : (diagCong g M) i0 i0 ≤ matTrace (diagCong g M) := by
      unfold matTrace
      exact Finset.single_le_sum (f := fun i => (diagCong g M) i i)
        (fun i _ => le_of_lt (by unfold diagCong; positivity [hg i, hM i]))
        (Finset.mem_univ i0)
    linarith
  have h1a := (matFrobSq_pythagorean_and_pr_collapse_identity (diagCong g M) hdiag_pos).2.2.2.2
    (ne_of_gt htr_pos)
  exact h1a.mpr ⟨i0, j0, hij0, by
    unfold diagCong; exact mul_ne_zero (mul_ne_zero (ne_of_gt (hg i0)) hM0) (ne_of_gt (hg j0))⟩

end NonCommutativityBridge

/-! ## Part 5: Non-Vacuity Witness (Instantiating Theorems 1a, 1b, 2a, 2b, 3a, 3b, 4a) -/

section NonVacuityWitness

/-- **Theorem 5 (Module 18 Non-Vacuity Witness — Instantiating Theorems 1a–4a):**
    Explicitly instantiates Theorems 1a, 1b, 2a, 2b, 3a, 3b, and 4a with concrete rational values
    visible directly in the statement:
    1. On `M₃ := equiMat 3 (1 / 2)` (Theorems 1a & 1b): `diagPR M₃ = 3`, `offDiagRatio M₃ = 1 / 2`,
       `matPR M₃ = 2 = diagPR M₃ / (1 + offDiagRatio M₃) < diagPR M₃`, plus the 1a strict-collapse
       biconditional.
    2. On non-unit-diagonal `M_s := diagCong ![1, 2, 3] M₃` (Theorems 2a & 2b): `corrMat M_s = M₃`,
       non-identity diagonal whitener `gStar 1 = 1 / 2 ≠ 1`, `diagPR (diagCong gStar M_s) = 3`,
       `matPR (diagCong gStar M_s) = 2 < 3`, plus the 2b biconditional and the 2a simplex-weight
       Hadamard formula on `M₃` at `g = ![1, 2, 3]`.
    3. On `M₅ := equiMat 5 (1 / 2)` (Theorems 3a & 3b — binding dimension-independent ceiling!):
       `M₅` is strictly positive definite, EVERY positive diagonal filter `g > 0` obeys
       `matPR (diagCong g M₅) ≤ 5 / 2` AND strictly `< 1 / (1 / 2)² = 4 < 5 = D` (binding!),
       with literal sharpness `matPR (diagCong (fun _ => 1) M₅) = 5 / 2`; whereas symmetric strictly
       non-diagonal `W₅ := equiWhitener 5 (1 / 2)` (`∀ i ≠ j, W₅ i j < 0`) satisfies
       `W₅ * M₅ * W₅ = 1` and `matPR (W₅ * M₅ * W₅) = 5`.
    4. On `lam := ![1, 2, 3]`, `L = 2`, `M₃` (Theorem 4a): `matFrobSq comm = 3`,
       `offDiagFrobSq M₃ = 3 / 2`, `matFrobSq comm / 2 ^ 2 ≤ offDiagFrobSq M₃`, the simple-spectrum
       biconditional `comm = 0 ↔ offDiagFrobSq M₃ = 0`, and `matPR (diagCong g M₃) < diagPR (diagCong g M₃)`
       for EVERY positive diagonal filter `g > 0`. -/
theorem module18_nonvacuity_witness :
    let M₃ : Matrix (Fin 3) (Fin 3) ℝ := equiMat 3 ((1 : ℝ) / 2)
    let M_s : Matrix (Fin 3) (Fin 3) ℝ := diagCong (![1, 2, 3] : Fin 3 → ℝ) M₃
    let gStar_s : Fin 3 → ℝ := fun i => 1 / Real.sqrt (M_s i i)
    let M₅ : Matrix (Fin 5) (Fin 5) ℝ := equiMat 5 ((1 : ℝ) / 2)
    let lam : Fin 3 → ℝ := ![1, 2, 3]
    let comm := Matrix.diagonal lam * M₃ - M₃ * Matrix.diagonal lam
    -- (1) Exact Pythagorean collapse & 1a biconditional + 1b ceiling on M₃
    (diagPR M₃ = 3 ∧
     offDiagRatio M₃ = (1 : ℝ) / 2 ∧
     matPR M₃ = 2 ∧
     matPR M₃ = diagPR M₃ / (1 + offDiagRatio M₃) ∧
     (matPR M₃ < diagPR M₃ ↔ ∃ i j : Fin 3, i ≠ j ∧ M₃ i j ≠ 0)) ∧
    -- (2) Non-identity diagonal whitener (2b) on non-unit-diagonal M_s + Hadamard formula (2a) at ![1,2,3]
    ((∀ i j : Fin 3, corrMat M_s i j = M₃ i j) ∧
     (∑ i : Fin 3, filterWeights (![1, 2, 3] : Fin 3 → ℝ) M₃ i = 1) ∧
     (matPR M_s = 1 / ∑ i : Fin 3, ∑ j : Fin 3,
        filterWeights (![1, 2, 3] : Fin 3 → ℝ) M₃ i *
        filterWeights (![1, 2, 3] : Fin 3 → ℝ) M₃ j * (corrMat M₃ i j) ^ 2) ∧
     (gStar_s 1 = (1 : ℝ) / 2) ∧
     (diagPR (diagCong gStar_s M_s) = 3) ∧
     (matPR (diagCong gStar_s M_s) = 2) ∧
     (matPR (diagCong gStar_s M_s) < 3 ↔ ∃ i j : Fin 3, i ≠ j ∧ M_s i j ≠ 0)) ∧
    -- (3) Binding dimension-independent ceiling (3a: 1/r² = 4 < 5 = D) + sharp 3b SPD vs strictly non-diagonal cure on M₅
    ((∀ v : Fin 5 → ℝ, v ≠ 0 → 0 < ∑ i : Fin 5, ∑ j : Fin 5, v i * M₅ i j * v j) ∧
     (∀ g : Fin 5 → ℝ, (∀ i : Fin 5, 0 < g i) →
       matPR (diagCong g M₅) ≤ (5 : ℝ) / 2 ∧ matPR (diagCong g M₅) < 4) ∧
     ((4 : ℝ) < 5) ∧
     (matPR (diagCong (fun _ => 1) M₅) = (5 : ℝ) / 2) ∧
     (∀ i j : Fin 5, i ≠ j → equiWhitener 5 ((1 : ℝ) / 2) i j < 0) ∧
     (equiWhitener 5 ((1 : ℝ) / 2) * M₅ * equiWhitener 5 ((1 : ℝ) / 2) = 1) ∧
     (matPR (equiWhitener 5 ((1 : ℝ) / 2) * M₅ * equiWhitener 5 ((1 : ℝ) / 2)) = 5)) ∧
    -- (4) Non-commuting commutator lower bound + simple-spectrum biconditional (4a)
    (matFrobSq comm = 3 ∧
     offDiagFrobSq M₃ = (3 : ℝ) / 2 ∧
     matFrobSq comm / (2 : ℝ) ^ 2 ≤ offDiagFrobSq M₃ ∧
     (comm = 0 ↔ offDiagFrobSq M₃ = 0) ∧
     (∀ g : Fin 3 → ℝ, (∀ i : Fin 3, 0 < g i) →
       matPR (diagCong g M₃) < diagPR (diagCong g M₃))) := by
  intro M₃ M_s gStar_s M₅ lam comm
  have hM₃_diag : ∀ i : Fin 3, 0 < M₃ i i := by intro i; dsimp only [M₃]; unfold equiMat; simp
  have hg123 : ∀ i : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hM_s_diag : ∀ i : Fin 3, 0 < M_s i i := by
    intro i; dsimp only [M_s]; unfold diagCong
    have h1 := hg123 i; have h2 := hM₃_diag i; positivity
  have hM₅_diag : ∀ i : Fin 5, 0 < M₅ i i := by intro i; dsimp only [M₅]; unfold equiMat; simp
  have h3b₃ := equicorrelated_spd_vs_nondiag_whitening_cure (D := 3) (by omega) ((1 : ℝ) / 2)
    (by norm_num) (by norm_num)
  have h3b₅ := equicorrelated_spd_vs_nondiag_whitening_cure (D := 5) (by omega) ((1 : ℝ) / 2)
    (by norm_num) (by norm_num)
  have hdiag_frob : diagFrobSq M₃ = 3 := by
    unfold diagFrobSq; dsimp only [M₃]; unfold equiMat; simp
  have hoff_frob : offDiagFrobSq M₃ = (3 : ℝ) / 2 := by
    unfold offDiagFrobSq; dsimp only [M₃]; unfold equiMat
    simp [Fin.sum_univ_three]; norm_num
  have htr₃ : matTrace M₃ = 3 := by
    unfold matTrace; dsimp only [M₃]; unfold equiMat; simp
  have h1a := matFrobSq_pythagorean_and_pr_collapse_identity M₃ (by rw [hdiag_frob]; norm_num)
  have h1b := diagPR_le_dim_and_matPR_ceiling M₃ (by rw [hdiag_frob]; norm_num)
  have hdpr3 : diagPR M₃ = 3 := by
    have := h1b.2.2 ⟨1, by norm_num, fun i => by dsimp only [M₃]; unfold equiMat; simp⟩
    norm_num at this; exact this
  have hratio : offDiagRatio M₃ = (1 : ℝ) / 2 := by
    unfold offDiagRatio; rw [hoff_frob, hdiag_frob]; norm_num
  have hmpr2 : matPR M₃ = 2 := by
    have hcong1 : diagCong (fun _ => 1) M₃ = M₃ := by ext i j; unfold diagCong; ring
    have h := h3b₃.2.2.2.1
    change matPR (diagCong (fun _ => 1) M₃) = _ at h
    rw [hcong1] at h; norm_num at h; exact h
  have h2a := diagFilter_preserves_corrMat_and_hadamard_pr (by omega : 0 < 3) M₃ hM₃_diag
    (![1, 2, 3] : Fin 3 → ℝ) hg123
  have h2b_s := diagWhitening_exact_pr_value (by omega : 0 < 3) M_s hM_s_diag
  have hcorrM₃ : ∀ i j : Fin 3, corrMat M₃ i j = M₃ i j := by
    intro i j; unfold corrMat; dsimp only [M₃]; unfold equiMat; simp
  have hcorrM_s : ∀ i j : Fin 3, corrMat M_s i j = M₃ i j := fun i j =>
    (h2a.1 i j).trans (hcorrM₃ i j)
  have hcorrM₅ : ∀ i j : Fin 5, corrMat M₅ i j = M₅ i j := by
    intro i j; unfold corrMat; dsimp only [M₅]; unfold equiMat; simp
  have hgStar1 : gStar_s 1 = (1 : ℝ) / 2 := by
    dsimp only [gStar_s, M_s, M₃]; unfold diagCong equiMat
    norm_num
  have h4a := commutator_diag_frobSq_and_mode_coupling_lower_bound lam M₃
  have hcomm_frob : matFrobSq comm = 3 := by
    rw [h4a.2.1]
    dsimp only [lam, M₃]; unfold equiMat
    simp [Fin.sum_univ_three]; norm_num
  have hL : ∀ i j : Fin 3, |lam i - lam j| ≤ (2 : ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [lam] <;> norm_num
  have hdist_lam : ∀ i j : Fin 3, i ≠ j → lam i ≠ lam j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hcomm_ne : comm ≠ 0 := by
    intro h0
    have h01 : (Matrix.diagonal lam * M₃ - M₃ * Matrix.diagonal lam) 0 1 = 0 := by
      change comm 0 1 = 0; rw [h0]; rfl
    have he := h4a.1 0 1
    rw [he] at h01
    dsimp only [lam, M₃] at h01; unfold equiMat at h01
    norm_num at h01
  have h4a_cor := h4a.2.2.2.2 2 (by norm_num) hL hcomm_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hdpr3, hratio, hmpr2, h1a.2.2.1, h1a.2.2.2.2 (by rw [htr₃]; norm_num)⟩
  · refine ⟨hcorrM_s, h2a.2.2.2.1, h2a.2.2.2.2, hgStar1, ?_, ?_, ?_⟩
    · simpa [gStar_s] using h2b_s.2.1
    · rw [h2b_s.2.2.1]
      have hR : ∑ i : Fin 3, ∑ j : Fin 3, (corrMat M_s i j) ^ 2 = (9 : ℝ) / 2 := by
        simp_rw [hcorrM_s]; dsimp only [M₃]; unfold equiMat
        simp [Fin.sum_univ_three]; norm_num
      rw [hR]; norm_num
    · simpa [gStar_s] using h2b_s.2.2.2
  · refine ⟨h3b₅.1, ?_, by norm_num, ?_, h3b₅.2.2.2.2.2.1, h3b₅.2.2.2.2.2.2.1,
        by simpa [M₅] using h3b₅.2.2.2.2.2.2.2⟩
    · intro g hg
      have h3a := universal_diagFilter_pr_obstruction (by omega : 0 < 5) M₅ hM₅_diag
        ((1 : ℝ) / 2) (by norm_num) (fun i j hij => by
          rw [hcorrM₅ i j]; dsimp only [M₅]; unfold equiMat; rw [if_neg hij]) g hg
      have hle : matPR (diagCong g M₅) ≤ (5 : ℝ) / 2 := by
        have h := h3a.1; norm_num at h; exact h
      have hlt4 : matPR (diagCong g M₅) < 4 := by
        have h := h3a.2 (by norm_num) (by norm_num); norm_num at h; exact h
      exact ⟨hle, hlt4⟩
    · have h := h3b₅.2.2.2.1; norm_num at h; exact h
  · exact ⟨hcomm_frob, hoff_frob, h4a_cor.2.1, h4a.2.2.1 hdist_lam, h4a_cor.2.2.2 hM₃_diag⟩

end NonVacuityWitness

/-! ## Registered Foundation Nodes (Module 18 — 8 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_matFrobSq_pythagorean_and_pr_collapse_identity : NodeMeta :=
  { decl := ``matFrobSq_pythagorean_and_pr_collapse_identity,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "PYTHAGOREAN OFF-DIAGONAL PARTICIPATION-RATIO COLLAPSE IDENTITY: for any D×D real matrix C with diagFrobSq C > 0, matFrobSq C = diagFrobSq C + offDiagFrobSq C and matPR C = diagPR C / (1 + offDiagRatio C) ≤ diagPR C, with strict collapse iff ∃ i ≠ j, C i j ≠ 0 whenever matTrace C ≠ 0",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 1)" }

def node_diagPR_le_dim_and_matPR_ceiling : NodeMeta :=
  { decl := ``diagPR_le_dim_and_matPR_ceiling,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "CAUCHY-SCHWARZ DIAGONAL PR BOUND & OFF-DIAGONAL PENALIZED CEILING: diagPR C ≤ D and matPR C ≤ D / (1 + offDiagRatio C) for any matrix with diagFrobSq C > 0, with diagPR C = D on constant nonzero diagonals",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 1)" }

def node_diagFilter_preserves_corrMat_and_hadamard_pr : NodeMeta :=
  { decl := ``diagFilter_preserves_corrMat_and_hadamard_pr,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FILTER-INVARIANT MODE-CORRELATION MATRIX & HADAMARD-SQUARE PR FORMULA: for 0 < D, any matrix M with strictly positive diagonal (∀ i, 0 < M i i), and any positive diagonal filter g > 0, corrMat (diagCong g M) = corrMat M identically and matPR (diagCong g M) = 1 / ∑_{i,j} w_i w_j (corrMat M i j)^2 on positive simplex weights w",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 2)" }

def node_diagWhitening_exact_pr_value : NodeMeta :=
  { decl := ``diagWhitening_exact_pr_value,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "EXACT DIAGONAL-WHITENING PR VALUE: for 0 < D and any matrix M with strictly positive diagonal (∀ i, 0 < M i i), setting gStar i = 1 / √(M i i) yields unit diagonal and diagPR = D, with matPR = D^2 / ∑_{i,j} (corrMat M i j)^2 strictly < D iff M has a nonzero off-diagonal entry",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 2)" }

def node_universal_diagFilter_pr_obstruction : NodeMeta :=
  { decl := ``universal_diagFilter_pr_obstruction,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "UNIVERSAL DIAGONAL-FILTER PR OBSTRUCTION: for 0 < D and any matrix M with strictly positive diagonal (∀ i, 0 < M i i) whose off-diagonal correlations satisfy r^2 ≤ (corrMat M i j)^2 (r^2 ≤ 1), EVERY positive diagonal filter g > 0 obeys matPR (diagCong g M) ≤ D / (1 + (D - 1) r^2), and strictly < 1 / r^2 whenever 0 < r^2 < 1 regardless of D",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 3)" }

def node_equicorrelated_spd_vs_nondiag_whitening_cure : NodeMeta :=
  { decl := ``equicorrelated_spd_vs_nondiag_whitening_cure,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "STRICTLY POSITIVE DEFINITE EQUICORRELATED FAMILY — SHARP DIAGONAL CEILING VS. STRICTLY NON-DIAGONAL WHITENING CURE: for D ≥ 2 and 0 < r < 1, equiMat D r has strictly positive definite quadratic form yet obeys matPR (diagCong g M) ≤ D / (1 + (D - 1) r^2) < D (attained at g ≡ 1), whereas closed-form symmetric strictly non-diagonal W = equiWhitener D r (W i j < 0 for i ≠ j) satisfies W * M * W = 1 and restores matPR = D",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 3)" }

def node_commutator_diag_frobSq_and_mode_coupling_lower_bound : NodeMeta :=
  { decl := ``commutator_diag_frobSq_and_mode_coupling_lower_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "DIAGONAL-COMMUTATOR OFF-DIAGONAL ENERGY LOWER BOUND: for comm = [diag(lam), M], proves matFrobSq comm = ∑ (lam_i - lam_j)^2 M_{ij}^2 ≤ L^2 * offDiagFrobSq M (and comm = 0 ↔ offDiagFrobSq M = 0 on simple spectrum); hence comm ≠ 0 forces 0 < matFrobSq comm / L^2 ≤ offDiagFrobSq M, and for M with strictly positive diagonal (∀ i, 0 < M i i) forces matPR (diagCong g M) < diagPR (diagCong g M) for every positive diagonal filter g > 0",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 4)" }

def node_module18_nonvacuity_witness : NodeMeta :=
  { decl := ``module18_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODULE 18 NON-VACUITY WITNESS (THEOREMS 1a–4a): witnesses Pythagorean collapse & 1a biconditional on M₃ = equiMat 3 (1/2), non-identity diagonal whitener gStar 1 = 1/2 on M_s = diagCong ![1,2,3] M₃ & 2a/2b formulas, binding dimension-independent ceiling ≤ 5/2 < 4 < 5 = D vs strictly non-diagonal whitener W₅ * M₅ * W₅ = 1 (matPR = 5) on M₅ = equiMat 5 (1/2), and commutator matFrobSq = 3 forcing matPR < diagPR for every positive diagonal filter",
    paper := "Foundation/Rung0_Substrate/OutOfSampleSpectralTransferLaws.lean (Module 18, Part 5)" }

end RegisteredNodes

end Foundation.Rung0.OutOfSampleSpectralTransfer

#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.matFrobSq_pythagorean_and_pr_collapse_identity
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.diagPR_le_dim_and_matPR_ceiling
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.diagFilter_preserves_corrMat_and_hadamard_pr
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.diagWhitening_exact_pr_value
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.universal_diagFilter_pr_obstruction
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.equicorrelated_spd_vs_nondiag_whitening_cure
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.commutator_diag_frobSq_and_mode_coupling_lower_bound
#print axioms Foundation.Rung0.OutOfSampleSpectralTransfer.module18_nonvacuity_witness
