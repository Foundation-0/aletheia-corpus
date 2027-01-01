import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import GenesisRiemann.Stage12AnalyticBounds

/-!
# Stage 4, Step 1.1 & Step 2.3 Operator-Algebraic & Concavity Theorems

Complete, zero-`sorry` Lean 4.33.1 + Mathlib4 formalization of core structural operator identities
from `Poincare_Spectral_Gap_Progress_Log.md` (Stage 4, Step 1.1, and Step 2.3):
  1. `volterra_matrix_canonical_commutator` (`Stage 4` Thm. 4.1):
     For the finite divisor-poset matrix `A_N(γ)_{a,b} = (a/b)^{-γ} · 1_{b ∣ a}` (`1 ≤ a, b ≤ N`)
     and diagonal log-position operator `M_ln = diag(ln 1, ..., ln N)`, entrywise
     `∂_γ A_N(γ) + [M_ln, A_N(γ)] = 0`.
  2. `congruence_positivity_equiv` (`Stage 4` Thm. 4.2):
     Invertible congruence `X ↦ D^* X D` preserves quadratic-form positivity identically.
  3. `concaveOn_sInf_family` & `chord_floor_of_concaveOn` (`Step 1.1` Thm. F1.3 & Cor. F1.3a):
     Pointwise infimum of concave Rayleigh quotients is concave, yielding the exact linear chord
     positivity floor `λ(σ) ≥ (σ / σ_*) · λ(σ_*) > 0` on `(0, σ_*]`.
  4. `cayley_schur_defect_identity` (`Step 2.3` Thm. F2.9):
     For any complex `n × n` matrix `K` with `R = (1 + K)⁻¹` and Cayley transform
     `S = (1 - K) * R`, the exact Defect-Regularization Identity
     `1 - Sᴴ * S = 2 • (Rᴴ * (K + Kᴴ) * R)` holds identically!
-/

namespace GenesisRiemann.Stage4Volterra

open Matrix Real Complex Set

/-- Finite `N × N` divisor-poset Volterra matrix `A_N(γ)` indexed by `Fin N` (representing `1..N`). -/
noncomputable def volterraMat (N : ℕ) (gamma : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    let a : ℕ := i.1 + 1
    let b : ℕ := j.1 + 1
    if b ∣ a then ((a : ℝ) / (b : ℝ)) ^ (-gamma) else 0

/-- Diagonal log-position operator `(M_ln)_{i,j} = (ln (i + 1)) · δ_{i,j}`. -/
noncomputable def logPosMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N => Real.log ((i.1 + 1 : ℕ) : ℝ))

/-- Entrywise commutator `[M_ln, A_N(γ)]_{i,j} = (ln(i+1) - ln(j+1)) · A_N(γ)_{i,j}`. -/
lemma logPos_commutator_apply (N : ℕ) (gamma : ℝ) (i j : Fin N) :
    (logPosMat N * volterraMat N gamma - volterraMat N gamma * logPosMat N) i j =
      (Real.log ((i.1 + 1 : ℕ) : ℝ) - Real.log ((j.1 + 1 : ℕ) : ℝ)) * volterraMat N gamma i j := by
  simp only [Matrix.sub_apply, logPosMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- **Stage 4 Theorem 4.1 — Exact Matrix Canonical Commutator `∂_γ A_N(γ) + [M_ln, A_N(γ)] = 0`:**
For every `N ≥ 1`, every `(i, j) : Fin N × Fin N`, and every `γ : ℝ`,
`HasDerivAt (fun g => A_N(g)_{i,j}) (-[M_ln, A_N(γ)]_{i,j}) γ`. -/
theorem volterra_matrix_canonical_commutator (N : ℕ) (gamma : ℝ) (i j : Fin N) :
    HasDerivAt (fun g : ℝ => volterraMat N g i j)
      (-((logPosMat N * volterraMat N gamma - volterraMat N gamma * logPosMat N) i j)) gamma := by
  rw [logPos_commutator_apply]
  unfold volterraMat
  dsimp only
  split_ifs with hdvd
  · have ha : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
    exact GenesisRiemann.Stage12Analytic.volterra_entry_hasDerivAt_commutator ha hb gamma
  · simpa using (hasDerivAt_const gamma (0 : ℝ))

/-- **Stage 4 Theorem 4.2 — Invertible Congruence Positivity Invariance:**
If `D` is a bijection on the state space (such as the real exponential gauge shift `e^{σ M_u}`),
quadratic-form positivity of `q(D f)` for all `f` is equivalent to positivity of `q(g)` for all `g`. -/
theorem congruence_positivity_equiv {α : Type*} (D : α ≃ α) (q : α → ℝ) :
    (∀ f, 0 ≤ q (D f)) ↔ (∀ g, 0 ≤ q g) := by
  constructor
  · intro h g
    simpa using h (D.symm g)
  · intro h f
    exact h (D f)

/-- **Step 1.1 Theorem F1.3 — Infimum of Concave Quadratic Forms Is Concave:**
If for every trial state `f ∈ S`, the Rayleigh quotient `σ ↦ q σ f` is concave on a convex set `I`,
and the infimum exists (is bounded below on `S`), then `σ ↦ inf_{f ∈ S} q σ f` is concave on `I`. -/
theorem concaveOn_sInf_family {ι : Type*} {I : Set ℝ} (hI : Convex ℝ I)
    {S : Set ι} (hS : S.Nonempty) (q : ℝ → ι → ℝ)
    (hconc : ∀ f ∈ S, ConcaveOn ℝ I (fun σ => q σ f))
    (hbdd : ∀ σ ∈ I, BddBelow ((fun f => q σ f) '' S)) :
    ConcaveOn ℝ I (fun σ => sInf ((fun f => q σ f) '' S)) := by
  refine ⟨hI, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ I := hI hx hy ha hb hab
  have hne_xy : ((fun f => q (a • x + b • y) f) '' S).Nonempty := hS.image _
  refine le_csInf hne_xy ?_
  rintro _ ⟨f, hf, rfl⟩
  have hfx : sInf ((fun g => q x g) '' S) ≤ q x f :=
    csInf_le (hbdd x hx) ⟨f, hf, rfl⟩
  have hfy : sInf ((fun g => q y g) '' S) ≤ q y f :=
    csInf_le (hbdd y hy) ⟨f, hf, rfl⟩
  have hcf := (hconc f hf).2 hx hy ha hb hab
  have hlin : a • sInf ((fun g => q x g) '' S) + b • sInf ((fun g => q y g) '' S) ≤
      a • q x f + b • q y f := by
    simp only [smul_eq_mul]
    nlinarith
  exact le_trans hlin hcf

/-- **Step 1.1 Corollary F1.3a — Unconditional Linear Chord Positivity Floor:**
If `λ` is concave on `[0, σ_*]` with `σ_* > 0`, `λ(0) ≥ 0`, and `λ(σ_*) > 0`, then for every
`σ ∈ (0, σ_*]`, `λ(σ) ≥ (σ / σ_*) · λ(σ_*) > 0`. -/
theorem chord_floor_of_concaveOn {lam : ℝ → ℝ} {s_star s : ℝ}
    (hs_star : 0 < s_star) (hconc : ConcaveOn ℝ (Icc 0 s_star) lam)
    (h0 : 0 ≤ lam 0) (hs_pos : 0 < lam s_star)
    (hs_lo : 0 < s) (hs_hi : s ≤ s_star) :
    0 < (s / s_star) * lam s_star ∧ (s / s_star) * lam s_star ≤ lam s := by
  have hpos : 0 < (s / s_star) * lam s_star := mul_pos (div_pos hs_lo hs_star) hs_pos
  refine ⟨hpos, ?_⟩
  set b : ℝ := s / s_star
  set a : ℝ := 1 - b
  have hb0 : 0 ≤ b := (div_pos hs_lo hs_star).le
  have hb1 : b ≤ 1 := (div_le_one hs_star).mpr hs_hi
  have ha0 : 0 ≤ a := by linarith
  have hab : a + b = 1 := by ring
  have hpt : a • (0 : ℝ) + b • s_star = s := by
    simp only [smul_eq_mul, b]
    field_simp [hs_star.ne']
    ring
  have h0mem : (0 : ℝ) ∈ Icc 0 s_star := ⟨le_rfl, hs_star.le⟩
  have hsmem : s_star ∈ Icc 0 s_star := ⟨hs_star.le, le_rfl⟩
  have hcv := hconc.2 h0mem hsmem ha0 hb0 hab
  rw [hpt] at hcv
  simp only [smul_eq_mul] at hcv
  nlinarith

/-- **Step 2.3 Theorem F2.9 — Exact Cayley–Schur Defect-Regularization Identity:**
For any complex `n × n` matrices `K` and `R` satisfying `(1 + K) * R = 1`,
with Cayley–Schur transform `S = (1 - K) * R`, the defect operator satisfies identically:
`1 - Sᴴ * S = (2 : ℂ) • (Rᴴ * (K + Kᴴ) * R)`. -/
theorem cayley_schur_defect_identity {n : Type*} [Fintype n] [DecidableEq n]
    (K R : Matrix n n ℂ)
    (hKR : (1 + K) * R = 1) :
    let S : Matrix n n ℂ := (1 - K) * R
    1 - Sᴴ * S = (2 : ℂ) • (Rᴴ * (K + Kᴴ) * R) := by
  intro S
  have h1 : Rᴴ * (1 + Kᴴ) = 1 := by
    have := congrArg Matrix.conjTranspose hKR
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one] using this
  -- Expand 1 - Sᴴ * S = Rᴴ * ((1 + Kᴴ) * (1 + K) - (1 - Kᴴ) * (1 - K)) * R
  have hI : (1 : Matrix n n ℂ) = Rᴴ * ((1 + Kᴴ) * (1 + K)) * R := by
    calc
      (1 : Matrix n n ℂ) = 1 * 1 := by rw [one_mul]
      _ = (Rᴴ * (1 + Kᴴ)) * ((1 + K) * R) := by rw [h1, hKR]
      _ = Rᴴ * ((1 + Kᴴ) * (1 + K)) * R := by simp only [Matrix.mul_assoc]
  have hSS : Sᴴ * S = Rᴴ * ((1 - Kᴴ) * (1 - K)) * R := by
    dsimp only [S]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
  rw [hI, hSS]
  have hdiff : (1 + Kᴴ) * (1 + K) - (1 - Kᴴ) * (1 - K) = (2 : ℂ) • (K + Kᴴ) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, two_smul]
    abel
  calc
    Rᴴ * ((1 + Kᴴ) * (1 + K)) * R - Rᴴ * ((1 - Kᴴ) * (1 - K)) * R
        = Rᴴ * ((1 + Kᴴ) * (1 + K) - (1 - Kᴴ) * (1 - K)) * R := by
            rw [← sub_mul, ← mul_sub]
    _ = Rᴴ * ((2 : ℂ) • (K + Kᴴ)) * R := by rw [hdiff]
    _ = (2 : ℂ) • (Rᴴ * (K + Kᴴ) * R) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]

end GenesisRiemann.Stage4Volterra
