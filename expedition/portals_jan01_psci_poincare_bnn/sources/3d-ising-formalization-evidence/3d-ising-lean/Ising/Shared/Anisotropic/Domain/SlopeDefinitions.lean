import Ising.Shared.Strips.Slices.StripLimit
import Ising.Shared.Analysis.PowerSeries.MvLogCoeffBound

/-!
# The analytic proof of the slope identity (Lemma `aniso:rationality`): definitions

Combined manuscript, proof of Lemma `aniso:rationality`, third paragraph (the resolvent
argument). The paper takes the transfer matrix `T` of an open `L × M` cross-section, notes that
`T` is the rank-one projection onto the empty state at `(q, y₁, y₂) = 0`, and on a small closed
polydisc uses the Riesz projection `Π` of the eigenvalue `λ` near `1` to write
`log Z_N = N Λ + log a + E_N` with `Λ = log λ`, `a = ⟨∅|Π|∅⟩` and `|E_N| ≤ C' (2/7)^N`.

This file fixes the objects. All of them are canonical (no choice):

* `combRZ_opNorm A`: the `ℓ∞` operator norm (maximal absolute row sum) of a square complex
  matrix; this is the norm in which "small polydisc" is quantified (`‖T - |e⟩⟨e|‖ ≤ 1/64`).
* `combRZ_res T ξ = (ξ - T)⁻¹`: the resolvent.
* `combRZ_riesz T`: the Riesz projection, literally the contour integral
  `(2πi)⁻¹ ∮_{|ξ - 1| = 1/4} (ξ - T)⁻¹ dξ`, entry by entry.
* `combRZ_eig T = tr (T Π)`: the eigenvalue of `T` in the disc `|ξ - 1| < 1/8` (for a rank-one
  `Π` with `T Π = λ Π` this is `λ`).
* `combRZ_amp T e = Π e e`: the amplitude `a = ⟨e|Π|e⟩`.
* `combRZ_rho T e N = Z_N / (a λ^N) - 1` with `Z_N = (T^N) e e`, and
  `combRZ_err T e N = Log (1 + ρ_N)`: the error term `E_N`.
* `combRZ_T W W' p`: the complex transfer matrix of the `W × W'` cross-section at the point
  `p = (x, y, z)` (library variables; `q = x²`), indexed by the subsets of the cross-section,
  with entries the values of the library's `transferKernel`; `combRZ_vac` is the empty state.
* `combRZ_good W W' p`: `‖T(p) - |∅⟩⟨∅|‖ ≤ 1/64`, the quantitative form of "small polydisc".
* `combRZ_homEval F p d`: the value at `p` of the homogeneous component of degree `d` of a
  formal series `F`; `combRZ_lineCoeff g p d`: the `d`-th Taylor coefficient at `t = 0` of
  `t ↦ g (t p)`.
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

noncomputable section

namespace Ising3D

/-! ### Generic matrices -/

/-- The `ℓ∞` operator norm of a square complex matrix: the maximal absolute row sum
`max_i Σ_j |A i j|` (Mathlib's `Matrix.linftyOpNormedAddCommGroup` norm, frozen in a definition so
that statements do not depend on which matrix norm instance is in scope). -/
def combRZ_opNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ := ‖A‖

/-- `combRZ_opNorm` is the norm of the scoped instance `Matrix.Norms.Operator`. -/
theorem combRZ_opNorm_eq_norm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    combRZ_opNorm A = ‖A‖ := rfl

/-- The `ℓ∞` operator norm is nonnegative. -/
theorem combRZ_opNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ combRZ_opNorm A := norm_nonneg A

/-- Every entry is bounded by the `ℓ∞` operator norm. -/
theorem combRZ_norm_apply_le_opNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ combRZ_opNorm A := Matrix.norm_apply_le_linfty_opNorm A i j

/-- The `ℓ∞` operator norm is at most `r` exactly when every absolute row sum is. -/
theorem combRZ_opNorm_le_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) {r : ℝ} (hr : 0 ≤ r) :
    combRZ_opNorm A ≤ r ↔ ∀ i, ∑ j, ‖A i j‖ ≤ r := by
  rw [combRZ_opNorm, Matrix.linfty_opNorm_def]
  lift r to NNReal using hr
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  constructor
  · intro h i
    have h' := h i (Finset.mem_univ i)
    rw [← NNReal.coe_le_coe] at h'
    simpa using h'
  · intro h i _
    rw [← NNReal.coe_le_coe]
    simpa using h i

/-- The resolvent `(ξ - T)⁻¹` of a square complex matrix (the zero matrix where `ξ - T` is not
invertible). -/
def combRZ_res {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (ξ : ℂ) :
    Matrix ι ι ℂ := (ξ • (1 : Matrix ι ι ℂ) - T)⁻¹

/-- The Riesz projection of the disc `|ξ - 1| < 1/4`, literally as in the paper: the contour
integral `Π = (2πi)⁻¹ ∮_{|ξ - 1| = 1/4} (ξ - T)⁻¹ dξ`, taken entry by entry. -/
def combRZ_riesz {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ξ in C((1 : ℂ), 1 / 4), combRZ_res T ξ i j

/-- The entries of the Riesz projection. -/
theorem combRZ_riesz_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (i j : ι) :
    combRZ_riesz T i j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ξ in C((1 : ℂ), 1 / 4), combRZ_res T ξ i j := rfl

/-- The eigenvalue `λ = tr (T Π)` carried by the Riesz projection `Π` (for a rank-one `Π` with
`T Π = λ Π` and `tr Π = 1` this is the eigenvalue `λ`). -/
def combRZ_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) : ℂ :=
  Matrix.trace (T * combRZ_riesz T)

/-- The amplitude `a = ⟨e|Π|e⟩` of the state `e` in the Riesz projection. -/
def combRZ_amp {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (e : ι) : ℂ :=
  combRZ_riesz T e e

/-- The relative remainder `ρ_N = Z_N / (a λ^N) - 1`, where `Z_N = ⟨e|T^N|e⟩`. -/
def combRZ_rho {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (e : ι) (N : ℕ) : ℂ :=
  (T ^ N) e e / (combRZ_amp T e * combRZ_eig T ^ N) - 1

/-- The error term `E_N = Log (1 + ρ_N)` of `log Z_N = N Λ + log a + E_N` (principal
logarithm; `|ρ_N| ≤ 1/2` on the polydisc). -/
def combRZ_err {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (e : ι) (N : ℕ) : ℂ :=
  Complex.log (1 + combRZ_rho T e N)

/-! ### The strips -/

/-- The states of the transfer matrix: the subsets of the cross-section `W × W'`. -/
abbrev combRZ_idx (W W' : ℕ) : Type := ↥(crossSection W W').powerset

/-- The empty state `∅` (the vacuum). -/
def combRZ_vac (W W' : ℕ) : combRZ_idx W W' := ⟨∅, Finset.empty_mem_powerset _⟩

/-- The complex transfer matrix of the `W × W'` cross-section at the point `p = (x, y, z)`:
`T S' S` is the value at `p` of the library's `transferKernel W W' S' S`
(`= sourcePoly (S ∆ S') · x^{|S|}`), so that `stripVec (L + 1) = T · stripVec L` after
evaluation and `Z_N = (T^N) ∅ ∅`. -/
def combRZ_T (W W' : ℕ) (p : Fin 3 → ℂ) : Matrix (combRZ_idx W W') (combRZ_idx W W') ℂ :=
  Matrix.of fun S' S ↦ MvPolynomial.aeval p (transferKernel W W' S'.1 S.1)

/-- The entries of the complex transfer matrix. -/
theorem combRZ_T_apply (W W' : ℕ) (p : Fin 3 → ℂ) (S' S : combRZ_idx W W') :
    combRZ_T W W' p S' S = MvPolynomial.aeval p (transferKernel W W' S'.1 S.1) := rfl

/-- The point `p` is good: the transfer matrix at `p` is within `1/64` of the rank-one projection
`|∅⟩⟨∅|` in the `ℓ∞` operator norm (the quantitative form of "`p` lies in a sufficiently small
closed polydisc"; `combRZ_exists_radius` provides the polydisc). -/
def combRZ_good (W W' : ℕ) (p : Fin 3 → ℂ) : Prop :=
  combRZ_opNorm (combRZ_T W W' p -
    Matrix.single (combRZ_vac W W') (combRZ_vac W W') 1) ≤ 1 / 64

/-- The analytic eigenvalue `λ_{W,W'}(p)` of the strip. -/
def combRZ_stripEig (W W' : ℕ) (p : Fin 3 → ℂ) : ℂ := combRZ_eig (combRZ_T W W' p)

/-- `Λ_{W,W'}(p) = Log λ_{W,W'}(p)` (principal logarithm; `|λ - 1| < 1/8` on the polydisc, so
this is the branch that is continuous on the polydisc and vanishes at the origin). -/
def combRZ_stripLog (W W' : ℕ) (p : Fin 3 → ℂ) : ℂ := Complex.log (combRZ_stripEig W W' p)

/-- `log a(p)` for the amplitude `a = ⟨∅|Π|∅⟩` of the strip (principal logarithm;
`|a - 1| < 1/2` on the polydisc). -/
def combRZ_stripLogAmp (W W' : ℕ) (p : Fin 3 → ℂ) : ℂ :=
  Complex.log (combRZ_amp (combRZ_T W W' p) (combRZ_vac W W'))

/-- The error term `E_N(p)` of the strip. -/
def combRZ_stripErr (W W' N : ℕ) (p : Fin 3 → ℂ) : ℂ :=
  combRZ_err (combRZ_T W W' p) (combRZ_vac W W') N

/-! ### Taylor coefficients along complex lines -/

/-- The value at `p` of the homogeneous component of degree `d` of a formal series `F`:
`Σ_{|n| = d} [x^n] F · p^n` (the shape of the library's `coeff_subst_lineSubst`). -/
def combRZ_homEval (F : MvPowerSeries (Fin 3) ℚ) (p : Fin 3 → ℂ) (d : ℕ) : ℂ :=
  ∑ n ∈ Finset.univ.finsuppAntidiag d, ((MvPowerSeries.coeff n F : ℚ) : ℂ) * ∏ i, p i ^ n i

/-- The `d`-th Taylor coefficient at `t = 0` of the restriction `t ↦ g (t p)` of `g` to the
complex line through the origin with direction `p`. -/
def combRZ_lineCoeff (g : (Fin 3 → ℂ) → ℂ) (p : Fin 3 → ℂ) (d : ℕ) : ℂ :=
  iteratedDeriv d (fun t : ℂ ↦ g (t • p)) 0 / (d.factorial : ℂ)

end Ising3D
