import Ising.PaperII.Moments.Heights.Definitions
import Ising.PaperII.Pressure.TreeExpansion.Occ
import Ising.PaperII.Virial.Shells.Bulk
import Ising.PaperII.Numerics.TreeBounds.Tree
import Ising.PaperII.Numerics.TreeBounds.Cauchy
import Ising.PaperII.Numerics.TreeBounds.Numeric

/-!
# Order-34 speed-up S4: the coefficient bound and five CRT primes at order 34 (II.7, II.8)

Statements from the design of 17 December 2026
(`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`, `PLAN.md` section 3): a
sharper tree-graph bound on the moment polynomials whose coefficient bound shows that five CRT
primes suffice for the order-34 computation of the hand-off repository.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- The same bound for the moment polynomial on the unit circle: `|G_m(y)| ≤ Maj_m(|y - 1|)` for
`|y| = 1` (`p2K_G_eq_Hocc` on the torus of side `2m + 2`, `|y⁻¹ - 1| = |y - 1|`). -/
theorem bnd_G_norm_le (m : ℕ) (hm : 1 ≤ m) (y : ℂ) (hy : ‖y‖ = 1) :
    ‖aeval y (exAE_q m)‖ ≤ aeval (‖y - 1‖ : ℝ) (bnd_maj m) := by
  have : NeZero (2 * m + 2) := ⟨by omega⟩
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy
  have h := p2K_G_eq_Hocc (2 * m + 2) (by omega) m hm (by omega) y hy0
  have hinv : ‖y⁻¹ - 1‖ = ‖y - 1‖ := by
    rw [show y⁻¹ - 1 = (1 - y) / y by field_simp, norm_div, hy, div_one, norm_sub_rev]
  have hle := bnd_treebound_parity (2 * m + 2) (by omega) ⟨m + 1, by ring⟩ y⁻¹
    (by rw [norm_inv, hy, inv_one]) m hm
  rw [hinv] at hle
  rw [← norm_neg, h, norm_mul, norm_pow, hy, one_pow, one_mul]
  exact hle

/-- The mean of the majorant over the `M`-th roots of unity, `M > deg Maj_m + 2`, is at most `μ_m`
(nonnegative coefficients of `Maj_m` and `bnd_moment_roots` for each power). -/
theorem bnd_aux_co_mean_maj (m M : ℕ) (hM : (bnd_maj m).natDegree + 2 < M) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ M) :
    (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, aeval (‖ζ ^ j - 1‖ : ℝ) (bnd_maj m) ≤
      (bnd_mu m : ℝ) := by
  simp_rw [aeval_eq_sum_range, Rat.smul_def]
  rw [Finset.sum_comm, Finset.mul_sum, bnd_mu, Rat.cast_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm, Rat.cast_mul]
  have hi' : i + 2 < M := by
    have := Finset.mem_range.1 hi
    omega
  exact mul_le_mul_of_nonneg_left (bnd_moment_roots M ζ hζ i hi')
    (by exact_mod_cast bnd_maj_coeff_nonneg m i)

/-- **The coefficient bound.** `|[y^k] G_m| ≤ μ_m` for `m ≥ 1` (from `bnd_G_norm_le`,
`bnd_coeff_le_mean_roots` at `M = 3m + deg Maj_m + 3`, `bnd_maj_coeff_nonneg`,
`bnd_moment_roots`). -/
theorem bnd_coeff_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    |((exAE_q m).coeff k : ℚ)| ≤ bnd_mu m := by
  set D := (bnd_maj m).natDegree
  set M := 3 * m + D + 3 with hMdef
  have hM0 : M ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp M hM0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  set P : ℂ[X] := (exAE_q m).map (Int.castRingHom ℂ)
  have hPdeg : P.natDegree < M :=
    (natDegree_map_le.trans (exAE_q_natDegree_le m)).trans_lt (by omega)
  have hC := bnd_coeff_le_mean_roots P M hPdeg ζ hζ k
  have hpt : ∀ j ∈ Finset.range M,
      ‖P.eval (ζ ^ j)‖ ≤ aeval (‖ζ ^ j - 1‖ : ℝ) (bnd_maj m) := by
    intro j _
    have h1 : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hM0, one_pow]
    have := bnd_G_norm_le m hm (ζ ^ j) h1
    rwa [aeval_def, algebraMap_int_eq, ← eval_map] at this
  have hsum := Finset.sum_le_sum hpt
  have hmean := bnd_aux_co_mean_maj m M (by omega) ζ hζ
  have hfin : ‖P.coeff k‖ ≤ (bnd_mu m : ℝ) :=
    hC.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans hmean)
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at hfin
  exact_mod_cast hfin

/-- The same for the pipeline's `H_m(q) = -q^{3m} G_m(1/q)` (`virS_Hq`). -/
theorem bnd_Hq_coeff_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    |((virS_Hq m).coeff k : ℚ)| ≤ bnd_mu m := by
  rw [virS_Hq, coeff_neg, coeff_reflect, Int.cast_neg, abs_neg]
  exact bnd_coeff_le m hm _

/-- **S4: five core primes suffice through order 34.** Every `q`-coefficient of `H_m`,
`m ≤ 34`, is determined by its residues modulo the five primes (centred lift). -/
theorem bnd_crt5 (m : ℕ) (hm : 1 ≤ m) (h34 : m ≤ 34) (k : ℕ) :
    2 * |(virS_Hq m).coeff k| < bnd_P5 := by
  have h := bnd_Hq_coeff_le m hm k
  have hn := bnd_mu_numeric m hm h34
  have hq : ((2 * |(virS_Hq m).coeff k| : ℤ) : ℚ) < (bnd_P5 : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

end

end Ising3D
