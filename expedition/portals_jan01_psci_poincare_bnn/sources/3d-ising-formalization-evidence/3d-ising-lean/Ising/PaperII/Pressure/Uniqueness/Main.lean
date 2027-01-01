import Ising.PaperII.Pressure.Uniqueness.Germ
import Ising.PaperII.Pressure.Uniqueness.Torus
import Ising.PaperII.Pressure.Uniqueness.Counter

/-!
# Paper II, stage P2D: Theorem `thm:pressure-uniqueness` (uniqueness of the pressure and of the
# integer coefficients), assembled

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`, l.118-141).

`p2D_pressure_uniqueness` states the theorem once, with all its clauses. The notation is that of
`P2DGerm.lean` and `P2DRows.lean`: `p2D_K y = -¼ log y`, `p2D_psi y h = ψ_{3D}(y, h)`,
`p2D_f y = f_y`, `p2D_fser y` the series (eq:newton), `p2D_taylor F` the Taylor series of `F` at
`0`, `p2D_IsRep y F` ("`F` is an exact representation of the normalized pressure at `y`"),
`p2D_extract c F n = n [ξ^n] {log(1 + t_c(ξ)) - F(t_c(ξ))}` and `exAR_arr n k = a_{n,k}`.

The other files of the stage: `P2DBinom.lean`, `P2DMoment.lean` ((eq:inverse-moment) and
Appendix B.1), `P2DCoeff.lean` ((eq:coefficient-stability)), `P2DTorus.lean` (the torus
functions), `P2DCounter.lean` (the algebraic example).
-/

open Filter Topology Metric
open scoped Polynomial

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- **Theorem `thm:pressure-uniqueness`: uniqueness of the pressure and of the integer
coefficients** (section 6.3, l.118-141).

**(a)** At each fixed `0 < y ≤ 1`, the normalized pressure
`f_y(t) = ψ_{3D}(y, h) - 3K - h`, `t = e^{-2h}`, `h > 0` (eq:physical-germ), extends
holomorphically to the open unit disk, with `f_y(0) = 0`; its Taylor series at zero is the
series (eq:newton), `[t^m] f_y = -G_m(y)/m`; and this Taylor series determines the pressure at
every real field, including `h = 0`: every `F` holomorphic on the disk with this Taylor series
at zero satisfies `ψ_{3D}(y, h) = 3K + |h| + F(e^{-2|h|})` for `h ≠ 0` and
`ψ_{3D}(y, 0) = 3K + F(1⁻)`.

**(b1)** For `0 < y < 1`, every exact representation `F` of this pressure gives the same
coefficients after the change of variable `ξ = (1-y) t/(1+t)²`: with `t_y(ξ)` the inverse
series, `B_n(y) = n [ξ^n] {log(1 + t_y(ξ)) - F(t_y(ξ))}` for every `n ≥ 1`
(eq:universal-rows).

**(b2)** The normalized pressures for `y` in any infinite subset `S` of `(0, 1)` determine every
integer `a_{n,k}` of (eq:row-polynomial): an array `a(n, k)` whose row polynomials
`Σ_{k ≤ 2n} a(n, k) y^k` take on `S` the values extracted from exact representations of the
pressures is the array `a_{n,k} = [y^k] B_n`.

**(b3)** Conversely the full array `(a_{n,k})` determines the pressure at all `0 < y ≤ 1` and
all real fields, by the convergent series (eq:field). -/
theorem p2D_pressure_uniqueness :
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (AnalyticOnNhd ℂ (p2D_f y) (ball 0 1) ∧ p2D_f y 0 = 0 ∧
        ∀ h : ℝ, 0 < h → p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) =
          ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ)) ∧
      p2D_taylor (p2D_f y) = (p2D_fser y).map Complex.ofRealHom ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
        p2D_taylor F = (p2D_fser y).map Complex.ofRealHom →
        (∀ h : ℝ, h ≠ 0 → F ((Real.exp (-2 * |h|) : ℝ) : ℂ) =
          ((p2D_psi y h - 3 * p2D_K y - |h| : ℝ) : ℂ)) ∧
        Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1)
          (𝓝 ((p2D_psi y 0 - 3 * p2D_K y : ℝ) : ℂ))) ∧
    (∀ y : ℝ, 0 < y → y < 1 → ∀ F : ℂ → ℂ, p2D_IsRep y F → ∀ n : ℕ, 1 ≤ n →
      p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F) n =
        ((Polynomial.aeval y (exAE_B n) : ℝ) : ℂ)) ∧
    (∀ S : Set ℝ, S.Infinite → S ⊆ Set.Ioo 0 1 →
      ∀ F : ℝ → ℂ → ℂ, (∀ y ∈ S, p2D_IsRep y (F y)) →
      ∀ a : ℕ → ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
          ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
            p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor (F y)) n) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = (exAR_arr n k : ℝ)) ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦
          (∑ k ∈ Finset.range (2 * (n + 1) + 1), (exAR_arr (n + 1) k : ℝ) * y ^ k) / (n + 1) *
            ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1))
        (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - p2D_psi y h) :=
  ⟨fun _ hy0 hy1 ↦ ⟨p2D_physical_germ hy0 hy1, p2D_taylor_f hy0 hy1,
      fun _ hF hT ↦ p2D_taylor_determines hy0 hy1 hF hT⟩,
    fun _ hy0 hy1 _ hF n hn ↦ p2D_universal_rows_rep hy0 hy1 hF n hn,
    fun S hS hS01 F hF ↦ (p2D_array_determined S hS hS01 F hF).2,
    fun _ hy0 hy1 h ↦ p2D_array_gives_pressure hy0 hy1 h⟩

end Ising3D
