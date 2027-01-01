import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Results.Arithmetic.Fold
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.MagneticField.Response.Disk
import Ising.PaperII.MagneticField.Response.Response
import Ising.PaperII.Pressure.Truncation.Bound
import Ising.PaperII.Pressure.LeeYang.Fixed
import Ising.PaperII.Pressure.LeeYang.Magnetization
import Ising.PaperII.Pressure.LeeYang.Torus
import Ising.PaperII.DifferentialAlgebra.Layers.Magnetization

set_option autoImplicit false

/-!
# Paper II challenge: C20 to C24

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

/-- The challenge's edge operator is the library's `p2H_edgeOp`. -/
theorem chX_aux_edgeOperator {σ : Type*} (v : ℂ) (i j : σ) (P : MvPolynomial σ ℂ) :
    edgeOperator v i j P = Ising3D.p2H_edgeOp v i j P := by
  classical
  ext m
  rw [edgeOperator, MvPolynomial.coeff_sum, Ising3D.p2H_edgeOp, Ising3D.p2H_coeff_diag]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, mul_zero]

/-- On the cube of side `L ≥ 3`, `e_G(S)` is the number of torus bonds inside `S`. -/
theorem chX_aux_edgesIn (L : ℕ) [NeZero L] (hL : 3 ≤ L) (S : Finset (Torus L)) :
    edgesIn (torusGraph L) S = (Ising3D.exAH_torusBonds L S).card := by
  have hG : torusGraph L = Ising3D.p2G_torusGraph L := (Ising3D.p2I_coordinate_torus L).1
  rw [edgesIn, Ising3D.p2I_aux_edgesIn, ← Ising3D.p2G_torus_edgesIn L hL S, Ising3D.p2B_edgesIn,
    Ising3D.p2B_edgesIn]
  congr 1
  ext e
  simp only [Finset.mem_filter, hG]

/-- For `L ≥ 3` and `0 < y ≤ 1`, the normalized power sum of the folded zeros of `Q_V(·, y)` is
the library's moment `p2E_mom` at `K = -¼ log y`. -/
theorem chX_aux_trace (L : ℕ) [NeZero L] (hL : 3 ≤ L) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (n : ℕ) :
    ((L : ℂ) ^ 3)⁻¹ * (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
      fun r ↦ ((2 + r + r⁻¹) / 4) ^ n).sum =
        ((Ising3D.p2E_mom L (Ising3D.p2F_K y) n : ℝ) : ℂ) := by
  rw [chP_aux_roots_eq L hL y hy0, Ising3D.p2E_mom_ofReal,
    Multiset.map_congr rfl fun r hr ↦ by rw [(chP_aux_fold_eq L y hy0 hy1 r hr).1], div_eq_inv_mul]

/-- **C20 (Lemma `lem:disk`, nonvanishing under the addition of an edge).** Let `P(𝐭)` be a
multiaffine polynomial that does not vanish when `|t_k| < 1` for every `k`. For distinct vertices
`i, j`, with `a = t_i`, `b = t_j`, `A = P|_{a=b=0}`, `B = ∂_a P|_{a=b=0}`, `C = ∂_b P|_{a=b=0}`,
`D = ∂_a∂_b P|_{a=b=0}`: `P = A + Ba + Cb + Dab`, and for every `0 < v ≤ 1` the polynomial
`v^{(θ_i - θ_j)²} P = A + vBa + vCb + Dab` is nonzero in the same open polydisk. -/
theorem nonvanishing_edge {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ) (hP : IsMultiaffine P)
    (hne : ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → MvPolynomial.eval z P ≠ 0) (i j : σ) (hij : i ≠ j) :
    P = zeroAt i j P + zeroAt i j (MvPolynomial.pderiv i P) * MvPolynomial.X i +
        zeroAt i j (MvPolynomial.pderiv j P) * MvPolynomial.X j +
        zeroAt i j (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * MvPolynomial.X i *
          MvPolynomial.X j ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        edgeOperator (v : ℂ) i j P = zeroAt i j P +
            MvPolynomial.C (v : ℂ) * zeroAt i j (MvPolynomial.pderiv i P) * MvPolynomial.X i +
            MvPolynomial.C (v : ℂ) * zeroAt i j (MvPolynomial.pderiv j P) * MvPolynomial.X j +
            zeroAt i j (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * MvPolynomial.X i *
              MvPolynomial.X j ∧
          ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → MvPolynomial.eval z (edgeOperator (v : ℂ) i j P) ≠ 0 := by
  simp only [chX_aux_edgeOperator]
  exact Ising3D.p2H_lem_disk P hP hne i j hij

/-- **C21 (section 5.1 and eq:response-positive).** On the periodic cube of side `L ≥ 3`, for
`0 < y ≤ 1`: the multivariate `Q_V(𝐭, y) = Σ_S y^{3|S| - e_G(S)} ∏_{i ∈ S} t_i` does not vanish
in the open unit polydisk, and on the diagonal `Q_V(t, y) ≠ 0` and
`Re(1 - 2t Q_V'(t, y)/(V Q_V(t, y))) > 0` for `|t| < 1`. -/
theorem response_positive (L : ℕ) [NeZero L] (hL : 3 ≤ L) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ t : Torus L → ℂ, (∀ i, ‖t i‖ < 1) →
      ∑ S : Finset (Torus L), ((y : ℂ) ^ (3 * S.card - edgesIn (torusGraph L) S) *
        ∏ i ∈ S, t i) ≠ 0) ∧
    ∀ t : ℂ, ‖t‖ < 1 →
      ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).eval t ≠ 0 ∧
      0 < (1 - 2 * t * (derivative ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ)))).eval t /
        ((L : ℂ) ^ 3 * ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).eval t)).re := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := Ising3D.p2H_polydisk L y hy0 hy1 t ht
    rw [Ising3D.p2H_Qy_eq, MvPolynomial.eval_sum] at h
    convert h using 2 with S _
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod, chX_aux_edgesIn L hL S]
    simp
  · have hQ : (QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ)) =
        Ising3D.p2E_QF L (y : ℂ) := by
      rw [ch_QV_eq L hL]
      rfl
    rw [hQ]
    exact Ising3D.p2H_response_positive_y L y hy0 hy1 t ht

set_option linter.unusedVariables false in
/-- The root-sum part of C22: `(1 - y)^n B_{V,n}` is a polynomial `P`, and
`V⁻¹ Σ_j λ_j^n = 2 4^{-n} P(y)` for `0 < y ≤ 1`. -/
theorem chX_aux_finite_moment_trace_roots (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℚ[X], algebraMap ℚ[X] Ey P = (1 - yE) ^ n * BV L n ∧
      ∀ y : ℝ, 0 < y → y ≤ 1 →
        ((L : ℂ) ^ 3)⁻¹ * (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
          fun r ↦ ((2 + r + r⁻¹) / 4) ^ n).sum = ((2 / 4 ^ n * aeval y P : ℝ) : ℂ) := by
  refine ⟨Ising3D.p2E_BVnum L n, ?_, fun y hy0 hy1 ↦ ?_⟩
  · apply chF_aux_iota.injective
    have hy : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := Ising3D.p2B_one_sub_X_ne_zero ℚ
    have hden : algebraMap ℚ[X] (RatFunc ℚ) ((1 - X) ^ n) = (1 - RatFunc.X) ^ n := by
      rw [map_pow, map_sub, map_one, RatFunc.algebraMap_X]
    rw [chF_aux_iota_algebraMap, map_mul, map_pow, chF_aux_iota_one_sub, chF_aux_BV L hL n,
      Ising3D.p2E_BV_eq_div, hden]
    field_simp
  · have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
    rw [chX_aux_trace L hL y hy0 hy1 n, Ising3D.p2E_mom_bracket L _ hK n,
      Ising3D.p2F_y_K y hy0]
    congr 1
    simp [Ising3D.p2E_BVnum, map_sum]
    field_simp

/-- **C22 (eq:fourier-moment, eq:finite-fourier-coefficient and eq:moment-trace, every cube).** On
the periodic cube of side `L ≥ 3` and for `n ≥ 1`, `(1 - y)^n B_{V,n}(y)` is a polynomial in `y`,
and for `0 < y ≤ 1` the moment `m_{V,n}(y)`, defined as the limit as `ρ ↑ 1` of
`∫_0^{2π} cos^{2n}(θ/2) p_ρ(θ) dθ/2π` with the density
`p_ρ(θ) = Re(1 - 2tQ_V'(t, y)/(V Q_V(t, y)))`,
`t = ρ e^{iθ}`, exists and equals `2 · 4^{-n} P(y)`, `P = (1 - y)^n B_{V,n}` (that is
`2 ξ₀^n B_{V,n}(y)` for `y < 1`, and `0` at `y = 1`); it is also `V⁻¹ Σ_j λ_j(y)^n`,
`λ_j = (2 + r_j + r_j⁻¹)/4` over the zeros `r_j` of `Q_V(t, y)` counted with multiplicity. -/
theorem finite_moment_trace (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℚ[X], algebraMap ℚ[X] Ey P = (1 - yE) ^ n * BV L n ∧
      ∀ y : ℝ, 0 < y → y ≤ 1 →
        ((L : ℂ) ^ 3)⁻¹ * (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
          fun r ↦ ((2 + r + r⁻¹) / 4) ^ n).sum = ((2 / 4 ^ n * aeval y P : ℝ) : ℂ) ∧
        Tendsto (fun ρ : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            Real.cos (θ / 2) ^ (2 * n) *
              (1 - 2 * ((ρ : ℂ) * Complex.exp (θ * Complex.I)) *
                  (derivative ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ)))).eval
                    ((ρ : ℂ) * Complex.exp (θ * Complex.I)) /
                ((L : ℂ) ^ 3 * ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).eval
                    ((ρ : ℂ) * Complex.exp (θ * Complex.I)))).re)
          (𝓝[<] 1) (𝓝 (2 / 4 ^ n * aeval y P)) := by
  obtain ⟨P, hP, hroots⟩ := chX_aux_finite_moment_trace_roots L hL n hn
  refine ⟨P, hP, fun y hy0 hy1 ↦ ⟨hroots y hy0 hy1, ?_⟩⟩
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hQC : (QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ)) =
      Ising3D.p2H_QC L (Ising3D.p2F_K y) := by
    rw [ch_QV_eq L hL, Ising3D.p2H_QC, Ising3D.exAH_QR, Ising3D.p2F_y_K y hy0,
      Polynomial.map_map]
    congr 1
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp
  have hm : Ising3D.p2E_mom L (Ising3D.p2F_K y) n = 2 / 4 ^ n * aeval y P := by
    have h := (chX_aux_trace L hL y hy0 hy1 n).symm.trans (hroots y hy0 hy1)
    exact_mod_cast h
  rw [hQC, ← hm]
  refine (Ising3D.p2H_fourier_moment_limit L _ hK n).congr fun ρ ↦ ?_
  rw [div_eq_inv_mul]
  rfl

/-- **C23 (Lemma `lem:uniform`, uniform bound on the moments, eq:moment-bound).** For every periodic
cube of side `L ≥ 3`, every `0 < y ≤ 1` and every `n ≥ 1`, `0 ≤ m_{V,n}(y) ≤ 1/√(n + 1)`; and
consequently `0 ≤ ((1 - y)/4)^n B_n(y) ≤ 1/(2√(n + 1))`. -/
theorem uniform_moment_bound (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (∀ (L : ℕ) [NeZero L], 3 ≤ L → ∃ m : ℝ,
      ((L : ℂ) ^ 3)⁻¹ * (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
        fun r ↦ ((2 + r + r⁻¹) / 4) ^ n).sum = (m : ℂ) ∧ 0 ≤ m ∧ m ≤ 1 / Real.sqrt (n + 1)) ∧
    0 ≤ ((1 - y) / 4) ^ n * Bval n y ∧
      ((1 - y) / 4) ^ n * Bval n y ≤ 1 / (2 * Real.sqrt (n + 1)) := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hM : moment n y = Ising3D.exAE_M n (Ising3D.p2F_K y) := chP_aux_moment_eq n hn y hy0
  obtain ⟨h1, h2⟩ := Ising3D.p2F_lem_uniform_limit _ hK n
  rw [← hM, moment] at h1 h2
  refine ⟨fun L _ hL ↦ ⟨_, chX_aux_trace L hL y hy0 hy1 n,
    Ising3D.p2F_lem_uniform L _ hK n⟩, by linarith, ?_⟩
  rw [mul_comm 2 (Real.sqrt _), ← div_div]
  linarith

/-- **C24 (Theorem `thm:magnetic-transcendence`).** With `E₀ = ℂ((y))` and `∂_t E₀ = 0`, for every
finite `r` the series `f(t, y)` satisfies no nonzero polynomial equation over `E₀(t)` in
`f, ∂_t f, …, ∂_t^r f`. -/
theorem magnetic_transcendence : ¬ IsDiffAlgebraic (fSeries.map toE0) := by
  have hf : fSeries.map toE0 = Ising3D.p2Q_fser E0 (Ising3D.p2Q_yL ℂ) := by
    rw [Ising3D.p2Q_fser_eq_map]
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, fSeries, Ising3D.p2C_fser,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, chU_aux_toE0_eq, Ising3D.p2Q_at_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), ch_G_eq m hm]
  intro h
  rw [hf] at h
  exact Ising3D.p2Q_fser_transcendental (Ising3D.p2Q_transcendental_yL ℂ) (chU_aux_DAlg_of h)

end IsingGalois
