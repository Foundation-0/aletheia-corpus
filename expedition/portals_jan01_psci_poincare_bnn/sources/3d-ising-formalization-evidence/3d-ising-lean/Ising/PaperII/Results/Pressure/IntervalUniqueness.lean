import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.Results.Arithmetic.CyclicTrace
import Ising.PaperII.Results.Arithmetic.Fold
import Ising.PaperII.Pressure.Truncation.Asymp
import Ising.Shared.Criticality.MeanField.Main
import Ising.PaperII.Pressure.Uniqueness.Moment
import Ising.PaperII.Arithmetic.CyclotomicNorms.Log
import Ising.PaperII.Arithmetic.Locality.Lattice
import Ising.PaperII.Arithmetic.Locality.Graph
import Ising.PaperII.Results.Pressure.AdditionalIdentities

set_option autoImplicit false

/-!
# Paper II challenge: C35 to C41 (revisions of 16–17 December)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-- For `0 < y ≤ 1` the challenge's spontaneous magnetization is the library's at
`K = -¼ log y`. -/
theorem chA_aux_spontaneousMag (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    spontaneousMag y = Ising3D.spontaneousMagnetization (Ising3D.p2F_K y) := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hlim := Ising3D.exAG_mag_tendsto (Ising3D.p2F_K y) hK
  rw [← chP_aux_magnetization_eq y hy0 hy1] at hlim
  exact hlim.limUnder_eq

/-- **C35 (Theorem `thm:pressure-uniqueness`, the open-interval clause).** For `0 < y ≤ 1` the exact
values of the pressure on any open interval of positive fields determine the pressure for all real
`h`, including zero field: a function holomorphic on the Lee–Yang disk that gives `ψ_3D(y, h) - 3K -
h` at `t = e^{-2h}` for `h` in an open interval `(a, b)`, `0 < a`, is `f_y`, gives the pressure at
every `h ≠ 0`, and has the limit `ψ_3D(y, 0) - 3K` at `t = 1⁻`. -/
theorem pressure_uniqueness_interval (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball 0 1))
    (hI : ∀ h ∈ Set.Ioo a b, F ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) :
    Set.EqOn F (fy y) (ball 0 1) ∧
      (∀ h : ℝ, h ≠ 0 → F ((Real.exp (-2 * |h|) : ℝ) : ℂ) =
        ((pressure3D y h - 3 * couplingOf y - |h| : ℝ) : ℂ)) ∧
      Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1)
        (𝓝 ((pressure3D y 0 - 3 * couplingOf y : ℝ) : ℂ)) := by
  have hpsi := chU_aux_psi hy0 hy1
  have hI' : ∀ h : ℝ, a < h → h < b → F ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((Ising3D.p2D_psi y h - 3 * Ising3D.p2D_K y - h : ℝ) : ℂ) := fun h h1 h2 ↦ by
    rw [hI h ⟨h1, h2⟩, chU_aux_K, hpsi]
  have heq := (Ising3D.p2D_identity hy0 hy1 hF).2.2.2 a b ha.le hab hI'
  obtain ⟨h1, h2⟩ := Ising3D.p2D_field_of_eqOn hy0 hy1 heq
  simp only [chU_aux_K, hpsi]
  exact ⟨heq.trans (ch_fy_eq y hy0 hy1).symm, h1, h2⟩

/-- On a cube of side `L ≥ 3`, `L ≥ 2m`, the polynomial whose image is `𝒞_m[Q_V]` has
`[t^m] = -V G_m(y)`. -/
theorem chA_aux_coeff_cycNorm (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (hL3 : 3 ≤ L) (Pm : Ey[X]) (h : algebraMap Ey[X] (RatFn Ey) Pm = cycNorm (QE L) m) :
    Pm.coeff m = -((L : Ey) ^ 3 * algebraMap ℚ[X] Ey (G m)) := by
  have hQV0 : (QV L).coeff 0 = 1 := by
    rw [ch_QV_eq L hL3]
    exact Ising3D.exAH_Q_coeff_zero L
  obtain ⟨P', hP', -, -, hc⟩ := cyclotomic_norm_extraction (QE L) (chF_aux_QE_coeff_zero L hL3) m hm
  have hPP : Pm = P' := IsFractionRing.injective Ey[X] (RatFn Ey) (h.trans hP'.symm)
  rw [hPP, ← hc, chB_aux_logDerivCoeff, QE, Ising3D.p2B_H_map intToE (QV L) hQV0 m, ch_QV_eq L hL3,
    Ising3D.p2B_H_torus L m hm hL, map_neg, map_mul, map_pow, map_natCast, ch_G_eq m hm]
  rfl

/-- **C36 (Theorem `thm:single-coefficient`, exact reconstruction of a single coefficient).** Let `n
≥ 1`, `0 ≤ k ≤ 2n`, `q = 2n + 1`, `K_q = ℚ(ζ_q)`. On any periodic cube of side `L > 2n`, with `P m`
the polynomial in `t` whose image is the cyclic norm `𝒞_m[Q_V]` (`1 ≤ m ≤ n`), the element `C_n(y) =
½ binom(2n, n) - V⁻¹ Σ_{m=1}^n binom(2n, n+m) [t^m] 𝒞_m[Q_V](t, y)` of (eq:thermal-numerator) is a
polynomial in `ℚ[y]`, and `a_{n,k} = [y^k] B_n(y)` is `q⁻¹ Tr_{K_q(y)/K_q(y^q)}(C_n(y)/(y^k (1 -
y)^n))` (eq:coefficients). -/
theorem single_coefficient (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) (L : ℕ) [NeZero L]
    (hL : 2 * n < L) (P : ℕ → Ey[X])
    (hP : ∀ m, 1 ≤ m → m ≤ n → algebraMap Ey[X] (RatFn Ey) (P m) = cycNorm (QE L) m) :
    ∃ Cn : ℚ[X],
      algebraMap ℚ[X] Ey Cn = ((Nat.choose (2 * n) n : ℕ) : Ey) / 2 -
        ((L : Ey) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
          ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * (P m).coeff m ∧
      ((2 * n + 1 : ℕ) : RatFn (CyclotomicField (2 * n + 1) ℚ))⁻¹ *
        (Algebra.trace
          (IntermediateField.adjoin (CyclotomicField (2 * n + 1) ℚ)
            {ratVar (CyclotomicField (2 * n + 1) ℚ) ^ (2 * n + 1)})
          (RatFn (CyclotomicField (2 * n + 1) ℚ))
          (algebraMap (CyclotomicField (2 * n + 1) ℚ)[X] (RatFn (CyclotomicField (2 * n + 1) ℚ))
              (Cn.map (algebraMap ℚ (CyclotomicField (2 * n + 1) ℚ))) /
            (ratVar (CyclotomicField (2 * n + 1) ℚ) ^ k *
              (1 - ratVar (CyclotomicField (2 * n + 1) ℚ)) ^ n)) :
          RatFn (CyclotomicField (2 * n + 1) ℚ)) =
      algebraMap ℚ (RatFn (CyclotomicField (2 * n + 1) ℚ)) ((Bpoly n).coeff k) := by
  refine ⟨Cpoly n, ?_, coefficients_by_cyclic_trace n hn k hk⟩
  have hL0 : (L : Ey) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hs : ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * (P m).coeff m =
      -((L : Ey) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
        ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * algebraMap ℚ[X] Ey (G m)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    rw [chA_aux_coeff_cycNorm L m h1 (by omega) (by omega) (P m) (hP m h1 h2)]
    ring
  rw [hs, Cpoly, map_add, map_sum]
  have hC : ∀ c : ℚ, algebraMap ℚ[X] Ey (C c) = (c : Ey) := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, eq_ratCast]
  simp only [smul_eq_C_mul, map_mul, hC]
  push_cast
  field_simp
  ring

/-- **C37 (section 7, the Newton sums at `y = 1`).** At `y = 1` every zero of `Q_V` is `-1`, so
`G_m(1) = (-1)^m` for `m ≥ 1`. -/
theorem newton_sum_at_one (m : ℕ) (hm : 1 ≤ m) : (G m).eval 1 = (-1) ^ m := by
  have h := Ising3D.p2D_q_eval_one m hm
  rw [aeval_def, eval₂_at_one, algebraMap_int_eq, eq_intCast] at h
  rw [ch_G_eq m hm, eval_map, eval₂_at_one, eq_intCast]
  exact_mod_cast h

set_option linter.unusedVariables false in
/-- **C38 (section 7, the pressure on an interval determines `ν_y`).** For `0 < y < 1` let `F` be
holomorphic on the Lee–Yang disk and give the normalized pressure at `t = e^{-2h}` for `h` in an
open interval `(a, b)`, `0 < a`; let `T` be the local inverse of `ξ = (1 - y)t/(1 + t)²` with `T(0)
= 0`; and let `ν` be the weak limit of the folded zero-counting measures (C11). Then every moment of
`ν` is computed from `F` by (eq:universal-rows), `m_n = 2 ξ₀^n n [ξ^n]{log(1 + T) - F(T)}`, and `ν`
is the only probability measure on `[0, 1]` with these moments. -/
theorem interval_determines_measure (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball 0 1))
    (hFψ : ∀ h ∈ Set.Ioo a b,
      F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ))
    (T : ℂ⟦X⟧) (hT0 : PowerSeries.constantCoeff T = 0)
    (hT : PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hlim : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun L : ℕ ↦ (((L + 1 : ℕ) : ℝ) ^ 3)⁻¹ *
        (((QV (L + 1)).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
          fun r ↦ f ((2 + r + r⁻¹) / 4).re).sum) atTop (𝓝 (∫ x, f x ∂ν))) :
    (∀ n : ℕ, 1 ≤ n → ((∫ x, x ^ n ∂ν : ℝ) : ℂ) =
      2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
        ((n : ℂ) * PowerSeries.coeff n (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T))) ∧
    ∀ ν' : Measure ℝ, IsProbabilityMeasure ν' → ν' (Set.Icc 0 1)ᶜ = 0 →
      (∀ n : ℕ, 1 ≤ n → ((∫ x, x ^ n ∂ν' : ℝ) : ℂ) =
        2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
          ((n : ℂ) * PowerSeries.coeff n (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T))) →
      ν' = ν := by
  obtain ⟨-, ν₀, -, -, hW₀, hM₀, hU₀⟩ := lee_yang_moments y hy0 hy1.le
  have hrep : Ising3D.p2D_IsRep y F := by
    refine Ising3D.p2D_isRep_of_interval hy0 hy1.le hF ha.le hab fun h h1 h2 ↦ ?_
    rw [hFψ h ⟨h1, h2⟩, chU_aux_K, chU_aux_psi hy0 hy1.le]
  have hrow : ∀ n : ℕ, 1 ≤ n → 2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
      ((n : ℂ) * PowerSeries.coeff n (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T)) =
        ((moment n y : ℝ) : ℂ) := fun n hn ↦ by
    rw [chU_aux_extract hy1 T hT F n, Ising3D.p2D_universal_rows_rep hy0 hy1 hrep n hn, moment,
      ch_Bval_eq n hn]
    push_cast
    ring
  have hνm : ∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂ν = moment n y := fun n hn ↦ by
    rw [← hM₀ n hn]
    exact tendsto_nhds_unique (hlim _ (continuous_pow n)) (hW₀ _ (continuous_pow n))
  have hνeq : ν = ν₀ := hU₀ ν inferInstance hν hνm
  refine ⟨fun n hn ↦ by rw [hrow n hn, hνm n hn], fun ν' hP' hS' hM' ↦ ?_⟩
  rw [hνeq]
  refine hU₀ ν' hP' hS' fun n hn ↦ ?_
  exact_mod_cast (hM' n hn).trans (hrow n hn)

/-- **C39 (section 7, the partial sums are flat at zero field).** Every partial sum `ψ^{[N]}(y, h)`
of (eq:field) has zero derivative in `h` at `h = 0`. -/
theorem partial_sum_flat (N : ℕ) (y : ℝ) : HasDerivAt (truncatedPressure N y) 0 0 := by
  have hc : HasDerivAt Real.cosh 0 0 := by simpa using Real.hasDerivAt_cosh 0
  have hlog : HasDerivAt (fun h : ℝ ↦ Real.log (2 * Real.cosh h)) 0 0 := by
    simpa using (hc.const_mul 2).log (by positivity)
  have hxi : HasDerivAt (xiOf y) 0 0 := by
    have hne : 4 * Real.cosh 0 ^ 2 ≠ 0 := by
      have := Real.cosh_pos 0
      positivity
    have h := (hasDerivAt_const (0 : ℝ) (1 - y)).div ((hc.fun_pow' 2).const_mul 4) hne
    convert h using 1
    · funext h
      simp [xiOf]
    · simp
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt (fun h : ℝ ↦ Bval n y / n * xiOf y h ^ n) 0 0 := fun n _ ↦ by
    simpa using (hxi.fun_pow' n).const_mul (Bval n y / n)
  have h := (hlog.sub_const (3 / 4 * Real.log y)).sub (HasDerivAt.fun_sum hterm)
  simp only [Finset.sum_const_zero, sub_zero] at h
  exact h

/-- The weight `∏_{i, j ∈ S} a_{ij}`, `a_{ij} = s` on edges and `1` otherwise, is `s^{2 e(S)}`. -/
theorem chA_aux_prod_inside {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : ℂ) (S : Finset V) :
    ∏ i ∈ S, ∏ j ∈ S, (if G.Adj i j then s else 1) = s ^ (2 * edgesIn G S) := by
  have h : ∀ S : Finset V, ∏ i ∈ S, ∏ j ∈ S, (if G.Adj i j then s else 1) =
      ∏ e ∈ Ising3D.p2G_edges G S, s ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Ising3D.p2G_edges]
    | insert v S hv ih =>
      rw [Ising3D.p2G_edges_prod_insert G (fun _ ↦ s ^ 2) S v hv, ← ih, Finset.prod_insert hv,
        Finset.prod_insert hv, ite_eq_right_iff.2 fun h ↦ absurd h (G.loopless.irrefl v), one_mul]
      simp only [Finset.prod_insert hv, Finset.prod_mul_distrib]
      rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : G.Adj v x
      · simp only [hx, hx.symm, ↓reduceIte, sq]
      · have hx' : ¬ G.Adj x v := fun h ↦ hx h.symm
        simp only [hx, hx', ↓reduceIte, one_mul]
  rw [h, Finset.prod_const, ← pow_mul, Ising3D.p2G_edges_card, edgesIn, Ising3D.p2I_aux_edgesIn,
    mul_comm]

/-- The weight `∏_{j} a_{ij}` over all `j` is `s` to the number of neighbours of `i`. -/
theorem chA_aux_prod_row {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℂ) (i : V) :
    ∏ j, (if G.Adj i j then s else 1) = s ^ (Finset.univ.filter (G.Adj i)).card := by
  rw [← Finset.prod_filter, Finset.prod_const]

/-- On the torus, `L ≥ 3`, every vertex has six neighbours. -/
theorem chA_aux_card_nbrs (L : ℕ) [NeZero L] (hL : 3 ≤ L) (i : Torus L) :
    (Finset.univ.filter ((torusGraph L).Adj i)).card = 6 := by
  have hG : torusGraph L = Ising3D.p2G_torusGraph L := (Ising3D.p2I_coordinate_torus L).1
  rw [← Ising3D.p2G_torus_degree L hL i, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, hG]

/-- On the torus, `L ≥ 3`, `∏_{i ∈ S, j ∉ S} a_{ij} = s^{6|S| - 2e(S)}` for `s ≠ 0`. -/
theorem chA_aux_prod_cut (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s : ℂ) (hs : s ≠ 0)
    (S : Finset (Torus L)) :
    ∏ i ∈ S, ∏ j ∈ Sᶜ, (if (torusGraph L).Adj i j then s else 1) =
      s ^ (6 * S.card - 2 * edgesIn (torusGraph L) S) := by
  have he : edgesIn (torusGraph L) S ≤ 3 * S.card := by
    rw [chX_aux_edgesIn L hL S]
    exact Ising3D.exAH_cBonds_card_le (Ising3D.infraUnit L) S
  have h1 : ∏ i ∈ S, ∏ j, (if (torusGraph L).Adj i j then s else 1) =
      s ^ (2 * edgesIn (torusGraph L) S) *
        ∏ i ∈ S, ∏ j ∈ Sᶜ, (if (torusGraph L).Adj i j then s else 1) := by
    rw [← chA_aux_prod_inside, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_prod_compl S _).symm
  simp only [chA_aux_prod_row, chA_aux_card_nbrs L hL, Finset.prod_const, ← pow_mul] at h1
  have h2 : s ^ (6 * S.card) = s ^ (2 * edgesIn (torusGraph L) S) *
      s ^ (6 * S.card - 2 * edgesIn (torusGraph L) S) := by
    rw [← pow_add]
    congr 1
    omega
  exact (mul_left_cancel₀ (pow_ne_zero _ hs) (h1.symm.trans h2))

set_option linter.unusedVariables false in
/-- **C40 (section 2, the Borcea–Brändén form).** For `0 < y ≤ 1`, `Q_V(t, y)` is the diagonal
specialization `z_i = t` of the multiaffine polynomial `Σ_S z^S ∏_{i ∈ S, j ∉ S} a_{ij}` with
`a_{ij} = √y` for nearest neighbours and `a_{ij} = 1` otherwise. -/
theorem borcea_branden_diagonal (L : ℕ) [NeZero L] (hL : 3 ≤ L) (y : ℝ) (hy0 : 0 < y)
    (hy1 : y ≤ 1) (t : ℂ) :
    ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).eval t =
      ∑ S : Finset (Torus L), t ^ S.card *
        ∏ i ∈ S, ∏ j ∈ Sᶜ, (if (torusGraph L).Adj i j then ((Real.sqrt y : ℝ) : ℂ) else 1) := by
  have hs : ((Real.sqrt y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hy0).ne'
  have hy : (y : ℂ) = ((Real.sqrt y : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hy0.le]
  simp only [QV, Qpoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
    Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [chA_aux_prod_cut L hL _ hs S, mul_comm]
  congr 1
  simp only [coe_eval₂RingHom, eval₂_X_pow, hy, ← pow_mul]
  congr 1
  omega

/-- **C41 (section 5, the error exponent is optimal in the ordered phase).** The ordered phase is
not empty, and wherever `m_sp(y) > 0`,
`ψ^{[N]}(y, 0) - ψ_3D(y, 0) ~ m_sp(y)/√(πN)` as `N → ∞`; in particular the error is not
`o(N^{-1/2})`, so the exponent `1/2` of (eq:error) is optimal. -/
theorem zero_field_error_optimal :
    (∃ y : ℝ, 0 < y ∧ y < 1 ∧ 0 < spontaneousMag y) ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 → 0 < spontaneousMag y →
      Asymptotics.IsEquivalent atTop (fun N : ℕ ↦ truncatedPressure N y 0 - pressure3D y 0)
        (fun N : ℕ ↦ spontaneousMag y / Real.sqrt (Real.pi * N)) ∧
      ¬ (fun N : ℕ ↦ truncatedPressure N y 0 - pressure3D y 0) =o[atTop]
        (fun N : ℕ ↦ 1 / Real.sqrt N) := by
  refine ⟨?_, fun y hy0 hy1 hm ↦ ?_⟩
  · set K : ℝ := Ising3D.criticalCoupling + 1 with hK
    have hK0 : 0 < K := by linarith [Ising3D.criticalCoupling_pos]
    have hy0 : 0 < Real.exp (-4 * K) := Real.exp_pos _
    have hy1 : Real.exp (-4 * K) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    refine ⟨Real.exp (-4 * K), hy0, hy1, ?_⟩
    rw [chA_aux_spontaneousMag _ hy0 hy1.le]
    have hKy : Ising3D.p2F_K (Real.exp (-4 * K)) = K := Ising3D.p2F_K_y K
    rw [hKy]
    exact Ising3D.spontaneousMagnetization_pos_of_criticalCoupling_lt (by linarith)
  · have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have hlim := (zero_field_remainder y hy0 hy1).2.2
    refine ⟨?_, fun ho ↦ ?_⟩
    · rw [Asymptotics.isEquivalent_iff_tendsto_one]
      · have h1 := hlim.mul_const (Real.sqrt Real.pi / spontaneousMag y)
        have h2 : spontaneousMag y / Real.sqrt Real.pi *
            (Real.sqrt Real.pi / spontaneousMag y) = 1 := by
          field_simp
        rw [h2] at h1
        refine h1.congr fun N ↦ ?_
        rw [Pi.div_apply, Real.sqrt_mul Real.pi_pos.le]
        field_simp
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
        positivity
    · have h1 := (Ising3D.p2F_isLittleO_iff _).1 ho
      have h2 := tendsto_nhds_unique hlim h1
      exact (div_pos hm hpi).ne' h2

end IsingGalois
