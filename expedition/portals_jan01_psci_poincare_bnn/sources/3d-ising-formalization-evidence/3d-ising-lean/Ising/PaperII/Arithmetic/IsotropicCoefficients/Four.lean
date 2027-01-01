import Ising.PaperII.Arithmetic.IsotropicCoefficients.Pack
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Shell
import Ising.PaperII.Pressure.Uniqueness.Germ
import Ising.PaperII.Arithmetic.SpinReversal.Pressure

set_option autoImplicit false

/-!
# Paper II, stage P2O: the recursion and the pressure in four dimensions

Source: Appendix H of the paper, l.71-78, l.171-186 and l.253-260
(`appendices/H-four-dimensional-model.tex`).

* `p2O_four_recursion`: the occupation-ratio recursion with four directions on a torus of side
  `L > 2m`, its locality, and `G_m^{(4)}` as the normalized Newton sum (H.06).
* `p2O_lee_yang_four`, `p2O_mag_four`, `p2O_pressure_four`: the steps of (eq:directional-pressure)
  in four dimensions, uniformly in the couplings `K_i ≥ 0` (H.17).
* `p2O_pressure_residues`: the pressure `ψ_{4D}(𝐊, h)` from the balanced residues of the rounded
  quotients (H.18).
* `p2O_Fiso_series`, `p2O_pressure_iso`: the isotropic pressure `ψ_{4D}^iso(y, h)` (H.27).

`ψ_{4D}(𝐊, h)` is `p2N_psi K h`, the limit of `|V|⁻¹ log Z_V` over boxes with all sides tending to
infinity; the limit exists (`p2O_pressure_four`, first clause) and is also the limit over tori.
-/

open Polynomial Filter Topology MeasureTheory
open scoped PowerSeries

namespace Ising3D

/-! ### Auxiliary facts -/

/-- `0 < y_i = e^{-4K_i} ≤ 1` for `K_i ≥ 0`. -/
theorem p2O_y_mem {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (i : Fin d) :
    p2N_y K i ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by have := hK i; linarith)⟩

/-- (Appendix H l.264-265) "Set `K_4 = 0` … or equivalently `y_4 = 1`", for any of the couplings. -/
theorem p2O_y_eq_one_iff {d : ℕ} (K : Fin d → ℝ) (i : Fin d) : p2N_y K i = 1 ↔ K i = 0 := by
  rw [p2N_y, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- A series whose term of index zero vanishes, written as a sum over `n + 1`. -/
theorem p2O_tsum_shift {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (h0 : f 0 = 0) :
    ∑' n, f n = ∑' n, f (n + 1) := by
  by_cases h : Summable fun n ↦ f (n + 1)
  · rw [tsum_eq_zero_add' h, h0, zero_add]
  · rw [tsum_eq_zero_of_not_summable h,
      tsum_eq_zero_of_not_summable fun h1 ↦ h ((summable_nat_add_iff 1).2 h1)]

/-- The value of an integer polynomial at `𝐲` through its rational coefficients. -/
theorem p2O_aeval_toQ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A] (y : Fin d → A)
    (P : MvPolynomial (Fin d) ℤ) :
    MvPolynomial.aeval y (p2N_toQ d P) = p2N_ev y P := by
  rw [p2N_toQ, p2N_ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  congr 1
  exact RingHom.ext_int _ _

/-! ### The recursion of the occupation ratio (H.06) -/

/-- **(Appendix H l.71-78)** "For an integer `m ≥ 1` consider a torus of side `L > 2m`. The
occupation ratio recursion applies with four directions." (a) On any part `W` of the torus, with
activities of positive order, for an ordering `w_1, …, w_k` of the neighbours of `v` in `W` (`w_j`
in direction `i(j)`), `𝓡_v = λ_v ∏_j (1 + y_{i(j)}⁻¹ 𝓡_{w_j}^{(j)})/(1 + 𝓡_{w_j}^{(j)})`, and
"deleting an occupied neighbour in direction `i` multiplies the activity by `y_i⁻¹`": before step
`j` the activity at `w_{j'}`, `j' < j`, has been multiplied by `y_{i(j')}⁻¹`. (b) "The factor of `t`
in each activity still limits the required distance to `m - 1`": modulo `t^{m+1}` the ratio at `o`
is that of the origin in any finite `V ⊆ ℤ⁴` containing the ball of radius `m - 1`. (c) "Thus the
recursion gives the normalized Newton sum `G_m^{(4)}`": `G_m^{(4)} = -[t^m] 𝓡_o/(1 + 𝓡_o)` and `V
G_m^{(4)} = -H_m[Q_V^{(4)}]`, `V = L⁴`. -/
theorem p2O_four_recursion (m L : ℕ) (hm : 1 ≤ m) (hL : 2 * m < L) [NeZero L]
    (o : p2A_TorusSite fun _ : Fin 4 ↦ L) :
    (∀ (W : Finset (p2A_TorusSite fun _ : Fin 4 ↦ L))
      (a : p2A_TorusSite (fun _ : Fin 4 ↦ L) → (p2N_E 4)⟦X⟧) (v : p2A_TorusSite fun _ : Fin 4 ↦ L),
      v ∈ W → (∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) → ∀ {k : ℕ}
      (nb : Fin k → p2A_TorusSite fun _ : Fin 4 ↦ L),
      p2G_Enum (p2G_stepGraph (p2N_tu fun _ : Fin 4 ↦ L)) W v nb → ∀ ax : Fin k → Fin 4,
      (∀ j, nb j = v + p2N_tu (fun _ : Fin 4 ↦ L) (ax j) ∨
        v = nb j + p2N_tu (fun _ : Fin 4 ↦ L) (ax j)) →
      p2G_ratio (p2G_stepGraph (p2N_tu fun _ : Fin 4 ↦ L))
          (p2G_stepW (p2N_tu fun _ : Fin 4 ↦ L) fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹) W a v =
        a v * ∏ j : Fin k, p2G_factor (PowerSeries.C (p2N_yE 4 (ax j))⁻¹)
          (p2G_ratio (p2G_stepGraph (p2N_tu fun _ : Fin 4 ↦ L))
            (p2G_stepW (p2N_tu fun _ : Fin 4 ↦ L) fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹) (W.erase v)
            (p2G_shift (p2G_stepW (p2N_tu fun _ : Fin 4 ↦ L)
              fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹) v nb j a) (nb j)) ∧
        ∀ j j' : Fin k, j' < j → p2G_shift (p2G_stepW (p2N_tu fun _ : Fin 4 ↦ L)
            fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹) v nb j a (nb j') =
          PowerSeries.C (p2N_yE 4 (ax j'))⁻¹ * a (nb j')) ∧
    (∀ V : Finset (Fin 4 → ℤ), (∀ x : Fin 4 → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) → x ∈ V) →
      ∀ k ≤ m, PowerSeries.coeff k (p2N_R (fun _ : Fin 4 ↦ L) o) =
        PowerSeries.coeff k (p2G_ratio (p2G_stepGraph (p2N_lu 4))
          (p2G_stepW (p2N_lu 4) fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹) V
          (fun _ ↦ PowerSeries.X * PowerSeries.C (∏ i, p2N_yE 4 i)) 0)) ∧
    p2N_emb 4 (p2N_G 4 m) = -PowerSeries.coeff m (p2N_R (fun _ : Fin 4 ↦ L) o *
      PowerSeries.invOfUnit (1 + p2N_R (fun _ : Fin 4 ↦ L) o) 1) ∧
    p2B_H (p2N_QTX fun _ : Fin 4 ↦ L) m =
      -(((L ^ 4 : ℕ) : MvPolynomial (Fin 4) ℤ) * p2N_G 4 m) := by
  have hN3 : ∀ i : Fin 4, 3 ≤ (fun _ : Fin 4 ↦ L) i := fun _ ↦ by dsimp only; omega
  have hN2 : ∀ i : Fin 4, 2 * m ≤ (fun _ : Fin 4 ↦ L) i := fun _ ↦ hL.le
  obtain ⟨hinj, hopp⟩ := p2G_torus_steps (fun _ : Fin 4 ↦ L) hN3
  refine ⟨fun W a v hv ha k nb hnb ax hax ↦
    ⟨(p2N_ratio_rec _ hN3 W a v hv nb hnb ax hax).1 ha, fun j j' hj ↦ ?_⟩, fun V hV k hk ↦ ?_,
    (p2N_G_spec _ m hm hN2 o).1, ?_⟩
  · have h1 : ∃ i : Fin k, (i : ℕ) < (j : ℕ) ∧ nb i = nb j' := ⟨j', hj, rfl⟩
    have h2 : p2G_stepW (p2N_tu fun _ : Fin 4 ↦ L) (fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹)
        s(v, nb j') = PowerSeries.C (p2N_yE 4 (ax j'))⁻¹ := by
      rcases hax j' with h | h
      · rw [h]
        exact p2G_stepW_step _ hinj hopp _ v (ax j')
      · rw [Sym2.eq_swap]
        conv_lhs => rw [h]
        exact p2G_stepW_step _ hinj hopp _ (nb j') (ax j')
    simp only [p2G_shift, h1, ↓reduceIte, h2]
  · exact p2G_dir_torus_local (fun _ : Fin 4 ↦ L) m hm hN2
      (fun i ↦ PowerSeries.C (p2N_yE 4 i)⁻¹) _ (by simp) V hV o k hk
  · have h := (p2N_G_spec _ m hm hN2 o).2.2.2
    rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### (eq:directional-pressure) in four dimensions (H.17) -/

/-- (Appendix H l.173-175) "Lemma `lem:disk` applies separately to every edge with parameter
`√y_i`": on every four-dimensional torus, for `K_i ≥ 0`, the parameters `√y_i` lie in `(0, 1]`, the
torus polynomial with vertex fugacities is the product over the edges of the operators `1 + (√y_i -
1) P_{ab}` applied to `∏_a (1 + t_a)`, and it does not vanish when all `|t_a| < 1`. -/
theorem p2O_lee_yang_four (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (K : Fin 4 → ℝ)
    (hK : ∀ i, 0 ≤ K i) :
    (∀ i, Real.sqrt (p2N_y K i) ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∃ hcomm : ((Finset.univ : Finset (p2A_TorusSite N × Fin 4)) :
          Set (p2A_TorusSite N × Fin 4)).Pairwise (Function.onFun Commute fun b ↦
            (1 + (Real.sqrt (p2N_y K b.2) - 1) • p2N_P b.1 (b.1 + p2N_tu N b.2) :
              Module.End ℝ (MvPolynomial (p2A_TorusSite N) ℝ))),
        p2N_Qmv N (p2N_y K) = (Finset.univ : Finset (p2A_TorusSite N × Fin 4)).noncommProd
          (fun b ↦ 1 + (Real.sqrt (p2N_y K b.2) - 1) • p2N_P b.1 (b.1 + p2N_tu N b.2)) hcomm
          (∏ a, (1 + MvPolynomial.X a))) ∧
      ∀ z : p2A_TorusSite N → ℂ, (∀ a, ‖z a‖ < 1) →
        MvPolynomial.aeval z (p2N_Qmv N (p2N_y K)) ≠ 0 := by
  have h := p2N_edge_product_real N K hK
  exact ⟨h.1, ⟨_, h.2⟩, (p2N_lee_yang N (p2N_y K) fun i ↦ p2O_y_mem K hK i).1⟩

/-- (Appendix H l.175-176) "The bound on the magnetization per spin is independent of the number of
neighbours": on every four-dimensional torus and for `K_i ≥ 0` the magnetization per spin is the
derivative of the finite-volume pressure and is at most one in absolute value; hence the moments of
the folded zeros satisfy `0 ≤ m_{V,n} ≤ 1/√(n+1)`, as in three dimensions. -/
theorem p2O_mag_four (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (K : Fin 4 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∀ h : ℝ, HasDerivAt (p2N_psiT N K) (p2N_mag N K h) h ∧ |p2N_mag N K h| ≤ 1) ∧
      ∀ n : ℕ, 0 ≤ p2N_mom N K n ∧ p2N_mom N K n ≤ 1 / Real.sqrt (n + 1) := by
  exact ⟨fun h ↦ ⟨(p2N_magnetization N K hK h).1, (p2N_magnetization N K hK h).2.2.1⟩,
    p2N_moment_bound N K hK⟩

/-- **(eq:directional-pressure) in four dimensions** (Appendix H l.171-174): for `0 ≤ K_i < ∞`, so
`0 < y_i ≤ 1`, `t = e^{-2h}` and every real `h`, with `η = 1/(4 cosh² h)`: the limit defining
`ψ_{4D}(𝐊, h)` exists, over boxes and over tori; `ψ_{4D}(𝐊, h) = log(2 cosh h) - ¼ log Y_4 - Σ_{n ≥
1} C_n^{(4)}(𝐲) η^n/n`, absolutely convergent; and the truncations at order `M ≥ 1` satisfy `0 ≤
ψ_{4D,M} - ψ_{4D} ≤ 1/√M`. -/
theorem p2O_pressure_four (K : Fin 4 → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    Tendsto (fun L : Fin 4 → ℕ ↦
        Real.log (p2N_ZF (p2N_box L) K h) / ((∏ i, L i : ℕ) : ℝ)) atTop (𝓝 (p2N_psi K h)) ∧
      Tendsto (fun L : Fin 4 → ℕ ↦ p2N_psiT (fun i ↦ L i + 1) K h) atTop (𝓝 (p2N_psi K h)) ∧
      (Summable fun n : ℕ ↦
        |p2N_ev (p2N_y K) (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) * p2N_eta h ^ (n + 1)|) ∧
      p2N_psi K h = Real.log (2 * Real.cosh h) - 1 / 4 * Real.log (∏ i, p2N_y K i) -
        ∑' n : ℕ, p2N_ev (p2N_y K) (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) * p2N_eta h ^ (n + 1) ∧
      ∀ M : ℕ, 1 ≤ M → 0 ≤ p2N_psiN M K h - p2N_psi K h ∧
        p2N_psiN M K h - p2N_psi K h ≤ 1 / Real.sqrt M := by
  obtain ⟨h1, h2, h3⟩ := p2N_directional_pressure K hK h
  refine ⟨p2N_psi_tendsto K hK h, p2N_psiT_tendsto K hK h,
    (summable_nat_add_iff (f := fun n : ℕ ↦
      |p2N_ev (p2N_y K) (p2N_C 4 n) / (n : ℝ) * p2N_eta h ^ n|) 1).2 h1, ?_,
    fun M hM ↦ ⟨(h3 M hM).1, (h3 M hM).2.2⟩⟩
  rw [h2, p2O_tsum_shift (fun n : ℕ ↦ p2N_ev (p2N_y K) (p2N_C 4 n) / (n : ℝ) * p2N_eta h ^ n)
    (by simp)]

/-! ### The pressure from the balanced residues (H.18) -/

/-- **(Appendix H l.176-186)** "Substituting the recovered coefficients gives the pressure for
anisotropic ferromagnetic couplings and any real magnetic field": `ψ_{4D}(𝐊, h) = log(2 cosh h) - ¼
log Y_4 - Σ_{n ≥ 1} (1/(n (4 cosh² h)^n)) Σ_{𝐤 ∈ {0,…,n}⁴} 𝐲^𝐤 bal_{2^{9n}}(b^A_{n,𝐤})`, for any
choice of integers `N_n ≥ n` in the definition of the residues `b^A_{n,𝐤} = p2O_bA n N_n 𝐤`; the
series over `n` converges absolutely. The sum over `n ≥ 1` is written with `n + 1`, `n ≥ 0`.
`p2N_psi K h` is a genuine limit: first clause of `p2O_pressure_four`, i.e. `p2N_psi_tendsto`. -/
theorem p2O_pressure_residues (K : Fin 4 → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) (N : ℕ → ℕ)
    (hN : ∀ n, n ≤ N n) :
    (Summable fun n : ℕ ↦ |1 / (((n + 1 : ℕ) : ℝ) * (4 * Real.cosh h ^ 2) ^ (n + 1)) *
        ∑ k ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1 + 1),
          (∏ i, p2N_y K i ^ k i) *
            (exAA_bal (2 ^ (9 * (n + 1))) (p2O_bA (n + 1) (N (n + 1)) k) : ℝ)|) ∧
      p2N_psi K h = Real.log (2 * Real.cosh h) - 1 / 4 * Real.log (∏ i, p2N_y K i) -
        ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) * (4 * Real.cosh h ^ 2) ^ (n + 1)) *
          ∑ k ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1 + 1),
            (∏ i, p2N_y K i ^ k i) *
              (exAA_bal (2 ^ (9 * (n + 1))) (p2O_bA (n + 1) (N (n + 1)) k) : ℝ) := by
  obtain ⟨-, -, h1, h2, -⟩ := p2O_pressure_four K hK h
  have key : ∀ n : ℕ, p2N_ev (p2N_y K) (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) *
      p2N_eta h ^ (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) * (4 * Real.cosh h ^ 2) ^ (n + 1)) *
        ∑ k ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1 + 1),
          (∏ i, p2N_y K i ^ k i) *
            (exAA_bal (2 ^ (9 * (n + 1))) (p2O_bA (n + 1) (N (n + 1)) k) : ℝ) := by
    intro n
    have h3 : ∑ k ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1 + 1),
        (∏ i, p2N_y K i ^ k i) *
          (exAA_bal (2 ^ (9 * (n + 1))) (p2O_bA (n + 1) (N (n + 1)) k) : ℝ) =
        p2N_ev (p2N_y K) (p2N_C 4 (n + 1)) := by
      rw [p2O_C_expansion_eval]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← (p2O_pack_aniso (n + 1) (N (n + 1)) (by omega) (hN _) k fun i ↦ by
        have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)
        omega).1, mul_comm]
    rw [h3, p2N_eta, div_pow, one_pow]
    ring
  simp only [← key]
  exact ⟨h1, h2⟩

/-! ### The isotropic pressure (H.27) -/

/-- (Appendix H l.253-254) With `ξ = (1 - y) η` and `𝓕_4^iso(ξ, y) = Σ_{n ≥ 1} B_n^{(4)}(y) ξ^n/n`:
`𝓕_4(η, y, y, y, y) = 𝓕_4^iso((1 - y) η, y)`, as formal series in `η` over `ℚ[y]`. -/
theorem p2O_Fiso_series :
    PowerSeries.map (MvPolynomial.aeval (fun _ : Fin 4 ↦ (X : ℚ[X]))).toRingHom (p2N_F 4) =
      PowerSeries.rescale (1 - X : ℚ[X]) p2O_Fiso := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, p2N_F, p2O_Fiso, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h0 : n ≠ 0 := hn.ne'
    simp only [h0, ↓reduceIte]
    have h1 := congrArg (mapRingHom (Int.castRingHom ℚ)) (p2O_B_spec n hn).1
    rw [p2O_ev_hom] at h1
    change MvPolynomial.aeval (fun _ : Fin 4 ↦ (X : ℚ[X])) ((n : ℚ)⁻¹ • p2N_toQ 4 (p2N_C 4 n)) = _
    rw [map_smul, p2O_aeval_toQ, mul_smul_comm]
    congr 1
    simpa using h1

/-- **(Appendix H l.255-260)** The isotropic pressure in four dimensions, for `0 < y ≤ 1` (`K = -¼
log y = p2D_K y` for all four axes) and every real `h`: `ψ_{4D}^iso(y, h) = log(2 cosh h) - log y -
𝓕_4^iso((1 - y)/(4 cosh² h), y)`, the series `𝓕_4^iso(ξ, y) = Σ_{n ≥ 1} B_n^{(4)}(y) ξ^n/n` being
absolutely convergent there. "The error estimate in (eq:directional-pressure) includes `h = 0`": for
every real `h` the partial sum of order `M ≥ 1` exceeds the pressure by at most `1/√M`.
`p2N_psi` is a genuine limit at these couplings: first clause of `p2O_pressure_four`
(`p2N_psi_tendsto` at `d = 4`). -/
theorem p2O_pressure_iso (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    (Summable fun n : ℕ ↦ |aeval y (p2O_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)|) ∧
      p2N_psi (fun _ : Fin 4 ↦ p2D_K y) h = Real.log (2 * Real.cosh h) - Real.log y -
        ∑' n : ℕ, aeval y (p2O_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
          ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1) ∧
      ∀ M : ℕ, 1 ≤ M →
        0 ≤ Real.log (2 * Real.cosh h) - Real.log y -
            ∑ n ∈ Finset.Icc 1 M, aeval y (p2O_B n) / (n : ℝ) *
              ((1 - y) / (4 * Real.cosh h ^ 2)) ^ n - p2N_psi (fun _ : Fin 4 ↦ p2D_K y) h ∧
          Real.log (2 * Real.cosh h) - Real.log y -
            ∑ n ∈ Finset.Icc 1 M, aeval y (p2O_B n) / (n : ℝ) *
              ((1 - y) / (4 * Real.cosh h ^ 2)) ^ n - p2N_psi (fun _ : Fin 4 ↦ p2D_K y) h ≤
            1 / Real.sqrt M := by
  obtain ⟨hK0, hKy, -⟩ := p2D_K_spec hy.1 hy.2
  have hyK : p2N_y (fun _ : Fin 4 ↦ p2D_K y) = fun _ ↦ y := by
    funext _
    exact hKy
  obtain ⟨-, -, h1, h2, h3⟩ := p2O_pressure_four (fun _ : Fin 4 ↦ p2D_K y) (fun _ ↦ hK0) h
  have key : ∀ n : ℕ, 1 ≤ n → p2N_ev (p2N_y fun _ : Fin 4 ↦ p2D_K y) (p2N_C 4 n) / (n : ℝ) *
      p2N_eta h ^ n = aeval y (p2O_B n) / (n : ℝ) * ((1 - y) / (4 * Real.cosh h ^ 2)) ^ n := by
    intro n hn
    have h4 := congrArg (aeval y) (p2O_B_spec n hn).1
    rw [p2O_aeval_diag, map_mul, map_pow, map_sub, map_one, aeval_X] at h4
    rw [hyK, h4, p2N_eta, div_pow, div_pow, one_pow]
    ring
  have hlog : 1 / 4 * Real.log (∏ i, p2N_y (fun _ : Fin 4 ↦ p2D_K y) i) = Real.log y := by
    rw [hyK, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.log_pow]
    push_cast
    ring
  have key1 := fun n : ℕ ↦ key (n + 1) (by omega)
  simp only [key1] at h1 h2
  rw [hlog] at h2
  refine ⟨h1, h2, fun M hM ↦ ?_⟩
  have h5 : p2N_psiN M (fun _ : Fin 4 ↦ p2D_K y) h = Real.log (2 * Real.cosh h) - Real.log y -
      ∑ n ∈ Finset.Icc 1 M, aeval y (p2O_B n) / (n : ℝ) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ n := by
    rw [p2N_psiN, hlog]
    refine congrArg _ (Finset.sum_congr rfl fun n hn ↦ key n (Finset.mem_Icc.1 hn).1)
  rw [← h5]
  exact h3 M hM

end Ising3D
