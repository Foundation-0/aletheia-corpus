import Ising.PaperII.Cubic.AnalyticPressure.ZeroFree
import Ising.Shared.Anisotropic.Domain.Domain
import Ising.PaperII.Cubic.BoundaryRecursion.Limit
import Ising.PaperII.Cubic.Lattices.Bridge
import Ising.Shared.Lattice.Series.TendstoIsoCoeff

/-!
# Identification of the formal and real pressures (stage AF, Theorem 6.4)

Paper: Theorem `bulk:analytic` of `manuscript/cubic_ising_ams.tex` (tex 1243-1330). Write
`𝒟 = {t ∈ ℂ³ : max_i |t_i| < 1/24}` (`cubAF_D`), `Φ₃^a(t) = Σ_α [t^α]Φ₃ · t^α`
(`cubAF_Phi3a`) and `f_L^a(t) = L⁻³ 𝓛_{C_L}(t)` (`cubAF_fa`).

* Clause 1 (`cubAF_summable_Phi3a`, `cubAF_tendstoLocallyUniformlyOn_partialSums`,
  `cubAF_tendstoLocallyUniformlyOn_partialSums_norm`, `cubAF_analyticOnNhd_Phi3a`): the series
  `Φ₃` converges absolutely and locally uniformly on `𝒟`, and its sum is holomorphic.
* Clause 2 (`cubAF_tendstoLocallyUniformlyOn_fa`): `f_L^a → Φ₃^a` locally uniformly on `𝒟`.
* Clause 3 (`cubAF_Phi3a_eq_phi3`): `Φ₃^a = φ₃` on `[0, 1/24)³`.
* Clause 4 (`cubAF_abs_coeff_F3_le`): `|[z^k] F₃| ≤ (log 2) 24^k`.

Proof. The statements are restrictions of results of the library on the larger polydisc
`|t_i| ≤ 11/100` (combined manuscript, Lemma `aniso:analytic`). By the bridge
`Φ₃ = expand 2 f` (`cubAB_Phi3_eq_expand`) only the doubled multi-indices `α = 2m` occur in
`Φ₃`, and `[t^{2m}]Φ₃ · t^{2m} = [q^m]f · (t²)^m`; so the `Φ₃`-series at `t` is the reindexed
`f`-series at `t² = (t_1², t_2², t_3²)`, which converges absolutely for `|t_i|² ≤ 121/10000`
(`combD_summable_norm_htFreeEnergy`). Locally uniform convergence is the Weierstrass M-test on
the closed sup-norm balls of radius `r < 1/24`, with the majorant given by the series at
`(r, r, r)`; holomorphy is `combD_analyticOnNhd_of_summable`.

For clause 2, the cube graph `C_L` is loopless with all degrees at most `6`, and its
even-subgraph polynomial at the directional specialisation `x_e = t_{dir e}` is the library's
`htPolynomial` of the cube (`cubAF_an_evalP_spec`). On the connected set `𝒟` both
`t ↦ 𝓛_{C_L}(t)` and the sum of the formal series `log Z^{HT}_{C_L}` are continuous logarithms of
this polynomial vanishing at `0`, hence equal (`cubAF_an_logP_eq_tsum`). Clause 2 is then the
library's box convergence `comb_aniso_box_tendsto` restricted to `𝒟`. For real
`t ∈ [0, 1/24)³` the formal series has real terms, so its sum is a real logarithm of
`P^□_L(t)`, i.e. `f_L^a(t) = f_L(t)` (`cubAF_an_fa_ofReal`); clause 3 follows from uniqueness of
limits and the real thermodynamic limit `cubAD_tendsto_f`.

For clause 4 we use the root-counting bound of the library: on the line `(R, R, R)`,
`R = (14/125)²`, the zero-freeness of the even-subgraph polynomial gives
`|[s^n] log Z_{box}(s, s, s)| Rⁿ ≤ |bonds| ≤ 3 |box|`, hence `|[tⁿ] p| ≤ 3 R⁻ⁿ` in the
thermodynamic limit (`cubAF_an_abs_coeff_isotropicSeries_le`). Since `[z^{2n}] F₃ = [tⁿ] p`,
the odd coefficients and the constant term vanish, and `3 (125/14)^{2n} ≤ (log 2) 24^{2n}` for
`n ≥ 1`.
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology

/-! ### The coefficients of `Φ₃` -/

/-- `[t^{2m}] Φ₃ = [q^m] f`: the coefficients of `Φ₃` at doubled multi-indices are those of the
reduced free energy `f = htFreeEnergy`. -/
theorem cubAF_an_coeff_Phi3_two_smul (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff (2 • m) cubAB_Phi3 = MvPowerSeries.coeff m htFreeEnergy := by
  rw [cubAB_Phi3_eq_expand, MvPowerSeries.coeff_expand_smul]

/-- `[t^α] Φ₃ = 0` unless `α = 2m` is a doubled multi-index. -/
theorem cubAF_an_coeff_Phi3_eq_zero (α : Fin 3 →₀ ℕ)
    (hα : α ∉ Set.range fun m : Fin 3 →₀ ℕ ↦ 2 • m) : MvPowerSeries.coeff α cubAB_Phi3 = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ 2 ∣ α i := by
    by_contra h
    push Not at h
    apply hα
    refine ⟨Finsupp.equivFunOnFinite.symm fun i ↦ α i / 2, ?_⟩
    ext i
    simp only [Finsupp.smul_apply, Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (h i)
  rw [cubAB_Phi3_eq_expand]
  exact MvPowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hi

/-- The term of index `2m` of the `Φ₃`-series at `t` is the term of index `m` of the
`f`-series at `t² = (t_1², t_2², t_3²)`. -/
theorem cubAF_an_term_two_smul (t : Fin 3 → ℂ) (m : Fin 3 →₀ ℕ) :
    ((MvPowerSeries.coeff (2 • m) cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ (2 • m) i =
      ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (t i ^ 2) ^ m i := by
  rw [cubAF_an_coeff_Phi3_two_smul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul]

/-- The terms of the `Φ₃`-series vanish off the doubled multi-indices. -/
theorem cubAF_an_term_eq_zero (t : Fin 3 → ℂ) (α : Fin 3 →₀ ℕ)
    (hα : α ∉ Set.range fun m : Fin 3 →₀ ℕ ↦ 2 • m) :
    ((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i = 0 := by
  rw [cubAF_an_coeff_Phi3_eq_zero α hα, Rat.cast_zero, zero_mul]

/-- `Φ₃^a(t) = Σ_m [q^m] f · (t²)^m`: the sum of `Φ₃` at `t` is the sum of the reduced free
energy at the squared point (for every `t`; both sides are `tsum`s of reindexed families). -/
theorem cubAF_an_Phi3a_eq (t : Fin 3 → ℂ) :
    cubAF_Phi3a t = ∑' m : Fin 3 →₀ ℕ,
      ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (t i ^ 2) ^ m i := by
  rw [cubAF_Phi3a, ← combD_two_smul_injective.tsum_eq (f := fun α : Fin 3 →₀ ℕ ↦
    ((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i) fun α hα ↦ by
      by_contra h
      exact hα (cubAF_an_term_eq_zero t α h)]
  exact tsum_congr fun m ↦ cubAF_an_term_two_smul t m

/-- Absolute convergence of the `Φ₃`-series at `t` is absolute convergence of the `f`-series at
`t²`. -/
theorem cubAF_an_summable_norm_iff (t : Fin 3 → ℂ) :
    (Summable fun α : Fin 3 →₀ ℕ ↦
        ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖) ↔
      Summable fun m : Fin 3 →₀ ℕ ↦
        ‖((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (t i ^ 2) ^ m i‖ := by
  rw [← combD_two_smul_injective.summable_iff fun α hα ↦ by
    rw [cubAF_an_term_eq_zero t α hα, norm_zero]]
  exact Iff.of_eq (congrArg Summable (funext fun m ↦ by
    simp only [Function.comp_apply, cubAF_an_term_two_smul t m]))

/-- The series `Φ₃` converges absolutely on the closed polydisc `|t_i| ≤ 11/100` (there
`|t_i²| ≤ 121/10000`). -/
theorem cubAF_an_summable_norm_of_le (t : Fin 3 → ℂ) (ht : ∀ i, ‖t i‖ ≤ 11 / 100) :
    Summable fun α : Fin 3 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖ := by
  rw [cubAF_an_summable_norm_iff]
  refine combD_summable_norm_htFreeEnergy _ fun d ↦ ?_
  rw [norm_pow]
  have h := ht d
  have h0 := norm_nonneg (t d)
  nlinarith

/-! ### The polydisc `𝒟` and locally uniform convergence -/

/-- `𝒟` is the open ball of radius `1/24` about `0` for the sup norm of `ℂ³`. -/
theorem cubAF_an_D_eq_ball : cubAF_D = Metric.ball (0 : Fin 3 → ℂ) (1 / 24) := by
  ext t
  rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
  rfl

/-- Monotonicity of a monomial term: `|c y^α| ≤ |c r^α|` when every `|y_i| ≤ r`. -/
theorem cubAF_an_norm_term_le (c : ℂ) (α : Fin 3 →₀ ℕ) (y : Fin 3 → ℂ) (r : ℝ)
    (hy : ∀ i, ‖y i‖ ≤ r) : ‖c * ∏ i, y i ^ α i‖ ≤ ‖c * ∏ i, (r : ℂ) ^ α i‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hy 0)
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ ?_) (norm_nonneg _)
  rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

/-- Uniform convergence on every closed ball `‖t‖ ≤ r`, `0 ≤ r < 1/24`, implies locally uniform
convergence on `𝒟`: every point of `𝒟` has a neighbourhood inside such a ball. -/
theorem cubAF_an_tendstoLocallyUniformlyOn_of_closedBall {β : Type*} [UniformSpace β]
    {F : Finset (Fin 3 →₀ ℕ) → (Fin 3 → ℂ) → β} {f : (Fin 3 → ℂ) → β}
    (h : ∀ r : ℝ, 0 ≤ r → r < 1 / 24 → TendstoUniformlyOn F f atTop (Metric.closedBall 0 r)) :
    TendstoLocallyUniformlyOn F f atTop cubAF_D := by
  intro u hu x hx
  rw [cubAF_an_D_eq_ball, mem_ball_zero_iff] at hx
  refine ⟨Metric.ball x ((1 / 24 - ‖x‖) / 2), mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (by linarith)), ?_⟩
  refine (h ((‖x‖ + 1 / 24) / 2) (by positivity) (by linarith) u hu).mono fun n hn y hy ↦
    hn y ?_
  rw [mem_closedBall_zero_iff]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have := norm_le_insert' y x
  linarith

/-! ### Clause 1: absolute and locally uniform convergence, holomorphy -/

/-- **Theorem 6.4, absolute convergence** (tex 1246-1251): the series `Σ_α [t^α]Φ₃ t^α`
converges absolutely at every point of `𝒟 = {max_i |t_i| < 1/24}`. -/
theorem cubAF_summable_Phi3a {t : Fin 3 → ℂ} (ht : t ∈ cubAF_D) :
    Summable fun α : Fin 3 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖ :=
  cubAF_an_summable_norm_of_le t fun i ↦ (ht i).le.trans (by norm_num)

/-- The point `(r, r, r)` lies in `𝒟` for `0 ≤ r < 1/24`. -/
theorem cubAF_an_const_mem_D {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 24) :
    (fun _ ↦ (r : ℂ)) ∈ cubAF_D := fun _ ↦ by
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]

/-- Weierstrass M-test: the partial sums of `Φ₃` converge uniformly on the closed ball
`‖t‖ ≤ r`, `0 ≤ r < 1/24`, with majorant the absolute series at `(r, r, r)`. -/
theorem cubAF_an_tendstoUniformlyOn_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 24) :
    TendstoUniformlyOn
      (fun (s : Finset (Fin 3 →₀ ℕ)) (t : Fin 3 → ℂ) ↦
        ∑ α ∈ s, ((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i)
      cubAF_Phi3a atTop (Metric.closedBall 0 r) := by
  refine tendstoUniformlyOn_tsum (cubAF_summable_Phi3a (cubAF_an_const_mem_D hr0 hr))
    fun α y hy ↦ cubAF_an_norm_term_le _ α y r fun i ↦ ?_
  rw [mem_closedBall_zero_iff] at hy
  exact (norm_le_pi_norm y i).trans hy

/-- Weierstrass M-test for the absolute series: the partial sums of `Σ_α |[t^α]Φ₃ t^α|`
converge uniformly on the closed ball `‖t‖ ≤ r`, `0 ≤ r < 1/24`. -/
theorem cubAF_an_tendstoUniformlyOn_closedBall_norm {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 24) :
    TendstoUniformlyOn
      (fun (s : Finset (Fin 3 →₀ ℕ)) (t : Fin 3 → ℂ) ↦
        ∑ α ∈ s, ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖)
      (fun t ↦ ∑' α : Fin 3 →₀ ℕ,
        ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖) atTop
      (Metric.closedBall 0 r) := by
  refine tendstoUniformlyOn_tsum (cubAF_summable_Phi3a (cubAF_an_const_mem_D hr0 hr))
    fun α y hy ↦ ?_
  rw [norm_norm]
  refine cubAF_an_norm_term_le _ α y r fun i ↦ ?_
  rw [mem_closedBall_zero_iff] at hy
  exact (norm_le_pi_norm y i).trans hy

/-- **Theorem 6.4, locally uniform convergence** (tex 1246-1251): the partial sums of `Φ₃` over
finite sets of exponents converge to `Φ₃^a` locally uniformly on `𝒟`. -/
theorem cubAF_tendstoLocallyUniformlyOn_partialSums :
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin 3 →₀ ℕ)) (t : Fin 3 → ℂ) ↦
        ∑ α ∈ s, ((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i)
      cubAF_Phi3a atTop cubAF_D :=
  cubAF_an_tendstoLocallyUniformlyOn_of_closedBall fun _ hr0 hr ↦
    cubAF_an_tendstoUniformlyOn_closedBall hr0 hr

/-- **Theorem 6.4, absolute local uniform convergence** (tex 1246-1251): the partial sums of the
absolute series `Σ_α |[t^α]Φ₃ t^α|` converge locally uniformly on `𝒟`. -/
theorem cubAF_tendstoLocallyUniformlyOn_partialSums_norm :
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin 3 →₀ ℕ)) (t : Fin 3 → ℂ) ↦
        ∑ α ∈ s, ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖)
      (fun t ↦ ∑' α : Fin 3 →₀ ℕ,
        ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖) atTop cubAF_D :=
  cubAF_an_tendstoLocallyUniformlyOn_of_closedBall fun _ hr0 hr ↦
    cubAF_an_tendstoUniformlyOn_closedBall_norm hr0 hr

/-- **Theorem 6.4, holomorphy** (tex 1250-1251): the sum `Φ₃^a` is holomorphic (analytic) on
`𝒟`. -/
theorem cubAF_analyticOnNhd_Phi3a : AnalyticOnNhd ℂ cubAF_Phi3a cubAF_D :=
  combD_analyticOnNhd_of_summable _ (1 / 24) fun _ ht ↦ cubAF_summable_Phi3a ht

/-! ### The cube graph -/

/-- The cube graph `C_L` is loopless. -/
theorem cubAF_an_not_isDiag (L : ℕ) : ∀ e ∈ cubAF_cubeEdges L, ¬ e.IsDiag :=
  fun e he ↦ (latticeEdges_valid _ e he).1

/-- Every vertex has degree at most `6` in the nearest-neighbour graph of a region of `ℤ³`: the
edges at `u` are among `{u, u + e_i}` and `{u - e_i, u}`. -/
theorem cubAF_an_deg_latticeEdges_le (Λ : Finset Site) (u : Site) :
    cubAA_deg (latticeEdges Λ) u ≤ 6 := by
  classical
  have hsub : (latticeEdges Λ).filter (fun e ↦ u ∈ e) ⊆
      Finset.univ.image (fun i : Fin 3 ↦ s(u, u + unitVec i)) ∪
        Finset.univ.image (fun i : Fin 3 ↦ s(u - unitVec i, u)) := by
    intro e he
    obtain ⟨he, hu⟩ := Finset.mem_filter.1 he
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
    rcases Sym2.mem_iff.1 hu with h | h
    · subst h
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, ?_⟩)
      rw [h, add_sub_cancel_right]
  calc cubAA_deg (latticeEdges Λ) u ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 3 + 3 := add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))

/-- `P_{C_L}` at the directional specialisation `x_e = t_{dir e}` is the high-temperature
polynomial of the cube, `P_{C_L}(t) = Z^{HT}_{C_L}(t)`. -/
theorem cubAF_an_evalP_spec (L : ℕ) (t : Fin 3 → ℂ) :
    cubAF_evalP (cubAF_cubeEdges L) (cubAF_spec L t) =
      MvPolynomial.aeval t (htPolynomial (box fun _ ↦ L)) := by
  rw [← cubAD_P_eq_htPolynomial, cubAD_P, MvPolynomial.aeval_rename, cubAF_evalP, cubAA_P,
    map_sum, cubAA_P, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have heE : e ∈ cubAF_cubeEdges L := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 he
  simp only [MvPolynomial.aeval_X, cubAF_ext, heE, ↓reduceDIte, cubAF_spec, Function.comp_apply]

/-- The cube graph `C_L` has at most `L³` vertices. -/
theorem cubAF_an_card_verts_le (L : ℕ) : (cubAA_verts (cubAF_cubeEdges L)).card ≤ L ^ 3 := by
  calc (cubAA_verts (cubAF_cubeEdges L)).card ≤ (cubAD_cube L).card :=
        Finset.card_le_card fun v hv ↦ by
          obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 hv
          exact (latticeEdges_valid _ e he).2 v hve
    _ = L ^ 3 := by
        rw [cubAD_cube, card_box]
        ring

/-- The uniform bound `|f_L^a(t)| ≤ log 2` on the closed polydisc `max_i |t_i| ≤ 1/24`
(from `|𝓛_{C_L}| ≤ |V(C_L)| log 2`). -/
theorem cubAF_an_norm_fa_le (L : ℕ) {t : Fin 3 → ℂ} (ht : ∀ i, ‖t i‖ ≤ 1 / 24) :
    ‖cubAF_fa L t‖ ≤ Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [cubAF_fa, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, norm_zero]
    exact hlog
  · rw [cubAF_fa, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    calc ‖cubAF_logP (cubAF_cubeEdges L) (cubAF_spec L t)‖
        ≤ (cubAA_verts (cubAF_cubeEdges L)).card * Real.log 2 :=
          cubAF_norm_logP_le _ (cubAF_an_not_isDiag L)
            (cubAF_an_deg_latticeEdges_le (cubAD_cube L)) (x := cubAF_spec L t) fun _ ↦ ht _
      _ ≤ (L : ℝ) ^ 3 * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast cubAF_an_card_verts_le L) hlog
      _ = Real.log 2 * (L : ℝ) ^ 3 := mul_comm _ _

/-! ### Identification of `𝓛_{C_L}` with the formal logarithm -/

/-- The sum of the formal series `log Z^{HT}_Λ` is continuous on `𝒟` (it is holomorphic on the
larger polydisc `|t_i| < 11/100`). -/
theorem cubAF_an_series_continuousOn (Λ : Finset Site) :
    ContinuousOn (fun t : Fin 3 → ℂ ↦ ∑' m : Fin 3 →₀ ℕ,
      ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℂ) * ∏ i, t i ^ m i) cubAF_D :=
  (combD_analyticOnNhd_of_summable _ (11 / 100) fun t ht ↦
    (combD_htLog_summary Λ t fun d ↦ (ht d).le).1).continuousOn.mono
      fun _ ht a ↦ (ht a).trans (by norm_num)

/-- The sum of the formal series `log Z^{HT}_Λ` vanishes at the origin. -/
theorem cubAF_an_series_zero (Λ : Finset Site) :
    ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℂ) *
      ∏ i, (0 : Fin 3 → ℂ) i ^ m i = 0 := by
  rw [tsum_eq_single 0 fun n hn ↦ ?_]
  · simp [combD_coeff_zero_htLog]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (Finsupp.ext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- **Identification on `𝒟`.** For `t ∈ 𝒟`, the holomorphic logarithm `𝓛_{C_L}` at the
directional specialisation is the sum of the formal series `log Z^{HT}_{C_L}` at `t`: both are
continuous logarithms of `P_{C_L}(t)` on the connected set `𝒟` vanishing at `0`. -/
theorem cubAF_an_logP_eq_tsum (L : ℕ) {t : Fin 3 → ℂ} (ht : t ∈ cubAF_D) :
    cubAF_logP (cubAF_cubeEdges L) (cubAF_spec L t) = ∑' m : Fin 3 →₀ ℕ,
      ((MvPowerSeries.coeff m (htLog (box fun _ ↦ L)) : ℚ) : ℂ) * ∏ i, t i ^ m i := by
  have hU : IsPreconnected cubAF_D := by
    rw [cubAF_an_D_eq_ball]
    exact (convex_ball _ _).isPreconnected
  have hE := cubAF_an_not_isDiag L
  have hdeg := cubAF_an_deg_latticeEdges_le (cubAD_cube L)
  refine cubAF_eqOn_of_exp_eq (f := fun s ↦ cubAF_logP (cubAF_cubeEdges L) (cubAF_spec L s))
    hU ?_ (cubAF_an_series_continuousOn _) ?_ (x₀ := 0) ?_ ?_ ht
  · have hc : Continuous (cubAF_spec L) := by
      unfold cubAF_spec
      fun_prop
    exact (cubAF_logP_analyticOnNhd _ hE hdeg).continuousOn.comp hc.continuousOn
      fun s hs e ↦ hs _
  · intro s hs
    rw [cubAF_exp_logP _ hE hdeg (x := cubAF_spec L s) fun e ↦ (hs _).le, cubAF_an_evalP_spec,
      (combD_htLog_summary _ s fun d ↦ (hs d).le.trans (by norm_num)).2.2]
  · intro i
    simp
  · have h0 : cubAF_spec L 0 = 0 := rfl
    rw [h0, cubAF_logP_zero, cubAF_an_series_zero]

/-! ### Clause 2: convergence of the normalised logarithms -/

/-- **Theorem 6.4, convergence of the normalised logarithms** (tex 1252-1254):
`f_L^a = L⁻³ 𝓛_{C_L}(t) → Φ₃^a` locally uniformly on `𝒟`. -/
theorem cubAF_tendstoLocallyUniformlyOn_fa :
    TendstoLocallyUniformlyOn cubAF_fa cubAF_Phi3a atTop cubAF_D := by
  have hsub : cubAF_D ⊆ {x : Fin 3 → ℂ | ∀ a, ‖x a‖ < 11 / 100} :=
    fun x hx a ↦ (hx a).trans (by norm_num)
  refine ((comb_aniso_box_tendsto.mono hsub).congr fun L t ht ↦ ?_).congr_right
    fun t _ ↦ (cubAF_an_Phi3a_eq t).symm
  rw [cubAF_fa, cubAF_an_logP_eq_tsum L ht]

/-! ### Clause 3: real points -/

/-- At a real point with `|t_i| ≤ 11/100` the sum of the formal series `log Z^{HT}_Λ` is the
real logarithm `log Z^{HT}_Λ(t)`: the terms are real and the exponential of the sum is
`Z^{HT}_Λ(t)`. -/
theorem cubAF_an_series_ofReal_eq_log (Λ : Finset Site) (t : Fin 3 → ℝ)
    (ht : ∀ i, |t i| ≤ 11 / 100) :
    ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℂ) * ∏ i, ((t i : ℝ) : ℂ) ^ m i =
      (Real.log (MvPolynomial.aeval t (htPolynomial Λ)) : ℂ) := by
  set s : ℝ := ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℝ) *
    ∏ i, t i ^ m i with hs_def
  have hs : ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℂ) *
      ∏ i, ((t i : ℝ) : ℂ) ^ m i = (s : ℂ) := by
    rw [hs_def, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    push_cast
    rfl
  have hexp := (combD_htLog_summary Λ (fun i ↦ (t i : ℂ)) fun d ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ht d).2.2
  rw [hs] at hexp ⊢
  have hcast : MvPolynomial.aeval (fun i ↦ (t i : ℂ)) (htPolynomial Λ) =
      ((MvPolynomial.aeval t (htPolynomial Λ) : ℝ) : ℂ) :=
    MvPolynomial.aeval_algebraMap_apply (R := ℤ) (A := ℝ) (B := ℂ) t (htPolynomial Λ)
  rw [hcast, ← Complex.ofReal_exp] at hexp
  rw [← Complex.ofReal_injective hexp, Real.log_exp]

/-- `f_L^a(t) = f_L(t)` for real `t ∈ [0, 1/24)³`: the holomorphic logarithm is the real
logarithm `log P^□_L(t)` there. -/
theorem cubAF_an_fa_ofReal (L : ℕ) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i < 1 / 24) :
    cubAF_fa L (fun i ↦ (t i : ℂ)) = (cubAD_f L t : ℂ) := by
  have hD : (fun i ↦ (t i : ℂ)) ∈ cubAF_D := fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht i).1]
    exact (ht i).2
  rw [cubAF_fa, cubAF_an_logP_eq_tsum L hD, cubAF_an_series_ofReal_eq_log _ t
    (fun i ↦ by rw [abs_of_nonneg (ht i).1]; linarith [(ht i).2]), cubAD_f,
    cubAD_P_eq_htPolynomial]
  push_cast
  rfl

/-- **Theorem 6.4, eq. `bulk:analytic-real-identification`** (tex 1255-1258): `Φ₃^a(t) = φ₃(t)`
for `t ∈ [0, 1/24)³`. -/
theorem cubAF_Phi3a_eq_phi3 (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i < 1 / 24) :
    cubAF_Phi3a (fun i ↦ (t i : ℂ)) = (cubAD_phi3 t : ℂ) := by
  have hD : (fun i ↦ (t i : ℂ)) ∈ cubAF_D := fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht i).1]
    exact (ht i).2
  have hIcc : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1 :=
    ⟨fun i ↦ (ht i).1, fun i ↦ show t i ≤ 1 by linarith [(ht i).2]⟩
  have h1 := (cubAF_tendstoLocallyUniformlyOn_fa.tendsto_at hD).congr
    fun L ↦ cubAF_an_fa_ofReal L t ht
  exact tendsto_nhds_unique h1
    ((Complex.continuous_ofReal.tendsto _).comp (cubAD_tendsto_f hIcc))

/-! ### Clause 4: the coefficient bound for `F₃` -/

/-- `[tⁿ] g(t, t, t) = Σ_{|e| = n} [x^e] g`: coefficients of the diagonal specialisation. -/
theorem cubAF_an_coeff_rename_unit (f : MvPowerSeries (Fin 3) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) f) =
      ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n, MvPowerSeries.coeff e f := by
  rw [PowerSeries.coeff_def (s := Finsupp.single () n) (n := n) (by simp),
    MvPowerSeries.coeff_rename]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finsupp.unique_ext_iff,
    Finsupp.single_eq_same, Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum,
    ← Finsupp.degree_mapDomain (fun _ ↦ ()) e, Finsupp.degree_eq_sum, Fintype.sum_unique]
  simp

/-- Root counting on the line `(R, R, R)`, `R = (14/125)²`:
`|[sⁿ] log Z_Λ(s, s, s)| Rⁿ ≤ |bonds Λ|` in the squared variables. -/
theorem cubAF_an_abs_coeff_rename_logSeries_le (Λ : Finset Site) (n : ℕ) :
    |((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        (logSeries (bonds Λ))) : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ n ≤ (bonds Λ).card := by
  have h := abs_sum_coeff_logSeries_line_le (bonds Λ) (fun _ ↦ (14 / 125) ^ 2)
    (combD_halfPoly_ne_zero Λ) 1 one_pos (fun _ ↦ (14 / 125) ^ 2) (fun _ ↦ by positivity)
    (fun _ ↦ by rw [one_mul]) n
  rw [one_pow, mul_one] at h
  have heq : ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
      ((MvPowerSeries.coeff e (logSeries (bonds Λ)) : ℚ) : ℝ) *
        ∏ d : Fin 3, ((14 / 125) ^ 2) ^ e d =
      (∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (logSeries (bonds Λ)) : ℚ) : ℝ)) * ((14 / 125) ^ 2) ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_finsuppAntidiag.1 he).1]
  have hR : (0 : ℝ) < ((14 / 125) ^ 2) ^ n := by positivity
  rw [heq, abs_mul, abs_of_pos hR] at h
  rw [cubAF_an_coeff_rename_unit, Rat.cast_sum]
  exact h

/-- `|[tⁿ] p| · Rⁿ ≤ 3` for the isotropic series `p(t) = f(t, t, t)` and `R = (14/125)²`
(thermodynamic limit of the root-counting bound, with `|bonds| ≤ 3 |box|`). -/
theorem cubAF_an_abs_coeff_isotropicSeries_le (n : ℕ) :
    |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ n ≤ 3 := by
  have hlim : Tendsto (fun L : Fin 3 → ℕ ↦
      |((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        (logSeries (bonds (box L)))) : ℚ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)| *
        ((14 / 125) ^ 2) ^ n) atTop
      (𝓝 (|((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ n)) :=
    ((continuous_abs.tendsto _).comp (tendsto_coeff_rename_logSeries_box n)).mul_const _
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
  have hN : (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    simp only at h0 h1 h2
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h0 h1) h2
  rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_le_iff₀ hN]
  calc _ ≤ ((bonds (box L)).card : ℝ) := cubAF_an_abs_coeff_rename_logSeries_le _ n
    _ ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by exact_mod_cast card_bonds_box_le_three_mul L

/-- **Theorem 6.4, eq. `bulk:pressure-coefficient-bound`** (tex 1259-1263):
`|[z^k] F₃(z)| ≤ (log 2) 24^k` for every `k ≥ 0`. -/
theorem cubAF_abs_coeff_F3_le (k : ℕ) :
    |((PowerSeries.coeff k cubAB_F3 : ℚ) : ℝ)| ≤ Real.log 2 * 24 ^ k := by
  have hlog := Real.log_two_gt_d9
  have hpos : 0 ≤ Real.log 2 * 24 ^ k := by positivity
  rw [cubAB_coeff_F3]
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left n two_pos]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries,
        Rat.cast_zero, abs_zero]
      exact hpos
    · have h := cubAF_an_abs_coeff_isotropicSeries_le n
      have hR : (0 : ℝ) < ((14 / 125) ^ 2) ^ n := by positivity
      have hpow : (112896 / 15625 : ℝ) ≤ (112896 / 15625) ^ n :=
        le_self_pow₀ (by norm_num) hn.ne'
      have hid : (24 : ℝ) ^ (2 * n) * ((14 / 125) ^ 2) ^ n = (112896 / 15625) ^ n := by
        rw [pow_mul, ← mul_pow]
        norm_num
      have key : (3 : ℝ) ≤ Real.log 2 * 24 ^ (2 * n) * ((14 / 125) ^ 2) ^ n := by
        rw [mul_assoc, hid]
        nlinarith
      exact le_of_mul_le_mul_right (h.trans key) hR
  · rw [Rat.cast_zero, abs_zero]
    exact hpos

end Ising3D
