import Ising.Shared.Analyticity.Pressure.LimitVitali
import Ising.Shared.Pressure.Convergence.PressureExists

/-!
# Stage H: analyticity of the pressure from a uniform complex bound

Fix a real coupling `β₀`. The *stage-H data* at `β₀` (`OttLimitData β₀`) are: a radius `ε > 0`,
a constant `M₀`, a sequence of boxes `L N` with all sides tending to infinity, and functions
`g N : ℂ → ℂ` which, for all large `N`, are holomorphic on the disc `|z| < ε` and bounded there
by `M₀`, and whose real parts on the real diameter are asymptotically the normalised
log-partition function differences

  `Re g_N(h) - (log Z_N(β₀ + h) - log Z_N(β₀)) / |Λ_N| → 0`   for every real `|h| < ε`.

The main theorem `ottLimit_analyticAt_isoPressure` says that such data force
`AnalyticAt ℝ isoPressure β₀` (thermodynamic limit `tendsto_pressure` plus the limit theorem
in `OttLimitVitali.lean`; no Montel/Vitali from Mathlib is needed).

Producers can build the data from any of the following (all proved here; a sixth way, from a
zero-free disc of the complex partition functions, is in `OttLimitZeroFree.lean`):

* `ottLimitData_of_re`: `Re g_N(h) = (log Z_N(β₀+h) - log Z_N(β₀)) / |Λ_N|` for large `N`;
* `ottLimitData_of_log`: a holomorphic `G_N` with `‖G_N‖ ≤ M₀ |Λ_N|` on the disc and
  `exp (G_N h) = Z_N(β₀+h) / Z_N(β₀)` for REAL `h` only;
* `ottLimitData_of_partitionFn_log`: the same with the identity
  `exp (G_N z) = Z_N(β₀+z) / Z_N(β₀)` on the whole disc, for the complex-coupling partition
  function `ottLimitPartitionFn`;
* `ottLimitData_of_cube`: the cubes of side `N · s`, every `N ≥ 1`, and
  `g_N h = (log Z_N(β₀+h) - log Z_N(β₀)) / (N s)³` for real `h`;
* `ottLimitData_of_cube_exp`: cubes, every `N ≥ 1`, `‖g_N‖ ≤ M₀` and
  `exp ((N s)³ · g_N z) = Z_N(β₀+z) / Z_N(β₀)` on the disc.
-/

open Filter Topology

namespace Ising3D

/-! ### Boxes and the thermodynamic limit -/

/-- The cubes of side `N · s` (`s ≥ 1`), as boxes, have all sides tending to infinity. -/
theorem ottLimit_tendsto_cube {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ (![N * s, N * s, N * s] : Fin 3 → ℕ)) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (b 0 + b 1 + b 2)] with N hN
  have h1 : N ≤ N * s := Nat.le_mul_of_pos_right N hs
  intro i
  fin_cases i
  · exact le_trans (by omega : b 0 ≤ N) h1
  · exact le_trans (by omega : b 1 ≤ N) h1
  · exact le_trans (by omega : b 2 ≤ N) h1

/-- The number of sites of the cube of side `n`, in the form used by `pressure`. -/
theorem ottLimit_cube_volume (n : ℕ) :
    (((![n, n, n] : Fin 3 → ℕ) 0 * (![n, n, n] : Fin 3 → ℕ) 1 * (![n, n, n] : Fin 3 → ℕ) 2 : ℕ) :
      ℝ) = (n : ℝ) ^ 3 := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  ring

/-- Along boxes whose sides tend to infinity the volume is eventually positive. -/
theorem ottLimit_eventually_volume_pos {L : ℕ → Fin 3 → ℕ} (hL : Tendsto L atTop atTop) :
    ∀ᶠ N in atTop, (0 : ℝ) < ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) := by
  filter_upwards [hL.eventually (eventually_ge_atTop (fun _ ↦ 1))] with N hN
  have h0 : 0 < L N 0 := hN 0
  have h1 : 0 < L N 1 := hN 1
  have h2 : 0 < L N 2 := hN 2
  exact Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos h0 h1) h2)

/-- Along any sequence of boxes whose sides tend to infinity, the normalised difference of the
log-partition functions at two couplings tends to the difference of the pressures. -/
theorem ottLimit_tendsto_log_partitionFn_sub {L : ℕ → Fin 3 → ℕ} (hL : Tendsto L atTop atTop)
    (β₀ β : ℝ) :
    Tendsto (fun N : ℕ ↦ (Real.log (partitionFn (box (L N)) (fun _ ↦ β) 0) -
        Real.log (partitionFn (box (L N)) (fun _ ↦ β₀) 0)) / ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ))
      atTop (𝓝 (isoPressure β - isoPressure β₀)) := by
  have h1 := (tendsto_pressure (fun _ ↦ β) 0).comp hL
  have h2 := (tendsto_pressure (fun _ ↦ β₀) 0).comp hL
  refine (h1.sub h2).congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [sub_div]

/-! ### The stage-H data and the main theorem -/

/-- **Stage-H data at the coupling `β₀`.** A radius `ε > 0`, a bound `M₀`, boxes `L N` with all
sides tending to infinity and functions `g N : ℂ → ℂ` such that, for all large `N`, `g N` is
holomorphic on the disc `|z| < ε` and bounded by `M₀` there, and such that for every real
`|h| < ε` the real part `Re (g N h)` is asymptotically the normalised log-partition function
difference `(log Z_N(β₀ + h) - log Z_N(β₀)) / |Λ_N|` (free boundary, zero field, isotropic). -/
def OttLimitData (β₀ : ℝ) : Prop :=
  ∃ (ε M₀ : ℝ) (L : ℕ → Fin 3 → ℕ) (g : ℕ → ℂ → ℂ), 0 < ε ∧ Tendsto L atTop atTop ∧
    (∀ᶠ N in atTop, DifferentiableOn ℂ (g N) (Metric.ball 0 ε)) ∧
    (∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g N z‖ ≤ M₀) ∧
    ∀ h : ℝ, |h| < ε → Tendsto (fun N : ℕ ↦ (g N (h : ℂ)).re -
      (Real.log (partitionFn (box (L N)) (fun _ ↦ β₀ + h) 0) -
        Real.log (partitionFn (box (L N)) (fun _ ↦ β₀) 0)) / ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ))
      atTop (𝓝 0)

/-- **Stage H.** Stage-H data at `β₀` imply that the isotropic pressure is real-analytic at
`β₀`. -/
theorem ottLimit_analyticAt_isoPressure {β₀ : ℝ} (hdata : OttLimitData β₀) :
    AnalyticAt ℝ isoPressure β₀ := by
  obtain ⟨ε, M₀, L, g, hε, hL, hdiff, hbound, hre⟩ := hdata
  have hF : AnalyticAt ℝ (fun x ↦ isoPressure x - isoPressure β₀) β₀ := by
    refine ottLimit_analyticAt_of_tendsto_re hε g hdiff hbound fun h hh ↦ ?_
    have h1 := (hre h hh).add (ottLimit_tendsto_log_partitionFn_sub hL β₀ (β₀ + h))
    rw [zero_add] at h1
    refine h1.congr fun N ↦ ?_
    ring
  have h2 := hF.add (analyticAt_const (v := isoPressure β₀))
  refine h2.congr (Eventually.of_forall fun x ↦ ?_)
  simp

/-! ### Ways of producing the data -/

/-- Stage-H data from an exact identity for the real parts on the real diameter:
`Re g_N(h) = (log Z_N(β₀ + h) - log Z_N(β₀)) / |Λ_N|` for all large `N`. -/
theorem ottLimitData_of_re {β₀ ε M₀ : ℝ} (hε : 0 < ε) {L : ℕ → Fin 3 → ℕ}
    (hL : Tendsto L atTop atTop) (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (g N) (Metric.ball 0 ε))
    (hbound : ∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g N z‖ ≤ M₀)
    (hre : ∀ h : ℝ, |h| < ε → ∀ᶠ N in atTop, (g N (h : ℂ)).re =
      (Real.log (partitionFn (box (L N)) (fun _ ↦ β₀ + h) 0) -
        Real.log (partitionFn (box (L N)) (fun _ ↦ β₀) 0)) / ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ)) :
    OttLimitData β₀ := by
  refine ⟨ε, M₀, L, g, hε, hL, hdiff, hbound, fun h hh ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hre h hh] with N hN
  rw [hN, sub_self]

/-- If `exp w` is the positive real number `A / B`, then `Re w = log A - log B`. -/
theorem ottLimit_re_eq_log_sub_of_exp_eq {w : ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : Complex.exp w = ((A / B : ℝ) : ℂ)) : w.re = Real.log A - Real.log B := by
  have h1 : Real.exp w.re = A / B := by
    rw [← Complex.norm_exp, h, Complex.norm_real, Real.norm_of_nonneg (div_pos hA hB).le]
  rw [← Real.log_div hA.ne' hB.ne', ← h1, Real.log_exp]

/-- Stage-H data from a **holomorphic logarithm of the partition function ratio**: functions
`G N`, holomorphic on the disc `|z| < ε` and bounded there by `M₀ · |Λ_N|`, with
`exp (G N h) = Z_N(β₀ + h) / Z_N(β₀)` for REAL `|h| < ε` (nothing is asked off the real axis
beyond holomorphy and the bound, and no normalisation `G N 0 = 0` is needed). -/
theorem ottLimitData_of_log {β₀ ε M₀ : ℝ} (hε : 0 < ε) {L : ℕ → Fin 3 → ℕ}
    (hL : Tendsto L atTop atTop) (G : ℕ → ℂ → ℂ)
    (hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (G N) (Metric.ball 0 ε))
    (hbound : ∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε,
      ‖G N z‖ ≤ M₀ * ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ))
    (hexp : ∀ h : ℝ, |h| < ε → ∀ᶠ N in atTop, Complex.exp (G N (h : ℂ)) =
      ((partitionFn (box (L N)) (fun _ ↦ β₀ + h) 0 /
        partitionFn (box (L N)) (fun _ ↦ β₀) 0 : ℝ) : ℂ)) :
    OttLimitData β₀ := by
  have hV := ottLimit_eventually_volume_pos hL
  refine ottLimitData_of_re (M₀ := M₀) hε hL
    (fun N z ↦ G N z / (((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) : ℂ)) ?_ ?_ fun h hh ↦ ?_
  · filter_upwards [hdiff] with N hN using hN.div_const _
  · filter_upwards [hbound, hV] with N hN hVN z hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hVN.le, div_le_iff₀ hVN]
    exact hN z hz
  · filter_upwards [hexp h hh] with N hN
    rw [Complex.div_ofReal_re, ottLimit_re_eq_log_sub_of_exp_eq (partitionFn_pos _ _ _)
      (partitionFn_pos _ _ _) hN]

/-- Stage-H data on the cubes of side `N · s`, in the form of the plan: for every `N ≥ 1`,
`g N` is holomorphic on `|z| < ε`, bounded by `M₀` there, and for real `|h| < ε`
`g N h = (log Z_N(β₀ + h) - log Z_N(β₀)) / (N s)³`. -/
theorem ottLimitData_of_cube {β₀ ε M₀ : ℝ} {s : ℕ} (hε : 0 < ε) (hs : 1 ≤ s) (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ N : ℕ, 1 ≤ N → DifferentiableOn ℂ (g N) (Metric.ball 0 ε))
    (hbound : ∀ N : ℕ, 1 ≤ N → ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g N z‖ ≤ M₀)
    (hreal : ∀ N : ℕ, 1 ≤ N → ∀ h : ℝ, |h| < ε → g N (h : ℂ) =
      (((Real.log (partitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ β₀ + h) 0) -
        Real.log (partitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ β₀) 0)) /
          ((N * s : ℕ) : ℝ) ^ 3 : ℝ) : ℂ)) :
    OttLimitData β₀ := by
  refine ottLimitData_of_re hε (ottLimit_tendsto_cube hs) g
    ((eventually_ge_atTop 1).mono hdiff) ((eventually_ge_atTop 1).mono hbound) fun h hh ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hreal N hN h hh, Complex.ofReal_re, ottLimit_cube_volume]

/-! ### The partition function at complex coupling -/

/-- The free-boundary partition function of the region `Λ` at complex couplings `K` and complex
field `h`: the sum over configurations (sets `S ⊆ Λ` of minus spins) of
`exp (Σ_{⟨x,y⟩} K_d σ_x σ_y + h Σ_x σ_x)`. It extends `partitionFn`
(`ottLimitPartitionFn_ofReal`). -/
noncomputable def ottLimitPartitionFn (Λ : Finset Site) (K : Fin 3 → ℂ) (h : ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset, Complex.exp
    (∑ b ∈ bonds Λ, K b.2 * (spin S b.1 : ℂ) * (spin S (b.1 + unitVec b.2) : ℂ) +
      h * ∑ x ∈ Λ, (spin S x : ℂ))

/-- At real couplings and real field the complex partition function is `partitionFn`. -/
theorem ottLimitPartitionFn_ofReal (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    ottLimitPartitionFn Λ (fun d ↦ (K d : ℂ)) (h : ℂ) = (partitionFn Λ K h : ℂ) := by
  simp only [ottLimitPartitionFn, partitionFn, boltzmann]
  push_cast
  rfl

/-- On the real axis of the isotropic zero-field line the complex partition function is
`partitionFn`. -/
theorem ottLimitPartitionFn_iso_ofReal (Λ : Finset Site) (β₀ h : ℝ) :
    ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + (h : ℂ)) 0 =
      (partitionFn Λ (fun _ ↦ β₀ + h) 0 : ℂ) := by
  have := ottLimitPartitionFn_ofReal Λ (fun _ ↦ β₀ + h) 0
  simpa only [Complex.ofReal_add, Complex.ofReal_zero] using this

/-- The complex partition function is an entire function of the isotropic coupling. -/
theorem ottLimitPartitionFn_differentiable (Λ : Finset Site) (β₀ : ℂ) :
    Differentiable ℂ fun z : ℂ ↦ ottLimitPartitionFn Λ (fun _ ↦ β₀ + z) 0 := by
  unfold ottLimitPartitionFn
  fun_prop

/-- Translating a region does not change its complex partition function (so the regions of the
stage-H data may be replaced by translates, e.g. centred cubes). -/
theorem ottLimitPartitionFn_map_addRight (Λ : Finset Site) (a : Site) (K : Fin 3 → ℂ) (h : ℂ) :
    ottLimitPartitionFn (Λ.map (Equiv.addRight a).toEmbedding) K h =
      ottLimitPartitionFn Λ K h := by
  have hb : bonds (Λ.map (Equiv.addRight a).toEmbedding) =
      (bonds Λ).map ((Equiv.addRight a).prodCongr (Equiv.refl (Fin 3))).toEmbedding := by
    ext b
    simp only [Finset.mem_map_equiv, mem_bonds_iff, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.addRight_symm, Equiv.coe_addRight, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_fst, Prod.map_snd]
    rw [add_right_comm]
  have hs : ∀ (S : Finset Site) (x : Site),
      spin (S.map (Equiv.addRight a).toEmbedding) (x + a) = spin S x := by
    intro S x
    simp [spin, Finset.mem_map_equiv]
  unfold ottLimitPartitionFn
  symm
  refine Finset.sum_nbij' (fun S ↦ S.map (Equiv.addRight a).toEmbedding)
    (fun T ↦ T.map (Equiv.addRight a).symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · exact fun S hS ↦ Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hS))
  · intro T hT
    refine Finset.mem_powerset.2 fun x hx ↦ ?_
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hx
    simpa [Finset.mem_map_equiv] using Finset.mem_powerset.1 hT hx
  · intro S _
    ext x
    simp [Finset.mem_map_equiv]
  · intro S _
    ext x
    simp [Finset.mem_map_equiv]
  · intro S _
    simp only [hb, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodCongr_apply,
      Equiv.coe_addRight, Equiv.refl_apply, Prod.map_fst, Prod.map_snd, add_right_comm _ a, hs]

/-- Stage-H data from a **holomorphic logarithm of the complex partition function ratio**:
functions `G N`, holomorphic on the disc `|z| < ε` and bounded there by `M₀ · |Λ_N|`, with
`exp (G N z) = Z_N(β₀ + z) / Z_N(β₀)` on the disc, for all large `N`. -/
theorem ottLimitData_of_partitionFn_log {β₀ ε M₀ : ℝ} (hε : 0 < ε) {L : ℕ → Fin 3 → ℕ}
    (hL : Tendsto L atTop atTop) (G : ℕ → ℂ → ℂ)
    (hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (G N) (Metric.ball 0 ε))
    (hbound : ∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε,
      ‖G N z‖ ≤ M₀ * ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ))
    (hexp : ∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε, Complex.exp (G N z) =
      ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ) + z) 0 /
        ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ)) 0) :
    OttLimitData β₀ := by
  refine ottLimitData_of_log hε hL G hdiff hbound fun h hh ↦ ?_
  filter_upwards [hexp] with N hN
  have hz : (h : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hh
  have h0 := ottLimitPartitionFn_iso_ofReal (box (L N)) β₀ 0
  simp only [Complex.ofReal_zero, add_zero] at h0
  rw [hN (h : ℂ) hz, ottLimitPartitionFn_iso_ofReal, h0, Complex.ofReal_div]

/-- Stage-H data on the cubes of side `N · s` from the exponential identity: for every `N ≥ 1`,
`g N` is holomorphic on `|z| < ε`, bounded by `M₀` there, and
`exp ((N s)³ · g N z) = Z_N(β₀ + z) / Z_N(β₀)` on the disc (complex partition function). This
is the form produced by a sum of logarithms `g N = (N s)⁻³ Σ_i Log (Ξ(R_i) / Ξ(R_{i-1}))`. -/
theorem ottLimitData_of_cube_exp {β₀ ε M₀ : ℝ} {s : ℕ} (hε : 0 < ε) (hs : 1 ≤ s)
    (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ N : ℕ, 1 ≤ N → DifferentiableOn ℂ (g N) (Metric.ball 0 ε))
    (hbound : ∀ N : ℕ, 1 ≤ N → ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g N z‖ ≤ M₀)
    (hexp : ∀ N : ℕ, 1 ≤ N → ∀ z ∈ Metric.ball (0 : ℂ) ε,
      Complex.exp (((N * s : ℕ) : ℂ) ^ 3 * g N z) =
        ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ) + z) 0 /
          ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ)) 0) :
    OttLimitData β₀ := by
  refine ottLimitData_of_partitionFn_log (M₀ := M₀) hε (ottLimit_tendsto_cube hs)
    (fun N z ↦ ((N * s : ℕ) : ℂ) ^ 3 * g N z) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN using (hdiff N hN).const_mul _
  · filter_upwards [eventually_ge_atTop 1] with N hN z hz
    rw [ottLimit_cube_volume, norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound N hN z hz) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN z hz using hexp N hN z hz

end Ising3D
