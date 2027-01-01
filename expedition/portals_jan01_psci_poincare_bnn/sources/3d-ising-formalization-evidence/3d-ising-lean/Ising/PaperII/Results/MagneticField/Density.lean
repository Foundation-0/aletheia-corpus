import Ising.PaperII.Results.Definitions.FieldIdentification
import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.Shared.HighField.Virial.Main
import Ising.Shared.Pressure.ZeroField.ExtraThermal

set_option autoImplicit false

/-!
# Paper II challenge: C45 to C48 (section 6, the density equation)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ### Helpers: `f_y`, `ρ_y` and the library's `F*_K` -/

/-- `K = couplingOf y ≥ 0` for `0 < y ≤ 1`. -/
theorem chDn_aux_K_nonneg {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 ≤ couplingOf y :=
  Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩

/-- `f_y = F*_K` on the open unit disk, `K = couplingOf y`. -/
theorem chDn_aux_fy_eqOn {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Set.EqOn (fy y) (Ising3D.hfScalar (couplingOf y)) (ball 0 1) := by
  rw [couplingOf_eq_p2D_K]
  exact ch_fy_eq y hy0 hy1

/-- `f_y' = F*_K'` on the open unit disk. -/
theorem chDn_aux_deriv_fy {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) :
    deriv (fy y) t = deriv (Ising3D.hfScalar (couplingOf y)) t :=
  ((chDn_aux_fy_eqOn hy0 hy1).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht))).deriv_eq

/-- `ρ_y(t) = t F*_K'(t)` on the open unit disk. -/
theorem chDn_aux_minusDensity_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) :
    minusDensity y t = t * deriv (Ising3D.hfScalar (couplingOf y)) t := by
  rw [minusDensity, chDn_aux_deriv_fy hy0 hy1 ht]

/-- `m b_m(K) = -G_m(y)` for `m ≥ 1`. -/
theorem chDn_aux_coeff (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (m : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (Ising3D.mayerCoeff (m + 1) (couplingOf y) : ℂ) =
      -((aeval y (G (m + 1)) : ℝ) : ℂ) := by
  have h := Ising3D.p2D_fser_coeff_mayer hy0 hy1 (m + 1)
  rw [(Ising3D.p2D_fser_coeff y (m + 1)).1, ← couplingOf_eq_p2D_K] at h
  rw [← h, ch_G_eq (m + 1) (by omega), ← algebraMap_int_eq, aeval_map_algebraMap]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The power series of `ρ_y`** on the whole open unit disk. -/
theorem chDn_aux_minusDensity_hasSum {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {t : ℂ}
    (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ -((aeval y (G (m + 1)) : ℝ) : ℂ) * t ^ (m + 1)) (minusDensity y t) := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  have hs : Summable fun n : ℕ ↦
      ((n : ℂ) * (Ising3D.mayerCoeff n (couplingOf y) : ℂ)) * t ^ n := by
    refine Summable.of_norm_bounded (g := fun n ↦ ‖t‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg t) ht) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Ising3D.hfScalar_abs_natCast_mul_mayerCoeff_le hK n
  have h := hs.hasSum
  rw [← Ising3D.hfScalar_mul_deriv hK ht, ← chDn_aux_minusDensity_eq hy0 hy1 ht,
    ← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h
  refine h.congr_fun fun m ↦ ?_
  rw [← chDn_aux_coeff y hy0 hy1 m]

/-- The tail of `𝓘_K`: `𝓘_K(r) - c_3 r³ = O(r⁴)` at `r = 0`, for `K ≥ 0`. -/
theorem chDn_aux_kernel_isBigO {K : ℝ} (hK : 0 ≤ K) :
    (fun r : ℂ ↦ latticeCorr K r - (latticeCorrCoeff K 3 : ℂ) * r ^ 3) =O[𝓝 0]
      fun r : ℂ ↦ r ^ 4 := by
  obtain ⟨h0, h1, h2, -⟩ : latticeCorrCoeff K 0 = 0 ∧ latticeCorrCoeff K 1 = 0 ∧
      latticeCorrCoeff K 2 = 0 ∧ _ := Ising3D.blockRed_kernelCoeff_low K
  have hR := Ising3D.blockEq_radius_pos K
  have hρ0 : 0 < Ising3D.blockRed_radius K / 2 := by positivity
  have hρR : Ising3D.blockRed_radius K / 2 < Ising3D.blockRed_radius K := half_lt_self hR
  set ρ0 : ℝ := Ising3D.blockRed_radius K / 2
  have hsum : ∀ r : ℂ, ‖r‖ < Ising3D.blockRed_radius K →
      Summable fun m ↦ (latticeCorrCoeff K m : ℂ) * r ^ m :=
    fun r hr ↦ (Ising3D.blockRed_summable hK hr).2.2
  have hS : Summable fun m : ℕ ↦ ‖(latticeCorrCoeff K (m + 4) : ℂ) * (ρ0 : ℂ) ^ (m + 4)‖ :=
    ((summable_nat_add_iff 4).2 (hsum ρ0 (by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρR))).norm
  refine Asymptotics.IsBigO.of_bound
    ((∑' m : ℕ, ‖(latticeCorrCoeff K (m + 4) : ℂ) * (ρ0 : ℂ) ^ (m + 4)‖) / ρ0 ^ 4) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with r hr
  have hr' : ‖r‖ < ρ0 := mem_ball_zero_iff.1 hr
  have hsr := hsum r (hr'.trans hρR)
  have e : latticeCorr K r - (latticeCorrCoeff K 3 : ℂ) * r ^ 3 =
      ∑' m : ℕ, (latticeCorrCoeff K (m + 4) : ℂ) * r ^ (m + 4) := by
    rw [latticeCorr, ← hsr.sum_add_tsum_nat_add 4]
    simp [Finset.sum_range_succ, h0, h1, h2]
  rw [e]
  refine tsum_of_norm_bounded ((hS.hasSum.div_const (ρ0 ^ 4)).mul_right ‖r ^ 4‖) fun m ↦ ?_
  have hm : ‖r‖ ^ m ≤ ρ0 ^ m := pow_le_pow_left₀ (norm_nonneg r) hr'.le m
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hρ0.le, pow_add, pow_add]
  calc ‖latticeCorrCoeff K (m + 4)‖ * (‖r‖ ^ m * ‖r‖ ^ 4)
      = ‖latticeCorrCoeff K (m + 4)‖ * ‖r‖ ^ m * ‖r‖ ^ 4 := by ring
    _ ≤ ‖latticeCorrCoeff K (m + 4)‖ * ρ0 ^ m * ‖r‖ ^ 4 := by gcongr
    _ = _ := by field_simp

/-! ### Helpers: the finite-volume field derivative -/

/-- The coupling part `K Σ_{{i,j} ∈ E_G} σ_i σ_j` of the exponent of the torus weight. -/
def chDn_aux_energy (L : ℕ) [NeZero L] (K : ℝ) (σ : Torus L → ℤˣ) : ℝ :=
  K * ∑ e ∈ (torusGraph L).edgeFinset,
    Sym2.lift ⟨fun i j ↦ ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e

/-- The total spin `Σ_i σ_i` of a torus configuration. -/
def chDn_aux_mag (L : ℕ) [NeZero L] (σ : Torus L → ℤˣ) : ℝ := ∑ i, ((σ i : ℤ) : ℝ)

/-- The partition function written with `chDn_aux_energy` and `chDn_aux_mag`. -/
theorem chDn_aux_Z_eq (L : ℕ) [NeZero L] (K h : ℝ) :
    torusPartitionFn L K h =
      ∑ σ : Torus L → ℤˣ, Real.exp (chDn_aux_energy L K σ + h * chDn_aux_mag L σ) :=
  rfl

/-- The partition function is positive. -/
theorem chDn_aux_Z_pos (L : ℕ) [NeZero L] (K h : ℝ) : 0 < torusPartitionFn L K h := by
  rw [chDn_aux_Z_eq]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- `Σ_i σ_i = V - 2 #{i : σ_i = -1}`, `V = L³`. -/
theorem chDn_aux_mag_eq (L : ℕ) [NeZero L] (σ : Torus L → ℤˣ) :
    chDn_aux_mag L σ =
      (L : ℝ) ^ 3 - 2 * ((Finset.univ.filter fun i ↦ σ i = -1).card : ℝ) := by
  have h : ∀ i, ((σ i : ℤ) : ℝ) = 1 - 2 * (if σ i = -1 then 1 else 0) := by
    intro i
    rcases Int.units_eq_one_or (σ i) with h | h <;> norm_num [h]
  rw [chDn_aux_mag, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- **The finite-volume field derivative** `∂_h ψ_V = 1 - 2 V⁻¹ ⟨#{σ_i = -1}⟩`. -/
theorem chDn_aux_finitePressure_hasDerivAt (L : ℕ) [NeZero L] (K h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ finitePressure L K h') (1 - 2 * minusFraction L K h) h := by
  have hZ := chDn_aux_Z_pos L K h
  have hV : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) 3
  have hσ : ∀ σ ∈ (Finset.univ : Finset (Torus L → ℤˣ)), HasDerivAt
      (fun h' : ℝ ↦ Real.exp (chDn_aux_energy L K σ + h' * chDn_aux_mag L σ))
      (Real.exp (chDn_aux_energy L K σ + h * chDn_aux_mag L σ) * chDn_aux_mag L σ) h := by
    intro σ _
    have := (((hasDerivAt_id h).mul_const (chDn_aux_mag L σ)).const_add
      (chDn_aux_energy L K σ)).exp
    simpa using this
  have hsum := HasDerivAt.fun_sum hσ
  have hlog := (hsum.log (by rw [← chDn_aux_Z_eq]; exact hZ.ne')).div_const ((L : ℝ) ^ 3)
  have hnum : ∑ σ : Torus L → ℤˣ,
      Real.exp (chDn_aux_energy L K σ + h * chDn_aux_mag L σ) * chDn_aux_mag L σ =
      (L : ℝ) ^ 3 * torusPartitionFn L K h - 2 * ∑ σ : Torus L → ℤˣ,
        ((Finset.univ.filter fun i ↦ σ i = -1).card : ℝ) *
          Real.exp (chDn_aux_energy L K σ + h * chDn_aux_mag L σ) := by
    rw [chDn_aux_Z_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [chDn_aux_mag_eq L σ]
    ring
  rw [← chDn_aux_Z_eq, hnum] at hlog
  have hmf : minusFraction L K h = (∑ σ : Torus L → ℤˣ,
      ((Finset.univ.filter fun i ↦ σ i = -1).card : ℝ) *
        Real.exp (chDn_aux_energy L K σ + h * chDn_aux_mag L σ)) /
      ((L : ℝ) ^ 3 * torusPartitionFn L K h) := rfl
  convert hlog using 1
  · rfl
  · have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hZ' := hZ.ne'
    rw [hmf]
    field_simp

/-- The finite-volume pressure is convex in the field. -/
theorem chDn_aux_finitePressure_convexOn (L : ℕ) [NeZero L] (K : ℝ) :
    ConvexOn ℝ Set.univ (fun h : ℝ ↦ finitePressure L K h) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simp [this]
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simp [this]
  have hV : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) 3
  have h := Ising3D.zeroField_log_sum_exp_le Finset.univ Finset.univ_nonempty
    (fun σ ↦ chDn_aux_energy L K σ + x * chDn_aux_mag L σ)
    (fun σ ↦ chDn_aux_energy L K σ + z * chDn_aux_mag L σ) ha' hb' hab
  have hmix : ∑ σ : Torus L → ℤˣ, Real.exp (a * (chDn_aux_energy L K σ + x * chDn_aux_mag L σ) +
      b * (chDn_aux_energy L K σ + z * chDn_aux_mag L σ)) =
      torusPartitionFn L K (a * x + b * z) := by
    rw [chDn_aux_Z_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    linear_combination (chDn_aux_energy L K σ) * hab
  rw [hmix, ← chDn_aux_Z_eq, ← chDn_aux_Z_eq] at h
  simp only [smul_eq_mul, finitePressure]
  calc Real.log (torusPartitionFn L K (a * x + b * z)) / (L : ℝ) ^ 3
      ≤ (a * Real.log (torusPartitionFn L K x) + b * Real.log (torusPartitionFn L K z)) /
        (L : ℝ) ^ 3 := div_le_div_of_nonneg_right h hV.le
    _ = _ := by ring

/-! ### Helpers: the density equation and the segment integrals -/

/-- `a = y³` for the library's activity constant at `K = couplingOf y`. -/
theorem chDn_aux_act {y : ℝ} (hy0 : 0 < y) : Ising3D.blockRed_act (couplingOf y) = y ^ 3 :=
  gasActivity_couplingOf hy0

/-- `R_K = a²/32 = (y³)²/32` at `K = couplingOf y`. -/
theorem chDn_aux_radius {y : ℝ} (hy0 : 0 < y) :
    Ising3D.blockRed_radius (couplingOf y) = (y ^ 3) ^ 2 / 32 := by
  rw [Ising3D.blockRed_radius, chDn_aux_act hy0]

/-- `e^{Φ_K(r)} = A_K(r)⁶ (1 - r)⁻⁵ e^{𝓘_K(r)}` on the disk `|r| < R_K`. -/
theorem chDn_aux_exp_phi {K : ℝ} (hK : 0 ≤ K) {r : ℂ} (hr : ‖r‖ < Ising3D.blockRed_radius K) :
    Complex.exp (Ising3D.blockRed_bder K r) =
      Ising3D.blockRed_A K r ^ 6 / (1 - r) ^ 5 * Complex.exp (Ising3D.blockRed_kernel K r) := by
  rw [Ising3D.blockRed_bder_eq hK hr, Complex.exp_add, Ising3D.blockEq_exp_g hK hr]

/-- The two forms of the density equation agree on the disk `|r| < R_K`. -/
theorem chDn_aux_form_iff {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {z r : ℂ}
    (hr : ‖r‖ < (y ^ 3) ^ 2 / 32) :
    Ising3D.blockRed_DensityEq (couplingOf y) z r ↔
      r = ((y ^ 3 : ℝ) : ℂ) * z * Complex.exp (blockPhi (couplingOf y) r) := by
  rw [← chDn_aux_radius hy0] at hr
  rw [chS6_blockPhi_eq, chDn_aux_exp_phi (chDn_aux_K_nonneg hy0 hy1) hr]
  unfold Ising3D.blockRed_DensityEq
  rw [chDn_aux_act hy0, mul_div_assoc, mul_assoc]

/-- A function continuous at `0` and vanishing there is eventually small. -/
theorem chDn_aux_small {ρ : ℂ → ℂ} (hc : ContinuousAt ρ 0) (h0 : ρ 0 = 0) {R : ℝ}
    (hR : 0 < R) : ∀ᶠ t in 𝓝 (0 : ℂ), ‖ρ t‖ < R := by
  filter_upwards [hc (ball_mem_nhds (ρ 0) hR)] with t ht
  simpa [h0] using ht

/-- `ρ_y` is analytic at `0`. -/
theorem chDn_aux_md_analyticAt {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    AnalyticAt ℂ (minusDensity y) 0 := by
  have hf : AnalyticAt ℂ (fy y) 0 :=
    (Ising3D.hfScalar_analyticOnNhd (chDn_aux_K_nonneg hy0 hy1) 0
      (mem_ball_self one_pos)).congr
      ((chDn_aux_fy_eqOn hy0 hy1).eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).symm
  exact analyticAt_id.mul hf.deriv

/-- **Fundamental theorem of calculus on a segment**: `∫_0^1 c g'(s c) ds = g(c) - g(0)` when
`g' = dg/dw` is continuous on the disk `|w| < R ∋ c`. -/
theorem chDn_aux_segment_ftc {g g' : ℂ → ℂ} {R : ℝ} {c : ℂ} (hc : ‖c‖ < R)
    (hg : ∀ w : ℂ, ‖w‖ < R → HasDerivAt g (g' w) w) (hg' : ContinuousOn g' (ball 0 R)) :
    ∫ s in (0 : ℝ)..1, c * g' ((s : ℂ) * c) = g c - g 0 := by
  have hmem : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ‖(s : ℂ) * c‖ < R := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖c‖ ≤ 1 * ‖c‖ := by gcongr; exact hs.2
      _ < R := by rwa [one_mul]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * c)) (c * g' ((s : ℂ) * c)) s := by
    intro s hs
    have h1 := (hg _ (hmem s hs)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).mul_const c)
    have h2 := h1.comp_ofReal
    convert h2 using 1
    · rfl
    · ring
  have hcont : ContinuousOn (fun s : ℝ ↦ c * g' ((s : ℂ) * c)) (Set.uIcc 0 1) :=
    continuousOn_const.mul (hg'.comp (by fun_prop) fun s hs ↦ mem_ball_zero_iff.2 (hmem s hs))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp

/-- `B_K' = Φ_K` is continuous on the disk `|r| < R_K`. -/
theorem chDn_aux_bder_continuousOn {K : ℝ} (hK : 0 ≤ K) :
    ContinuousOn (Ising3D.blockRed_bder K) (ball 0 (Ising3D.blockRed_radius K)) := by
  have hd := (Ising3D.blockEq_an_W_differentiableOn hK).clog fun s hs ↦
    Ising3D.blockEq_an_W_mem_slitPlane hK (mem_ball_zero_iff.1 hs)
  exact hd.continuousOn.congr fun s hs ↦ Ising3D.blockEq_an_bder_eq hK
    (Ising3D.blockEq_main_mayerHyp K) (Ising3D.blockEq_main_treeIdHyp K) (mem_ball_zero_iff.1 hs)

/-- `B_K(r) = ∫_0^r Φ_K` along the segment, for `|r| < R_K`. -/
theorem chDn_aux_bfun_eq_integral {K : ℝ} (hK : 0 ≤ K) {r : ℂ}
    (hr : ‖r‖ < Ising3D.blockRed_radius K) :
    Ising3D.blockRed_bfun K r = ∫ s in (0 : ℝ)..1, r * Ising3D.blockRed_bder K ((s : ℂ) * r) := by
  rw [chDn_aux_segment_ftc hr (fun w hw ↦ Ising3D.blockEq_an_bfun_hasDerivAt hK
    (Ising3D.blockEq_main_mayerHyp K) (Ising3D.blockEq_main_treeIdHyp K) hw)
    (chDn_aux_bder_continuousOn hK), Ising3D.blockEq_an_bfun_zero, sub_zero]

/-- `f_y(t) = ∫_0^t ρ_y(s)/s ds` along the segment, for `|t| < 1`. -/
theorem chDn_aux_fy_eq_integral {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {t : ℂ} (ht : ‖t‖ < 1) :
    fy y t = ∫ s in (0 : ℝ)..1, minusDensity y ((s : ℂ) * t) / (s : ℂ) := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  have hint : ∫ s in (0 : ℝ)..1, minusDensity y ((s : ℂ) * t) / (s : ℂ) =
      ∫ s in (0 : ℝ)..1, t * deriv (Ising3D.hfScalar (couplingOf y)) ((s : ℂ) * t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
    have hst : ‖(s : ℂ) * t‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      calc s * ‖t‖ ≤ 1 * ‖t‖ := by gcongr; exact hs.2
        _ < 1 := by rwa [one_mul]
    rw [chDn_aux_minusDensity_eq hy0 hy1 hst]
    field_simp
  have hder : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt (Ising3D.hfScalar (couplingOf y))
      (deriv (Ising3D.hfScalar (couplingOf y)) w) w := fun w hw ↦
    ((Ising3D.hfScalar_differentiableOn hK).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).hasDerivAt
  rw [hint, chDn_aux_segment_ftc ht hder (Ising3D.hfScalar_analyticOnNhd hK).deriv.continuousOn,
    Ising3D.hfScalar_zero hK, sub_zero]
  exact chDn_aux_fy_eqOn hy0 hy1 (mem_ball_zero_iff.2 ht)

/-- **C45 (eq:minus-density, the density of minus spins).** Fix `0 < y ≤ 1` and `t = e^{-2h}`,
`h > 0`. The mean fraction of minus spins converges in the thermodynamic limit to
`ρ_y(t) = t f_y'(t)`, and `ρ_y(t) = -Σ_{m ≥ 1} G_m(y) t^m`, `1 - 2ρ_y(t) = ∂_h ψ_3D(y, h)`. -/
theorem minus_density (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) (hh : 0 < h) :
    Tendsto (fun L : ℕ ↦ ((minusFraction (L + 1) (couplingOf y) h : ℝ) : ℂ)) atTop
      (𝓝 (minusDensity y (Real.exp (-2 * h)))) ∧
    HasSum (fun m : ℕ ↦ -((aeval y (G (m + 1)) : ℝ) : ℂ) * ((Real.exp (-2 * h) : ℝ) : ℂ) ^ (m + 1))
      (minusDensity y (Real.exp (-2 * h))) ∧
    HasDerivAt (fun h' : ℝ ↦ ((pressure3D y h' : ℝ) : ℂ))
      (1 - 2 * minusDensity y (Real.exp (-2 * h))) h := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  have hx0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
  have hx1 : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxn : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hsum := chDn_aux_minusDensity_hasSum hy0 hy1 hxn
  have him : (minusDensity y (Real.exp (-2 * h))).im = 0 := by
    have hz : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (minusDensity y (Real.exp (-2 * h))).im := by
      refine (Complex.hasSum_im hsum).congr_fun fun m ↦ ?_
      have e : -((aeval y (G (m + 1)) : ℝ) : ℂ) * ((Real.exp (-2 * h) : ℝ) : ℂ) ^ (m + 1) =
          ((-(aeval y (G (m + 1))) * Real.exp (-2 * h) ^ (m + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.ofReal_im]
    exact hz.unique hasSum_zero
  have hρ : minusDensity y (Real.exp (-2 * h)) =
      (((minusDensity y (Real.exp (-2 * h))).re : ℝ) : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im, him])
  have hpress : (fun h' : ℝ ↦ pressure3D y h') =
      fun h' : ℝ ↦ Ising3D.pressure (fun _ ↦ couplingOf y) h' :=
    funext fun h' ↦ ch_pressure3D_eq y hy0 hy1 h'
  have hderR : HasDerivAt (fun h' : ℝ ↦ pressure3D y h')
      (1 - 2 * (minusDensity y (Real.exp (-2 * h))).re) h := by
    rw [hpress, chDn_aux_minusDensity_eq hy0 hy1 hxn]
    exact Ising3D.zeroField_pressure_hasDerivAt_field hK hh
  refine ⟨?_, hsum, ?_⟩
  · have hconv := Ising3D.zeroFieldExtra_deriv_tendsto_of_convex
      (f := fun (n : ℕ) (h' : ℝ) ↦ finitePressure (n + 1) (couplingOf y) h')
      (g := fun h' : ℝ ↦ pressure3D y h')
      (a := fun n : ℕ ↦ 1 - 2 * minusFraction (n + 1) (couplingOf y) h)
      (fun n ↦ chDn_aux_finitePressure_convexOn (n + 1) _)
      (Eventually.of_forall fun n ↦ chDn_aux_finitePressure_hasDerivAt (n + 1) _ h)
      (fun z ↦ pressure_in_magnetic_field.1 y ⟨hy0, hy1⟩ z) hderR
    have h2 : Tendsto (fun n : ℕ ↦ minusFraction (n + 1) (couplingOf y) h) atTop
        (𝓝 (minusDensity y (Real.exp (-2 * h))).re) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hconv |>.div_const 2
      convert this using 2 <;> ring
    rw [hρ]
    exact (Complex.continuous_ofReal.tendsto _).comp h2
  · have e : 1 - 2 * minusDensity y (Real.exp (-2 * h)) =
        ((1 - 2 * (minusDensity y (Real.exp (-2 * h))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, ← hρ]
    rw [e]
    exact hderR.ofReal_comp

/-- **C46 (Theorem `thm:density-uniqueness`, uniqueness from the density equation).** Let
`0 < y ≤ 1`, `a = y³`, `q = y⁻¹`. The series `Φ_y`, `Φ_{T₆,y}` and `𝓘_y` of (eq:density-kernel)
converge for `|r| < a²/32`, and there `e^{Φ_y(r)} = A_y(r)⁶ (1 - r)⁻⁵ e^{𝓘_y(r)}`. The functional
equation `ρ = a t e^{Φ_y(ρ)} = a t A_y(ρ)⁶ (1 - ρ)⁻⁵ e^{𝓘_y(ρ)}` (eq:density-functional) has a
unique holomorphic solution near `t = 0` with `ρ(0) = 0`, and it is the physical density
`ρ_y(t)`. Near `t = 0`, with `r = ρ_y(t)`,
`f_y(t) = ∫_0^t ρ_y(s)/s ds = r + ∫_0^r Φ_y(v) dv - r Φ_y(r)` (eq:density-pressure; the integrals
are taken along the segments). If `F` is holomorphic on `𝔻`,
`F(0) = 0` and `t F'(t)` satisfies (eq:density-functional) near zero, then `F = f_y` on `𝔻` and
`3K + F(1⁻) = ψ_3D(y, 0)`. -/
theorem density_uniqueness (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ r : ℂ, ‖r‖ < (y ^ 3) ^ 2 / 32 →
      Summable (fun m : ℕ ↦ (blockPhiCoeff (couplingOf y) m : ℂ) * r ^ m) ∧
      Summable (fun m : ℕ ↦
        ((blockSumTree (couplingOf y) m / m.factorial : ℝ) : ℂ) * r ^ m) ∧
      Summable (fun m : ℕ ↦ (latticeCorrCoeff (couplingOf y) m : ℂ) * r ^ m)) ∧
    (∀ r : ℂ, ‖r‖ < (y ^ 3) ^ 2 / 32 →
      Complex.exp (blockPhi (couplingOf y) r) =
        treeA (couplingOf y) r ^ 6 / (1 - r) ^ 5 * Complex.exp (latticeCorr (couplingOf y) r)) ∧
    AnalyticAt ℂ (minusDensity y) 0 ∧ minusDensity y 0 = 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℂ), minusDensity y t =
      ((y ^ 3 : ℝ) : ℂ) * t * Complex.exp (blockPhi (couplingOf y) (minusDensity y t))) ∧
    (∀ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
      (∀ᶠ t in 𝓝 (0 : ℂ),
        ρ t = ((y ^ 3 : ℝ) : ℂ) * t * Complex.exp (blockPhi (couplingOf y) (ρ t))) →
      ρ =ᶠ[𝓝 0] minusDensity y) ∧
    (∀ᶠ t in 𝓝 (0 : ℂ),
      fy y t = (∫ s in (0 : ℝ)..1, minusDensity y ((s : ℂ) * t) / (s : ℂ)) ∧
      fy y t = minusDensity y t +
        (∫ s in (0 : ℝ)..1,
          minusDensity y t * blockPhi (couplingOf y) ((s : ℂ) * minusDensity y t)) -
        minusDensity y t * blockPhi (couplingOf y) (minusDensity y t)) ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 0 →
      (∀ᶠ t in 𝓝 (0 : ℂ), t * deriv F t =
        ((y ^ 3 : ℝ) : ℂ) * t * Complex.exp (blockPhi (couplingOf y) (t * deriv F t))) →
      Set.EqOn F (fy y) (ball 0 1) ∧
      ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
        3 * couplingOf y + ℓ = pressure3D y 0 := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  have hrad := chDn_aux_radius hy0
  have hR : (0 : ℝ) < (y ^ 3) ^ 2 / 32 := by positivity
  have hmd0 : minusDensity y 0 = 0 := by simp [minusDensity]
  have hsmall := chDn_aux_small (chDn_aux_md_analyticAt hy0 hy1).continuousAt hmd0 hR
  have hmdEq : ∀ᶠ t in 𝓝 (0 : ℂ),
      Ising3D.blockRed_DensityEq (couplingOf y) t (minusDensity y t) := by
    filter_upwards [Ising3D.blockRed_density_physical hK, ball_mem_nhds (0 : ℂ) one_pos]
      with t ht ht1
    rwa [chDn_aux_minusDensity_eq hy0 hy1 (mem_ball_zero_iff.1 ht1)]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, chDn_aux_md_analyticAt hy0 hy1, hmd0, ?_, ?_, ?_, ?_⟩
  · rw [← hrad] at hr
    obtain ⟨h1, -, h3⟩ := Ising3D.blockRed_summable hK hr
    refine ⟨h1, (h1.sub h3).congr fun m ↦ ?_, h3⟩
    simp only [Ising3D.blockRed_bderCoeff, Ising3D.blockRed_kernelCoeff, chS6_blockSumTree_eq]
    push_cast
    ring
  · rw [← hrad] at hr
    exact chDn_aux_exp_phi hK hr
  · filter_upwards [hmdEq, hsmall] with t ht hts
    exact (chDn_aux_form_iff hy0 hy1 hts).1 ht
  · intro ρ hρ hρ0 hρeq
    have e1 : ∀ᶠ t in 𝓝 (0 : ℂ), Ising3D.blockRed_DensityEq (couplingOf y) t (ρ t) := by
      filter_upwards [chDn_aux_small hρ.continuousAt hρ0 hR, hρeq] with t ht1 ht2
      exact (chDn_aux_form_iff hy0 hy1 ht1).2 ht2
    exact Ising3D.blockRed_density_unique hK hρ (chDn_aux_md_analyticAt hy0 hy1) hρ0 hmd0 e1 hmdEq
  · filter_upwards [Ising3D.blockRed_scalar_legendre hK, hsmall, ball_mem_nhds (0 : ℂ) one_pos]
      with t hleg hts ht1
    have ht1' := mem_ball_zero_iff.1 ht1
    refine ⟨chDn_aux_fy_eq_integral hy0 hy1 ht1', ?_⟩
    have hts' : ‖minusDensity y t‖ < Ising3D.blockRed_radius (couplingOf y) := by
      rw [hrad]
      exact hts
    rw [chDn_aux_fy_eqOn hy0 hy1 ht1, hleg, ← chDn_aux_minusDensity_eq hy0 hy1 ht1',
      chDn_aux_bfun_eq_integral hK hts']
    rfl
  · intro F hF hF0 hFeq
    have hdc : ContinuousAt (fun t ↦ t * deriv F t) 0 :=
      continuousAt_id.mul ((hF.deriv isOpen_ball).continuousOn.continuousAt
        (ball_mem_nhds 0 one_pos))
    have heq : ∀ᶠ t in 𝓝 (0 : ℂ),
        Ising3D.blockRed_DensityEq (couplingOf y) t (t * deriv F t) := by
      filter_upwards [chDn_aux_small hdc (by simp) hR, hFeq] with t h1 h2
      exact (chDn_aux_form_iff hy0 hy1 h1).2 h2
    obtain ⟨hEq, -⟩ := Ising3D.blockRed_global_selection hK hF hF0 heq
    have hEq' : Set.EqOn F (fy y) (ball 0 1) := fun t ht ↦
      (hEq ht).trans (chDn_aux_fy_eqOn hy0 hy1 ht).symm
    refine ⟨hEq', pressure3D y 0 - 3 * couplingOf y, ?_, by ring⟩
    have hI : ∀ h ∈ Set.Ioo (1 : ℝ) 2, F ((Real.exp (-2 * h) : ℝ) : ℂ) =
        ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ) := by
      intro h hh
      have hpos : 0 < h := by linarith [hh.1]
      rw [hEq (chU_aux_exp_mem hpos), Ising3D.hfScalar_exp hK hpos, ch_pressure3D_eq y hy0 hy1 h]
      rfl
    exact (pressure_uniqueness_interval y hy0 hy1 1 2 one_pos one_lt_two F hF hI).2.2

/-- **C47 (section 6.5, the first difference between `ℤ³` and `T₆`).** For `0 < y ≤ 1`, `q = y⁻¹`:
`𝓘_y(r) = 12 (q - 1)⁴ r³ + O(r⁴)`; the coefficients of `r⁰, r¹, r²` vanish and that of `r³` is
`3 · 6 · 4 (q - 1)⁴/3! = 12 (q - 1)⁴` (the four-cycles). -/
theorem lattice_correction_square (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    latticeCorrCoeff (couplingOf y) 0 = 0 ∧ latticeCorrCoeff (couplingOf y) 1 = 0 ∧
    latticeCorrCoeff (couplingOf y) 2 = 0 ∧
    latticeCorrCoeff (couplingOf y) 3 = 12 * (y⁻¹ - 1) ^ 4 ∧
    (fun r : ℂ ↦ latticeCorr (couplingOf y) r - 12 * ((y⁻¹ - 1 : ℝ) : ℂ) ^ 4 * r ^ 3) =O[𝓝 0]
      fun r : ℂ ↦ r ^ 4 := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  obtain ⟨h0, h1, h2, h3⟩ := Ising3D.blockRed_kernelCoeff_low (couplingOf y)
  have h3' : latticeCorrCoeff (couplingOf y) 3 = 12 * (y⁻¹ - 1) ^ 4 := by
    rw [chS6_latticeCorrCoeff_eq, h3, ← chS6_pairWeight_eq, pairWeight_couplingOf hy0]
  refine ⟨h0, h1, h2, h3', ?_⟩
  have e : 12 * ((y⁻¹ - 1 : ℝ) : ℂ) ^ 4 = ((latticeCorrCoeff (couplingOf y) 3 : ℝ) : ℂ) := by
    rw [h3']
    push_cast
    ring
  rw [e]
  exact chDn_aux_kernel_isBigO hK

/-- **C48 (section 6.5, the case `y = 1`).** At `y = 1` the correction `𝓘_1` vanishes,
`A_1(r) = 1 - r`, the density equation becomes `ρ = t A_1(ρ)⁶ (1 - ρ)⁻⁵ e^{𝓘_1(ρ)}`, solved by
`t/(1 + t)`, and `ρ_1(t) = t/(1 + t)`. -/
theorem density_at_one :
    (∀ r : ℂ, latticeCorr (couplingOf 1) r = 0) ∧ (∀ r : ℂ, treeA (couplingOf 1) r = 1 - r) ∧
    (∀ᶠ t in 𝓝 (0 : ℂ), t / (1 + t) = t * treeA (couplingOf 1) (t / (1 + t)) ^ 6 /
      (1 - t / (1 + t)) ^ 5 * Complex.exp (latticeCorr (couplingOf 1) (t / (1 + t)))) ∧
    ∀ t : ℂ, ‖t‖ < 1 → minusDensity 1 t = t / (1 + t) := by
  have hK1 : couplingOf 1 = 0 := by simp [couplingOf]
  obtain ⟨hk, -, -⟩ := Ising3D.blockRed_zero_coupling
  have hcorr : ∀ r : ℂ, latticeCorr (couplingOf 1) r = 0 := by
    intro r
    rw [hK1, chS6_latticeCorr_eq]
    unfold Ising3D.blockRed_kernel
    simp [hk]
  have hA : ∀ r : ℂ, treeA (couplingOf 1) r = 1 - r := by
    intro r
    rw [hK1, treeA, treeRoot, pairWeight]
    simp
    ring
  have hne : ∀ t : ℂ, ‖t‖ < 1 → (1 : ℂ) + t ≠ 0 := by
    intro t ht h
    have h' : t = -1 := by linear_combination h
    rw [h'] at ht
    norm_num at ht
  refine ⟨hcorr, hA, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
    have ht1 := hne t (mem_ball_zero_iff.1 ht)
    have h1 : (1 : ℂ) - t / (1 + t) = 1 / (1 + t) := by
      field_simp
      ring
    rw [hA, hcorr, Complex.exp_zero, h1]
    field_simp
  · have h := chDn_aux_minusDensity_hasSum (y := 1) one_pos le_rfl ht
    have hg : HasSum (fun m : ℕ ↦ t * (-t) ^ m) (t * (1 - -t)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one (by rwa [norm_neg])).mul_left t
    have hterm : ∀ m : ℕ, -((aeval (1 : ℝ) (G (m + 1)) : ℝ) : ℂ) * t ^ (m + 1) =
        t * (-t) ^ m := by
      intro m
      have e := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1 : ℚ) (G (m + 1))
      rw [map_one] at e
      rw [e, newton_sum_at_one (m + 1) (by omega)]
      push_cast
      ring
    rw [h.unique (hg.congr_fun fun m ↦ hterm m), sub_neg_eq_add, div_eq_mul_inv]

end IsingGalois
