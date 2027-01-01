import Ising.PaperII.Pressure.TreeExpansion.Field
import Ising.PaperII.Pressure.Analyticity.HighTemperature
import Ising.PaperII.Pressure.Analyticity.Layers
import Ising.PaperII.Arithmetic.SpinReversal.Pressure
import Ising.PaperII.DifferentialAlgebra.Closure.Analytic

set_option autoImplicit false

/-!
# Paper II, appendices: clauses found missing by the independent audit

The audit of Appendices A–I (2026-12-16) found no defect in the labelled statements, but a few
short assertions in the running text that had no Lean statement. The statements and proofs of this
file were written by the auditor:

* `p2T_chi_limit`, `p2T_generating_function` (App. C l.33-35): `χ_j` is the thermodynamic limit of
  the `j`-th cumulant of the total spin per site;
* `p2T_eta_range`, `p2T_y_range` (App. G l.21-25): the ranges of `η` and of `y_i`;
* `p2T_first_excitations` (App. C l.107-109): the two smallest boundaries, six and ten;
* `p2T_fit_limit` (App. E l.27-28): the limit of the fit term at `α = δ`;
* `p2T_nbhd_compact` (App. I l.348-350): every neighbourhood of the torus contains one of the
  neighbourhoods used in `P2RAnalytic.lean`.
-/

open Filter Topology

namespace Ising3D

/-- Derivatives of a real function, read in `ℂ`. -/
theorem p2T_deriv_ofReal (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ ((g y : ℝ) : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ g x
  · exact h.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt]
    · simp
    · intro hc
      apply h
      have := Complex.reCLM.differentiableAt.comp x hc
      exact this

/-- Iterated derivatives of a real function, read in `ℂ`. -/
theorem p2T_iteratedDeriv_ofReal (g : ℝ → ℝ) (k : ℕ) :
    ∀ x : ℝ, iteratedDeriv k (fun y : ℝ ↦ ((g y : ℝ) : ℂ)) x =
      ((iteratedDeriv k g x : ℝ) : ℂ) := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih, p2T_deriv_ofReal]

/-- App. C l.33-35: the limit of the `j`-th field derivative of `V⁻¹ log Z_V` (the `j`-th
cumulant of the total spin divided by `V`) is `χ_j`, at high temperature. -/
theorem p2T_chi_limit (j : ℕ) (K : ℝ) (hK : 0 ≤ K) (hξ : 227 * exAE_d K < 1) :
    Tendsto (fun L : ℕ ↦ iteratedDeriv j (fun h : ℝ ↦ p2E_psi (L + 1) K h) 0) atTop
      (𝓝 (p2M_chi j K)) := by
  obtain ⟨⟨hopen, -, -, -⟩, hC, hCr, -, -⟩ := p2K_field_taylor
  obtain ⟨hV, hlim⟩ := p2K_thermodynamic_limit
  have hy : exAE_y K ≤ 1 := by
    unfold exAE_y; exact Real.exp_le_one_iff.mpr (by linarith)
  have hy0 : 0 < exAE_y K := Real.exp_pos _
  have hyC : p2K_y (K : ℂ) = ((exAE_y K : ℝ) : ℂ) := by
    unfold p2K_y exAE_y; push_cast; ring_nf
  have hmem : ((K : ℂ), ((0 : ℝ) : ℂ)) ∈ p2K_dom := by
    refine ⟨by simp, ?_, ?_⟩
    · change ‖p2K_y (K : ℂ)‖ < 3 / 2
      rw [hyC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]; linarith
    · change 227 * ‖p2K_xi (K : ℂ) ((0 : ℝ) : ℂ)‖ < 1
      have hx : p2K_xi (K : ℂ) ((0 : ℝ) : ℂ) = ((exAE_d K : ℝ) : ℂ) := by
        unfold p2K_xi; rw [hyC]; unfold exAE_d; push_cast; simp
      have hd : 0 ≤ exAE_d K := by unfold exAE_d; linarith
      rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]; exact hξ
  let J : Set ℝ := {h : ℝ | ((K : ℂ), (h : ℂ)) ∈ p2K_dom}
  have hJ : IsOpen J := hopen.preimage (by fun_prop)
  have h0J : (0 : ℝ) ∈ J := hmem
  have key : ∀ (F : ℂ × ℂ → ℂ) (g : ℝ → ℝ), AnalyticOnNhd ℂ F p2K_dom →
      (∀ h : ℝ, F ((K : ℂ), (h : ℂ)) = (g h : ℂ)) →
      iteratedDeriv j (fun h ↦ F ((K : ℂ), h)) ((0 : ℝ) : ℂ) =
        ((iteratedDeriv j g 0 : ℝ) : ℂ) := by
    intro F g hF hg
    have h1 := p2R_iteratedDeriv_real hJ (f := fun h ↦ F ((K : ℂ), h))
      (h := fun h : ℝ ↦ ((g h : ℝ) : ℂ))
      (fun ξ hξJ ↦ (hF _ hξJ).comp₂ analyticAt_const analyticAt_id) (fun ξ _ ↦ (hg ξ).symm) j 0 h0J
    rw [← h1, p2T_iteratedDeriv_ofReal]
  have hT := ((hlim (fun L ↦ L + 1) (tendsto_add_atTop_nat 1)).2 j).tendsto_at hmem
  have hT2 : Tendsto (fun L : ℕ ↦
      ((iteratedDeriv j (fun h : ℝ ↦ p2E_psi (L + 1) K h) 0 : ℝ) : ℂ)) atTop
      (𝓝 ((p2M_chi j K : ℝ) : ℂ)) := by
    have e2 := key p2K_psiC (fun h ↦ pressure (fun _ ↦ K) h) hC (fun h ↦ hCr K h hK)
    unfold p2M_chi
    rw [← e2]
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    exact key (p2K_psiVC (L + 1)) _ (hV (L + 1) (by omega)).1
      (fun h ↦ (hV (L + 1) (by omega)).2 K h hK)
  have := (Complex.continuous_re.tendsto _).comp hT2
  simpa [Function.comp_def] using this

/-- App. C l.33: `Z_V(K, h)/Z_V(K, 0) = ⟨e^{h M}⟩` with the total spin `M = Σ_x σ_x` and the average
at zero field, so that the `j`-th derivative of `log Z_V` in `h` at `0` is the `j`-th cumulant of
`M`. -/
theorem p2T_generating_function (L : ℕ) [NeZero L] (K h : ℝ) :
    exAH_Z L K h / exAH_Z L K 0 = (∑ S : Finset (InfraSite L),
      Real.exp (h * ∑ x, spin S x) * p2E_weight L K 0 S) / ∑ S, p2E_weight L K 0 S := by
  have h0 : ∀ h : ℝ, exAH_Z L K h = ∑ S : Finset (InfraSite L), p2E_weight L K h S := fun _ ↦ rfl
  rw [h0, h0]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  unfold p2E_weight
  rw [← Real.exp_add]
  congr 1
  ring

/-- App. G l.13-25: `0 < η ≤ 1/4`, with equality precisely at `h = 0`. -/
theorem p2T_eta_range (h : ℝ) :
    0 < p2N_eta h ∧ p2N_eta h ≤ 1 / 4 ∧ (p2N_eta h = 1 / 4 ↔ h = 0) := by
  have h1 : 1 ≤ Real.cosh h := Real.one_le_cosh h
  have h2 : 1 ≤ Real.cosh h ^ 2 := by nlinarith
  unfold p2N_eta
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · constructor
    · intro he
      by_contra hne
      have h3 : 1 < Real.cosh h := Real.one_lt_cosh.mpr hne
      have h4 : 1 < Real.cosh h ^ 2 := by nlinarith
      rw [div_eq_div_iff (by positivity) (by norm_num)] at he
      linarith
    · rintro rfl
      rw [Real.cosh_zero]; norm_num

/-- App. G l.23-24: `0 < y_i ≤ 1`, with `y_i = 1` precisely when the coupling vanishes. -/
theorem p2T_y_range {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (i : Fin d) :
    p2N_y K i ∈ Set.Ioc (0 : ℝ) 1 ∧ (p2N_y K i = 1 ↔ K i = 0) := by
  unfold p2N_y
  refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [hK i])⟩, ?_⟩
  rw [Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- App. C l.107-109: a single vertex has boundary six and an adjacent pair boundary ten
(`isoFld_half` is half the boundary), and these are the two smallest nonzero values. -/
theorem p2T_first_excitations (S : Finset Site) (hS : S.Nonempty) :
    3 ≤ isoFld_half S ∧ (isoFld_half S = 3 ↔ S.card = 1) ∧
      (S.card ≠ 1 → 5 ≤ isoFld_half S) ∧
      ∀ (x : Site) (i : Fin 3), isoFld_half {x, x + unitVec i} = 5 := by
  have hiso := isoFld_card_sq_le S
  have hne := hS.card_pos
  have hone : ∀ x : Site, isoFld_half {x} = 3 := by
    intro x
    have h := (p2M_half_eq {x}).1
    have hb : bonds ({x} : Finset Site) = ∅ := by
      ext b
      simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2
      have := congrFun (h1 ▸ h2) b.2
      simp [unitVec] at this
    rw [hb] at h
    simpa using h
  have h2 : S.card ≠ 1 → 5 ≤ isoFld_half S := by
    intro hc
    by_contra hlt
    have h3 : isoFld_half S ≤ 4 := by omega
    have h4 : isoFld_half S ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left h3 3
    have h5 : 2 ≤ S.card := by omega
    have h6 : 2 ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left h5 2
    omega
  have h1 : S.card = 1 → isoFld_half S = 3 := by
    intro hc
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    exact hone x
  refine ⟨?_, ⟨?_, h1⟩, h2, ?_⟩
  · by_cases hc : S.card = 1
    · exact (h1 hc).ge
    · have := h2 hc; omega
  · intro h3
    by_contra hc
    have := h2 hc; omega
  · intro x i
    have h := (p2M_half_eq {x, x + unitVec i}).1
    have hx : x ≠ x + unitVec i := by
      intro he
      have := congrFun he i
      simp [unitVec] at this
    have hb : bonds ({x, x + unitVec i} : Finset Site) = {(x, i)} := by
      ext ⟨b, k⟩
      simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exfalso
          have := congrFun (h1 ▸ h2) k
          simp [unitVec] at this
        · subst h1
          refine ⟨rfl, ?_⟩
          have := congrFun h2 k
          by_contra hne'
          simp [unitVec, hne'] at this
        · exfalso
          subst h1
          have h3 := congrFun h2 i
          have h4 := congrFun h2 k
          by_cases hk : k = i
          · simp [unitVec, hk] at h3
            omega
          · simp [unitVec, hk] at h4
        · exfalso
          subst h1
          have := congrFun h2 k
          simp [unitVec] at this
      · rintro ⟨rfl, rfl⟩
        simp
    rw [hb, Finset.card_pair hx, Finset.card_singleton] at h
    omega

/-- App. E l.27-28: the value of the fit term at `α = δ` is the limit `-log(1 - z)`. -/
theorem p2T_fit_limit (z : ℝ) (hz : z < 1) :
    Tendsto (fun a : ℝ ↦ ((1 - z) ^ (-a) - 1) / a) (𝓝[≠] 0) (𝓝 (-Real.log (1 - z))) := by
  have hp : 0 < 1 - z := by linarith
  have h : HasDerivAt (fun a : ℝ ↦ (1 - z) ^ (-a)) (-Real.log (1 - z)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).neg).const_rpow hp
    simpa using h1
  have h2 := h.tendsto_slope
  refine h2.congr fun a ↦ ?_
  simp [slope_def_field]

/-- App. I l.348-350: the analytic convention on an arbitrary open neighbourhood `U` of
`{c} × 𝕋^m` reduces to the neighbourhoods `p2R_nbhd c ε m` of the library. -/
theorem p2T_nbhd_compact (c : ℂ) (m : ℕ) (U : Set (Option (Fin m) → ℂ)) (hU : IsOpen U)
    (hT : ∀ θ : Fin m → ℝ, p2R_pt c θ ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ p2R_nbhd c ε m ⊆ U := by
  have hK : IsCompact ((fun θ : Fin m → ℝ ↦ p2R_pt c θ) '' p2R_cube m) := by
    refine IsCompact.image isCompact_Icc ?_
    exact p2R_continuous_pt.comp (by fun_prop : Continuous fun θ : Fin m → ℝ ↦ (c, θ))
  have hKU : (fun θ : Fin m → ℝ ↦ p2R_pt c θ) '' p2R_cube m ⊆ U := by
    rintro _ ⟨θ, -, rfl⟩; exact hT θ
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨min δ (1 / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro x hx
  rw [p2R_mem_nbhd] at hx
  apply hsub
  rw [Metric.mem_thickening_iff]
  have hpos : ∀ j, 0 < ‖x (some j)‖ := fun j ↦ by
    have := (hx.2 j).1
    have h2 : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  let θ : Fin m → ℝ := fun j ↦ toIcoMod Real.two_pi_pos 0 (Complex.arg (x (some j)))
  have hθ : ∀ j, Complex.exp (θ j * Complex.I) =
      Complex.exp (Complex.arg (x (some j)) * Complex.I) := by
    intro j
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (x (some j))), ?_⟩
    change ((toIcoMod Real.two_pi_pos 0 (Complex.arg (x (some j))) : ℝ) : ℂ) * Complex.I = _
    rw [toIcoMod]
    push_cast [zsmul_eq_mul]
    ring
  refine ⟨p2R_pt c θ, ⟨θ, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩, ?_⟩
  · exact (toIcoMod_mem_Ico Real.two_pi_pos 0 _).1
  · have := (toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (x (some j)))).2
    simpa using this.le
  · refine lt_of_lt_of_le ?_ (min_le_left δ (1 / 2))
    rw [dist_pi_lt_iff (by positivity)]
    rintro (_ | j)
    · exact hx.1
    · change dist (x (some j)) (Complex.exp (θ j * Complex.I)) < _
      rw [hθ j, dist_eq_norm]
      have h1 : x (some j) = ‖x (some j)‖ * Complex.exp (Complex.arg (x (some j)) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I _).symm
      have h2 : x (some j) - Complex.exp (Complex.arg (x (some j)) * Complex.I) =
          ((‖x (some j)‖ - 1 : ℝ) : ℂ) * Complex.exp (Complex.arg (x (some j)) * Complex.I) := by
        have h3 : ((‖x (some j)‖ - 1 : ℝ) : ℂ) *
              Complex.exp (Complex.arg (x (some j)) * Complex.I) =
            ‖x (some j)‖ * Complex.exp (Complex.arg (x (some j)) * Complex.I) -
              Complex.exp (Complex.arg (x (some j)) * Complex.I) := by push_cast; ring
        rw [h3, ← h1]
      rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [(hx.2 j).1, (hx.2 j).2]

end Ising3D
