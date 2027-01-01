import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.MagneticField.Transcendence
import Ising.PaperII.Results.Pressure.AdditionalIdentities
import Ising.PaperII.Results.MagneticField.Density
import Ising.PaperII.Results.MagneticField.Recovery
import Ising.Shared.HighField.Virial.Tree
import Ising.Shared.HighField.Virial.Main
import Ising.PaperII.Pressure.Uniqueness.Germ

set_option autoImplicit false

/-!
# Paper II challenge: C69 to C71 (section 6: transcendence, the tree inverse, the kernel at fixed y)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.

* Two closure properties of differentially algebraic series are added to the library's
  (`P2QTame`): solutions of `F' = u F` with `u` differentially algebraic (exponentials), and
  compositional inverses. Both follow from the library's tame-subalgebra criterion.
* The transcendence of `𝓘_y` follows the paper: if `𝓘_y` were differentially algebraic, so
  would be `Φ_y = Φ_{T₆,y} + 𝓘_y` (the tree part is `6 log A_y - 5 log(1 - r)`), then
  `e^{Φ_y}`, then the compositional inverse `r/(a e^{Φ_y(r)})` of `ρ_y`, and finally `ρ_y`.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ### Closure properties of differentially algebraic series -/

section Closure

variable {E : Type*} [Field E] [CharZero E]

omit [CharZero E] in
/-- An element of a subalgebra of `E⟦X⟧` is algebraic over it. -/
theorem chT2_aux_isAlgebraic_of_mem {S : Subalgebra E E⟦X⟧} {x : E⟦X⟧} (hx : x ∈ S) :
    IsAlgebraic S x :=
  isAlgebraic_algebraMap (⟨x, hx⟩ : S)

/-- **Exponentials.** If `F' = u F` with `u` differentially algebraic, then `F` is
differentially algebraic. -/
theorem chT2_aux_DAlg_of_logDeriv {F u : E⟦X⟧} (hu : Ising3D.p2Q_DAlg u)
    (h : d⁄dX F = u * F) : Ising3D.p2Q_DAlg F := by
  obtain ⟨S, hS, -, huS⟩ := Ising3D.p2Q_exists_tame hu
  set T : Subalgebra E E⟦X⟧ := Algebra.adjoin E ({F} : Set E⟦X⟧) with hTdef
  have hFT : F ∈ S ⊔ T := (le_sup_right : T ≤ S ⊔ T) (Algebra.subset_adjoin rfl)
  have htame : Ising3D.p2Q_tame (S ⊔ T) := by
    refine ⟨hS.1.sup (Subalgebra.fg_def.mpr ⟨{F}, Set.finite_singleton _, rfl⟩), ?_⟩
    refine Ising3D.movPC_isAlgebraic_derivation_sup (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) S T
      (fun s hs ↦ Ising3D.movPC_isAlgebraic_mono le_sup_left (hS.2 s hs)) ?_
    refine Ising3D.movPC_isAlgebraic_derivation_adjoin (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧)
      (S ⊔ T) {F} ?_ ?_
    · rintro x rfl
      exact hFT
    · rintro x rfl
      rw [h]
      exact (Ising3D.movPC_isAlgebraic_mono le_sup_left huS).mul
        (chT2_aux_isAlgebraic_of_mem hFT)
  exact Ising3D.p2Q_DAlg_of_tame htame (chT2_aux_isAlgebraic_of_mem hFT)

/-- **Compositional inverses.** If `τ` is differentially algebraic and `τ ∘ ρ = X` for a nonzero
`ρ` without constant term, then `ρ` is differentially algebraic. -/
theorem chT2_aux_DAlg_of_inverse {τ ρ : E⟦X⟧} (hτ : Ising3D.p2Q_DAlg τ)
    (hρ0 : PowerSeries.constantCoeff ρ = 0) (hρ : ρ ≠ 0)
    (h : τ.subst ρ = (PowerSeries.X : E⟦X⟧)) : Ising3D.p2Q_DAlg ρ := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hρ0
  set Φ : E⟦X⟧ →ₐ[E] E⟦X⟧ := PowerSeries.substAlgHom hsub with hΦ
  have hΦa : ∀ f : E⟦X⟧, Φ f = f.subst ρ := fun f ↦ by
    rw [hΦ, PowerSeries.coe_substAlgHom]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    rw [hΦa] at hf
    exact Ising3D.p2Q_subst_eq_zero ρ hρ0 hρ f hf
  obtain ⟨S, hS, hXS, hτS⟩ := Ising3D.p2Q_exists_tame hτ
  have hτ' : IsAlgebraic S (d⁄dX τ) :=
    Ising3D.movPB_isAlgebraic_derivation S (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) hS.2 hτS
  have hchain : Φ (d⁄dX τ) * d⁄dX ρ = 1 := by
    rw [hΦa, ← PowerSeries.derivative_subst hsub, h, PowerSeries.derivative_X]
  have hne : Φ (d⁄dX τ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hchain
    exact zero_ne_one hchain
  have hρ' : IsAlgebraic (S.map Φ) (d⁄dX ρ) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne)
      (Ising3D.movPC_isAlgebraic_map_subalgebra Φ hinj S hτ')
      (by rw [hchain]; exact isAlgebraic_one)
  have htame : Ising3D.p2Q_tame (S.map Φ) := by
    refine ⟨hS.1.map Φ, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    change IsAlgebraic _ (d⁄dX (Φ s))
    rw [hΦa, PowerSeries.derivative_subst hsub, ← hΦa]
    exact (Ising3D.movPC_isAlgebraic_map_subalgebra Φ hinj S (hS.2 s hs)).mul hρ'
  have hρS : ρ ∈ S.map Φ :=
    ⟨PowerSeries.X, hXS, by change Φ PowerSeries.X = ρ; rw [hΦa, PowerSeries.subst_X hsub]⟩
  exact Ising3D.p2Q_DAlg_of_tame htame (chT2_aux_isAlgebraic_of_mem hρS)

end Closure

/-! ### The kernel germ at a point -/

/-- The challenge's kernel germ read through a ring map `φ : ℚ[y] → K` is the library's
`p2Q_calK` at `φ y`. -/
theorem chT2_aux_kernelGerm_map {K : Type*} [Field K] [Algebra ℚ K] (φ : ℚ[X] →+* K) :
    kernelGerm.map φ = Ising3D.p2Q_calK K (φ X) := by
  have hs : PowerSeries.HasSubst (-(PowerSeries.X * (2 + PowerSeries.X)) : (ℚ[X])⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [kernelGerm, Ising3D.p2Q_calK, map_mul, chT_aux_map_subst _ hs]
  congr 1
  · simp
  · congr 1
    · simp [map_ofNat]
    · refine PowerSeries.ext fun j ↦ ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Ising3D.p2Q_mom,
        map_mul, map_mul, map_pow, map_mul, map_sub, map_one, map_ofNat,
        ch_Bpoly_eq (j + 1) (by omega), chT_aux_map_intPoly, chT_aux_map_C]

/-- A real number transcendental over `ℚ` is transcendental as a complex number. -/
theorem chT2_aux_transcendental_complex {y : ℝ} (hy : Transcendental ℚ y) :
    Transcendental ℚ (y : ℂ) :=
  Ising3D.p2Q_transcendental_map Complex.ofRealHom Complex.ofReal_injective hy

/-! ### The Taylor series of `f_y` and `ρ_y` -/

/-- The series (eq:newton) of stage P2D is the library's `p2Q_fser` at `y`. -/
theorem chT2_aux_p2D_fser_eq (y : ℝ) : Ising3D.p2D_fser y = Ising3D.p2Q_fser ℝ y := by
  ext m
  rw [(Ising3D.p2D_fser_coeff y m).1, Ising3D.p2Q_fser_eq_map, PowerSeries.coeff_map,
    Ising3D.p2C_fser, PowerSeries.coeff_mk, Ising3D.p2Q_at_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hm.ne'), ← algebraMap_int_eq, map_neg, map_smul,
      aeval_map_algebraMap, Rat.smul_def]
    push_cast
    ring

/-- The Taylor series of `f_y` at `0` is `p2Q_fser ℝ y` read in `ℂ`. -/
theorem chT2_aux_taylor_fy {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    taylorAtZero (fy y) = (Ising3D.p2Q_fser ℝ y).map Complex.ofRealHom := by
  rw [chU_aux_taylor (chU_aux_fy_nhds hy0 hy1), ← chT2_aux_p2D_fser_eq]
  exact Ising3D.p2D_taylor_f hy0 hy1

/-- The Taylor series of `ρ_y` at `0` is the density series `chRc_aux_rho y` read in `ℂ`. -/
theorem chT2_aux_taylor_minusDensity {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    taylorAtZero (minusDensity y) = (chRc_aux_rho y).map Complex.ofRealHom := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  set g : ℂ → ℂ := fun t ↦ t * deriv (Ising3D.hfScalar (couplingOf y)) t with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_id.mul (Ising3D.hfScalar_analyticOnNhd hK).deriv.differentiableOn
  have heq : minusDensity y =ᶠ[𝓝 0] g :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) fun t ht ↦
      chDn_aux_minusDensity_eq hy0 hy1 (mem_ball_zero_iff.1 ht)
  have htay : taylorAtZero g = Ising3D.blockEq_series_taylor g := by
    ext m
    simp [taylorAtZero, Ising3D.blockEq_series_taylor, div_eq_inv_mul]
  rw [chU_aux_taylor heq, htay]
  refine Ising3D.blockEq_series_eq_of_eventually (F := g) ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact Ising3D.blockEq_series_taylor_hasSum hgd (mem_ball_zero_iff.1 hz)
  · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hz' := mem_ball_zero_iff.1 hz
    have h := chDn_aux_minusDensity_hasSum hy0 hy1 hz'
    rw [chDn_aux_minusDensity_eq hy0 hy1 hz'] at h
    rw [← hasSum_nat_add_iff' 1]
    simpa [chRc_aux_rho, PowerSeries.coeff_map] using h

/-- At a transcendental `y`, `p2Q_fser ℝ y` is not differentially algebraic. -/
theorem chT2_aux_fser_not_DAlg {y : ℝ} (hy : Transcendental ℚ y) :
    ¬ Ising3D.p2Q_DAlg (Ising3D.p2Q_fser ℝ y) :=
  Ising3D.p2Q_fser_transcendental hy

/-- At a transcendental `y`, the density series `ρ_y = t f_y'` is not differentially
algebraic. -/
theorem chT2_aux_rho_not_DAlg {y : ℝ} (hy : Transcendental ℚ y) :
    ¬ Ising3D.p2Q_DAlg (chRc_aux_rho y) := by
  have h := chT2_aux_fser_not_DAlg hy
  rw [Ising3D.p2Q_fser_eq_map] at h
  rw [← chRc_aux_X_mul_derivative_fser, Ising3D.p2Q_DAlg_X_mul_iff,
    Ising3D.p2Q_DAlg_derivative_iff]
  exact h

/-! ### The tree part `Φ_{T₆}` is differentially algebraic -/

/-- The Taylor series `Â` of `A_K` is algebraic over `ℂ[X]` (a root of
`Y² - (1 - 2X) Y - β X (1 - X)`), hence differentially algebraic. -/
theorem chT2_aux_ASer_DAlg {K : ℝ} (hK : 0 ≤ K) :
    Ising3D.p2Q_DAlg (Ising3D.blockEq_series_taylor (Ising3D.blockRed_A K)) := by
  refine Ising3D.p2Q_DAlg_of_isAlgebraic ⟨X ^ 2 - (C (1 - X - X) * X +
    C (C (Ising3D.blockRed_beta K : ℂ) * X * (1 - X))), ?_, ?_⟩
  · exact (monic_X_pow_sub (lt_of_le_of_lt degree_linear_le (by norm_num))).ne_zero
  · have hq := Ising3D.blockEq_tree_ASer_quadratic hK
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Ising3D.spread_algebraMap_coe]
    push_cast
    linear_combination hq

/-- `exp(g_5) (1 - X)⁵ = Â⁶` for the Taylor series at `0`. -/
theorem chT2_aux_tree_exp_mul {K : ℝ} (hK : 0 ≤ K) :
    Ising3D.blockEq_series_taylor (fun ρ ↦ Complex.exp (Ising3D.blockEq_tree_gd K 5 ρ)) *
      (1 - PowerSeries.X) ^ 5 = Ising3D.blockEq_series_taylor (Ising3D.blockRed_A K) ^ 6 := by
  have hA := (Ising3D.blockRed_branches hK).1
  have hexpd : DifferentiableOn ℂ (fun ρ ↦ Complex.exp (Ising3D.blockEq_tree_gd K 5 ρ))
      (ball 0 (Ising3D.blockRed_radius K)) :=
    (Ising3D.blockEq_tree_gd_differentiableOn hK 5).cexp
  refine Ising3D.blockEq_series_eval_unique (F := fun ρ ↦ Ising3D.blockRed_A K ρ ^ 6) ?_ ?_
  · filter_upwards [ball_mem_nhds 0 (Ising3D.blockEq_radius_pos K)] with ρ hρ
    have hρ' := mem_ball_zero_iff.1 hρ
    have h := Ising3D.blockEq_series_eval_mul (Ising3D.blockEq_series_eval_taylor hexpd hρ')
      (Ising3D.blockEq_series_eval_pow (Ising3D.blockEq_series_eval_sub
        (Ising3D.blockEq_series_eval_one ρ) (Ising3D.blockEq_series_eval_X ρ)) 5)
    rwa [Ising3D.blockEq_tree_exp_gd hK 5 hρ'] at h
  · filter_upwards [ball_mem_nhds 0 (Ising3D.blockEq_radius_pos K)] with ρ hρ
    exact Ising3D.blockEq_series_eval_pow
      (Ising3D.blockEq_series_eval_taylor hA (mem_ball_zero_iff.1 hρ)) 6

/-- The tree block series `Φ_{T₆} = 6 log Â - 5 log(1 - X)` is differentially algebraic: its
exponential `Â⁶ (1 - X)⁻⁵` is algebraic. -/
theorem chT2_aux_tree_DAlg {K : ℝ} (hK : 0 ≤ K) :
    Ising3D.p2Q_DAlg (PowerSeries.map Complex.ofRealHom
      (Ising3D.blockRed_bderSer Ising3D.blockRed_treeGraph 1 (Ising3D.blockRed_beta K))) := by
  set Bc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom
    (Ising3D.blockRed_bderSer Ising3D.blockRed_treeGraph 1 (Ising3D.blockRed_beta K)) with hBc
  set Es : ℂ⟦X⟧ :=
    Ising3D.blockEq_series_taylor (fun ρ ↦ Complex.exp (Ising3D.blockEq_tree_gd K 5 ρ)) with hEs
  have hexp : (PowerSeries.exp ℂ).subst Bc = Es :=
    Ising3D.blockEq_tree_exp_bder hK _ _ 5 (Ising3D.blockRed_blockTree_tree _)
      (Ising3D.blockEq_cavity_tree _)
  have hB0 : PowerSeries.constantCoeff Bc = 0 := by
    rw [hBc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Ising3D.blockEq_constantCoeff_bderSer,
      map_zero]
  have hsB := PowerSeries.HasSubst.of_constantCoeff_zero' hB0
  have hD0 : ((1 : ℂ⟦X⟧) - PowerSeries.X) ^ 5 ≠ 0 := by
    refine pow_ne_zero _ fun h ↦ ?_
    have h1 := congrArg PowerSeries.constantCoeff h
    simp at h1
  have hEsd : Ising3D.p2Q_DAlg Es := by
    refine Ising3D.p2Q_DAlg_of_mul hD0
      (Ising3D.p2Q_DAlg_pow (Ising3D.p2Q_DAlg_sub Ising3D.p2Q_DAlg_one Ising3D.p2Q_DAlg_X) 5) ?_
    rw [mul_comm, chT2_aux_tree_exp_mul hK]
    exact Ising3D.p2Q_DAlg_pow (chT2_aux_ASer_DAlg hK) 6
  have hEs0 : Es ≠ 0 := by
    intro h
    have h1 := congrArg PowerSeries.constantCoeff h
    rw [← hexp, chRc_aux_constantCoeff_subst hB0, map_zero] at h1
    simp at h1
  have hd : d⁄dX Es = Es * d⁄dX Bc := by
    rw [← hexp, PowerSeries.derivative_subst hsB, PowerSeries.derivative_exp]
  refine (Ising3D.p2Q_DAlg_derivative_iff Bc).1 (Ising3D.p2Q_DAlg_of_mul hEs0 hEsd ?_)
  rw [← hd]
  exact Ising3D.p2Q_DAlg_derivative hEsd

/-! ### The lattice correction `𝓘_y` -/

/-- **The lattice correction is differentially transcendental.** If `𝓘_y` were
differentially algebraic, so would be `Φ_y = Φ_{T₆,y} + 𝓘_y`, `Ψ = a e^{Φ_y}`, the compositional
inverse `X/Ψ` of `ρ_y` (density equation `ρ_y = X Ψ(ρ_y)`), and `ρ_y` itself. -/
theorem chT2_aux_latticeCorr_not_DAlg {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hy : Transcendental ℚ y) :
    ¬ Ising3D.p2Q_DAlg (PowerSeries.mk fun m ↦ (latticeCorrCoeff (couplingOf y) m : ℂ)) := by
  intro hI
  have hK := chDn_aux_K_nonneg hy0 hy1
  set K := couplingOf y with hKdef
  set β := Ising3D.blockRed_beta K with hβ
  set BZ : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom
    (Ising3D.blockRed_bderSer Ising3D.blockRed_cubicGraph 0 β) with hBZ
  set BT : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom
    (Ising3D.blockRed_bderSer Ising3D.blockRed_treeGraph 1 β) with hBT
  have hsplit : BZ = BT + PowerSeries.mk fun m ↦ (latticeCorrCoeff K m : ℂ) := by
    ext m
    rw [map_add, hBZ, hBT, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      Ising3D.blockEq_coeff_bderSer, Ising3D.blockEq_coeff_bderSer, chS6_latticeCorrCoeff_eq,
      Ising3D.blockRed_kernelCoeff, Ising3D.blockRed_SZ, Ising3D.blockRed_ST, ← hβ,
      Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  have hBZd : Ising3D.p2Q_DAlg BZ := by
    rw [hsplit]
    exact Ising3D.p2Q_DAlg_add (chT2_aux_tree_DAlg hK) hI
  have hB0 : PowerSeries.constantCoeff BZ = 0 := by
    rw [hBZ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Ising3D.blockEq_constantCoeff_bderSer,
      map_zero]
  have hsB := PowerSeries.HasSubst.of_constantCoeff_zero' hB0
  set EZ : ℂ⟦X⟧ := (PowerSeries.exp ℂ).subst BZ with hEZ
  have hEZd : Ising3D.p2Q_DAlg EZ := by
    refine chT2_aux_DAlg_of_logDeriv (Ising3D.p2Q_DAlg_derivative hBZd) ?_
    rw [hEZ, PowerSeries.derivative_subst hsB, PowerSeries.derivative_exp, mul_comm]
  set ρc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom (chRc_aux_rho y) with hρc
  have hρ0 : PowerSeries.constantCoeff ρc = 0 := by
    rw [hρc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, chRc_aux_rho_constantCoeff, map_zero]
  have hsρ := PowerSeries.HasSubst.of_constantCoeff_zero' hρ0
  set c : ℂ := Complex.ofRealHom (y ^ 3) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.ofRealHom_eq_coe]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hdens : ρc = PowerSeries.C c * PowerSeries.X * (PowerSeries.exp ℂ).subst (BZ.subst ρc) := by
    have hΦρ : PowerSeries.constantCoeff ((chRc_aux_Phi y).subst (chRc_aux_rho y)) = 0 := by
      rw [chRc_aux_constantCoeff_subst (chRc_aux_rho_constantCoeff y), chRc_aux_Phi_constantCoeff]
    have h := congrArg (PowerSeries.map Complex.ofRealHom) (chRc_aux_density_eq hy0)
    rw [map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X, Ising3D.blockEq_an_map_subst hΦρ,
      Ising3D.blockEq_an_map_subst (chRc_aux_rho_constantCoeff y), PowerSeries.map_exp] at h
    exact h
  have hfix : ρc = PowerSeries.X * (PowerSeries.C c * EZ).subst ρc := by
    rw [PowerSeries.subst_mul hsρ, Ising3D.blockEq_tree_subst_C, hEZ,
      PowerSeries.subst_comp_subst_apply hsB hsρ]
    nth_rewrite 1 [hdens]
    ring
  have hΨ0 : PowerSeries.constantCoeff (PowerSeries.C c * EZ) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hEZ, chRc_aux_constantCoeff_subst hB0]
    simpa using hc0
  obtain ⟨hinv, -⟩ := chRc_aux_inverse_of_fixed hΨ0 hfix
  have hΨd : Ising3D.p2Q_DAlg (PowerSeries.C c * EZ) :=
    Ising3D.p2Q_DAlg_mul (Ising3D.p2Q_DAlg_C c) hEZd
  have hΨne : PowerSeries.C c * EZ ≠ 0 := fun h ↦ hΨ0 (by rw [h, map_zero])
  have hΨi : Ising3D.p2Q_DAlg (PowerSeries.C c * EZ)⁻¹ := by
    refine Ising3D.p2Q_DAlg_of_mul hΨne hΨd ?_
    rw [PowerSeries.mul_inv_cancel _ hΨ0]
    exact Ising3D.p2Q_DAlg_one
  have hρne : ρc ≠ 0 := by
    intro h0
    rcases mul_eq_zero.1 (hfix.symm.trans h0) with h2 | h2
    · exact PowerSeries.X_ne_zero h2
    · exact hΨ0 (by rw [← chRc_aux_constantCoeff_subst hρ0, h2, map_zero])
  have hρd := chT2_aux_DAlg_of_inverse (Ising3D.p2Q_DAlg_mul Ising3D.p2Q_DAlg_X hΨi) hρ0 hρne hinv
  exact chT2_aux_rho_not_DAlg hy ((Ising3D.p2Q_DAlg_map_iff Complex.ofRealHom _).1 hρd)

/-! ### The tree inverse -/

/-- On the disc `|r| < R_K`, `r (1 - r)⁵/(c A⁶) e^{-𝓘} = r/(c W)`, where
`W = A⁶ (1 - r)⁻⁵ e^{𝓘} = e^{Φ}`. -/
theorem chT2_aux_tau_eq {K : ℝ} (hK : 0 ≤ K) {c r : ℂ} (hc0 : c ≠ 0)
    (hr : ‖r‖ < Ising3D.blockRed_radius K) :
    r * (1 - r) ^ 5 / (c * treeA K r ^ 6) * Complex.exp (-latticeCorr K r) =
      r / (c * Ising3D.blockEq_an_W K r) := by
  have hWe : treeA K r ^ 6 / (1 - r) ^ 5 * Complex.exp (latticeCorr K r) =
      Ising3D.blockEq_an_W K r := by
    rw [chS6_treeA_eq, chS6_latticeCorr_eq, ← Ising3D.blockEq_exp_g hK hr, ← Complex.exp_add,
      Ising3D.blockEq_an_kernel_eq hK (Ising3D.blockEq_main_mayerHyp K)
        (Ising3D.blockEq_main_treeIdHyp K) (Ising3D.blockEq_main_treeSumHyp hK) hr,
      add_sub_cancel, Complex.exp_log (Ising3D.blockEq_an_W_ne_zero hK hr)]
  have hA : treeA K r ≠ 0 := (Ising3D.blockRed_branches hK).2.1 r (mem_ball_zero_iff.2 hr)
  have h1 : (1 : ℂ) - r ≠ 0 := Ising3D.blockEq_one_sub_ne_zero hK hr
  rw [← hWe, Complex.exp_neg]
  field_simp

/-- `T(r) = r/(c W(r))` is analytic at `0` with `T'(0) = c⁻¹`. -/
theorem chT2_aux_T_hasDerivAt {K : ℝ} (hK : 0 ≤ K) {c : ℂ} (hc0 : c ≠ 0) :
    AnalyticAt ℂ (fun r ↦ r / (c * Ising3D.blockEq_an_W K r)) 0 ∧
      HasDerivAt (fun r ↦ r / (c * Ising3D.blockEq_an_W K r)) c⁻¹ 0 := by
  have hR : 0 < Ising3D.blockRed_radius K := Ising3D.blockEq_radius_pos K
  have hWa : AnalyticAt ℂ (Ising3D.blockEq_an_W K) 0 :=
    (Ising3D.blockEq_an_W_differentiableOn hK).analyticAt (ball_mem_nhds 0 hR)
  have hW0 := Ising3D.blockEq_an_W_zero hK
  have hcW : c * Ising3D.blockEq_an_W K 0 ≠ 0 := by
    rw [hW0, mul_one]
    exact hc0
  refine ⟨AnalyticAt.fun_div analyticAt_id (AnalyticAt.fun_mul analyticAt_const hWa) hcW, ?_⟩
  have h : HasDerivAt (fun r ↦ r / (c * Ising3D.blockEq_an_W K r))
      ((1 * (c * Ising3D.blockEq_an_W K 0) -
        0 * (0 * Ising3D.blockEq_an_W K 0 + c * deriv (Ising3D.blockEq_an_W K) 0)) /
        (c * Ising3D.blockEq_an_W K 0) ^ 2) 0 :=
    (hasDerivAt_id' (0 : ℂ)).div
      ((hasDerivAt_const (0 : ℂ) c).mul hWa.differentiableAt.hasDerivAt) hcW
  refine h.congr_deriv ?_
  rw [hW0]
  field_simp
  simp

/-- If `τ ∘ ρ = id` near `0`, `ρ(0) = 0`, `ρ` is analytic at `0` and `τ` has a nonzero
derivative at `0`, then `ρ ∘ τ = id` near `0` (the inverse function theorem). -/
theorem chT2_aux_right_inverse {ρ τ : ℂ → ℂ} {c : ℂ} (hρa : AnalyticAt ℂ ρ 0) (hρ0 : ρ 0 = 0)
    (hτd : HasDerivAt τ c⁻¹ 0) (hleft : ∀ᶠ t in 𝓝 (0 : ℂ), τ (ρ t) = t) :
    ∀ᶠ r in 𝓝 (0 : ℂ), ρ (τ r) = r := by
  have hρd : HasDerivAt ρ (deriv ρ 0) 0 := hρa.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (τ ∘ ρ) (c⁻¹ * deriv ρ 0) 0 := by
    have h1 : HasDerivAt τ c⁻¹ (ρ 0) := by
      rw [hρ0]
      exact hτd
    exact h1.comp 0 hρd
  have hid : HasDerivAt (τ ∘ ρ) 1 0 := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hleft
  have hne : deriv ρ 0 ≠ 0 := by
    intro h0
    have h := hcomp.unique hid
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have hF := hρa.hasStrictDerivAt.hasStrictFDerivAt_equiv hne
  have key : ∀ᶠ r in 𝓝 (ρ 0), ρ (τ r) = r := by
    filter_upwards [hF.localInverse_unique hleft, hF.eventually_right_inverse] with r h1 h2
    rw [h1]
    exact h2
  rwa [hρ0] at key

/-- **C69 (Theorem `thm:magnetic-transcendence`, the statement of fc27c1f).** Fix
`0 < y < 1` transcendental over `ℚ`. The cubic lattice correction `𝓘_y = Φ_{ℤ³,y} - Φ_{T₆,y}`
is differentially transcendental over `ℂ(r)`; `f_y` and `ρ_y` over `ℂ(t)`; `𝓕(ξ, y)` and
`𝓑(ξ, y)` over `ℂ(ξ)`. For indeterminate `y`, `f` over `E₀(t)` and `𝓕`, `𝓑` over `E₀(ξ)`
(these three are C24 and C19). -/
theorem magnetic_transcendence_full (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : Transcendental ℚ y) :
    ¬ IsDiffAlgebraicOver (PowerSeries.mk fun m ↦ (latticeCorrCoeff (couplingOf y) m : ℂ)) ∧
    ¬ IsDiffAlgebraicOver (taylorAtZero (fy y)) ∧
    ¬ IsDiffAlgebraicOver (taylorAtZero (minusDensity y)) ∧
    ¬ IsDiffAlgebraicOver (calF.map (specAt (y : ℂ))) ∧
    ¬ IsDiffAlgebraicOver (calB.map (specAt (y : ℂ))) ∧
    ¬ IsDiffAlgebraic (fSeries.map toE0) ∧
    ¬ IsDiffAlgebraic (calF.map toE0) ∧ ¬ IsDiffAlgebraic (calB.map toE0) := by
  have hS := transcendental_specialization (y : ℂ) (chT2_aux_transcendental_complex hy)
  refine ⟨fun h ↦ chT2_aux_latticeCorr_not_DAlg hy0 hy1.le hy (chT_aux_DAlg_of h), fun h ↦ ?_,
    fun h ↦ ?_, hS.1, hS.2, magnetic_transcendence, differential_transcendence.1,
    differential_transcendence.2⟩
  · rw [chT2_aux_taylor_fy hy0 hy1.le] at h
    exact chT2_aux_fser_not_DAlg hy ((Ising3D.p2Q_DAlg_map_iff _ _).1 (chT_aux_DAlg_of h))
  · rw [chT2_aux_taylor_minusDensity hy0 hy1.le] at h
    exact chT2_aux_rho_not_DAlg hy ((Ising3D.p2Q_DAlg_map_iff _ _).1 (chT_aux_DAlg_of h))

/-- **C70 (eq:tree-inverse, boxed).** For `0 < y ≤ 1` the density `ρ_y` has a local
inverse `τ_y` at `0`, `τ_y'(0) = y^{-3}`, and near `r = 0`
`τ_y(r) = r (1 - r)^5/(y³ A_y(r)^6) · exp(-𝓘_y(r))`. -/
theorem tree_inverse (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧ deriv τ 0 = ((y ^ 3 : ℝ) : ℂ)⁻¹ ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), τ (minusDensity y t) = t) ∧
      (∀ᶠ r in 𝓝 (0 : ℂ), minusDensity y (τ r) = r) ∧
      ∀ᶠ r in 𝓝 (0 : ℂ), τ r = r * (1 - r) ^ 5 /
        (((y ^ 3 : ℝ) : ℂ) * treeA (couplingOf y) r ^ 6) *
          Complex.exp (-latticeCorr (couplingOf y) r) := by
  have hK := chDn_aux_K_nonneg hy0 hy1
  set K := couplingOf y with hKdef
  set c : ℂ := ((y ^ 3 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have ha : (Ising3D.blockRed_act K : ℂ) = c := by rw [hc, chDn_aux_act hy0]
  have hR : 0 < Ising3D.blockRed_radius K := Ising3D.blockEq_radius_pos K
  set τ : ℂ → ℂ := fun r ↦ r * (1 - r) ^ 5 / (c * treeA K r ^ 6) *
    Complex.exp (-latticeCorr K r) with hτ
  set T : ℂ → ℂ := fun r ↦ r / (c * Ising3D.blockEq_an_W K r) with hT
  have hτT : ∀ r : ℂ, ‖r‖ < Ising3D.blockRed_radius K → τ r = T r :=
    fun r hr ↦ chT2_aux_tau_eq hK hc0 hr
  have hτT' : τ =ᶠ[𝓝 0] T :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hR) fun r hr ↦ hτT r (mem_ball_zero_iff.1 hr)
  obtain ⟨hTa, hTd⟩ := chT2_aux_T_hasDerivAt hK hc0
  have hτd : HasDerivAt τ c⁻¹ 0 := hTd.congr_of_eventuallyEq hτT'
  have hmd0 : minusDensity y 0 = 0 := by simp [minusDensity]
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), τ (minusDensity y t) = t := by
    have hsmall := chDn_aux_small (chDn_aux_md_analyticAt hy0 hy1).continuousAt hmd0 hR
    have hmdEq : ∀ᶠ t in 𝓝 (0 : ℂ), Ising3D.blockRed_DensityEq K t (minusDensity y t) := by
      filter_upwards [Ising3D.blockRed_density_physical hK, ball_mem_nhds (0 : ℂ) one_pos]
        with t ht ht1
      rwa [chDn_aux_minusDensity_eq hy0 hy1 (mem_ball_zero_iff.1 ht1)]
    filter_upwards [hmdEq, hsmall] with t ht hts
    rw [Ising3D.blockEq_an_densityEq_iff hK (Ising3D.blockEq_main_mayerHyp K)
      (Ising3D.blockEq_main_treeIdHyp K) (Ising3D.blockEq_main_treeSumHyp hK) hts, ha] at ht
    rw [hτT _ hts, hT]
    have hWn := Ising3D.blockEq_an_W_ne_zero hK hts
    rw [div_eq_iff (mul_ne_zero hc0 hWn)]
    linear_combination ht
  refine ⟨τ, hTa.congr hτT'.symm, by simp [hτ], hτd.deriv, hleft, ?_,
    Eventually.of_forall fun r ↦ rfl⟩
  exact chT2_aux_right_inverse (chDn_aux_md_analyticAt hy0 hy1) hmd0 hτd hleft

set_option linter.unusedVariables false in
/-- **C71 (Corollary `cor:KDT`, the fixed-temperature clause added in fc27c1f).** For
each fixed `0 < y < 1` transcendental over `ℚ`, the germ at `u = 1` of `𝒦(y, u)` is
differentially transcendental over `ℂ(u)`. -/
theorem kernel_transcendence_fixed (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : Transcendental ℚ y) :
    ¬ IsDiffAlgebraicOver (kernelGerm.map (specAt (y : ℂ))) := by
  have ht : Transcendental ℚ (specAt (y : ℂ) X) := by
    change Transcendental ℚ (aeval (y : ℂ) X)
    rw [aeval_X]
    exact chT2_aux_transcendental_complex hy
  rw [chT2_aux_kernelGerm_map]
  exact fun h ↦ (Ising3D.p2Q_calK_transcendental ht).1 (chT_aux_DAlg_of h)

end IsingGalois
