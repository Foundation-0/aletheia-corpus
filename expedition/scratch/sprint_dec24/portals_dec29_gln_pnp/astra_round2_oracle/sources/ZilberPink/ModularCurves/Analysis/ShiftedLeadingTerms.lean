import Mathlib
import ZilberPink.ModularCurves.Analysis.DominationMonotonicity
import ZilberPink.ModularCurves.Analysis.TaylorEstimates
import ZilberPink.ModularCurves.Analysis.SpanDomination
import ZilberPink.ModularCurves.Analysis.PeriodicIndependence
import ZilberPink.ModularCurves.Analysis.SpanOrderEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

open Complex Metric Polynomial

theorem differentiableOn_sfun_upperHalfPlane {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (w : Fin (δ + 1) → Fin N → ℂ) : DifferentiableOn ℂ (polynomialPeriodicSum g w) UpperHalfPlaneSet₅ := by
  intro u hu
  have hgj : ∀ j, DifferentiableAt ℂ (fun v => g j (ee v)) u := fun j =>
    ((hg j).differentiableAt (isOpen_ball.mem_nhds (expTwoPiI_mem_ball hu))).comp u (differentiable_qParamOne u)
  apply DifferentiableAt.differentiableWithinAt
  unfold polynomialPeriodicSum
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.fun_sum (fun j _ => (hgj j).const_mul _)

theorem taylorDomination_of_shift {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (h : TaylorDomination μ κ ρ (fun v => f (ζ + v)) 0) : TaylorDomination μ κ ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  have haC : ∀ m, aC m (fun v => f (ζ + v)) 0 = aC m f ζ := by
    intro m
    unfold aC
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨h1, ?_, l, hl, by rwa [← haC], fun t ht => ?_⟩
  · have hc := hd.comp (s := ball ζ (2 * ρ)) (f := fun t => t - ζ) (by fun_prop)
      (fun t ht => by simpa [mem_ball, dist_eq_norm] using ht)
    exact hc.congr (fun t _ => by simp)
  · have := hb (t - ζ) (by simpa [mem_closedBall, dist_eq_norm] using ht)
    rw [← haC]
    simpa using this

theorem aC_add_of {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {ζ : ℂ} (hζ : ζ ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (l : ℕ) :
    aC l (fun v => f v + g v) ζ = aC l f ζ + aC l g ζ := by
  unfold aC
  rw [iteratedDeriv_fun_add ((hf.contDiffOn hs).contDiffAt (hs.mem_nhds hζ))
    ((hg.contDiffOn hs).contDiffAt (hs.mem_nhds hζ)), smul_add]

theorem shift_repr {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (ζ : ℂ) :
    ∃ w' : Fin (δ + 1) → Fin N → ℂ, ∀ v : ℂ,
      polynomialPeriodicSum g w (ζ + v) = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * spanCoefficientFun g w' j (ee ζ * ee v) := by
  set P : Fin (δ + 1) → Fin (δ + 1) → ℂ := fun i j => ((X + C ζ) ^ (i : ℕ)).coeff j with hP
  have hpow : ∀ (i : Fin (δ + 1)) (v : ℂ),
      (ζ + v) ^ (i : ℕ) = ∑ j : Fin (δ + 1), P i j * v ^ (j : ℕ) := by
    intro i v
    have h := eval_eq_sum_range' (p := (X + C ζ) ^ (i : ℕ)) (n := δ + 1)
      (by rw [natDegree_pow_X_add_C]; omega) v
    have h2 := Fin.sum_univ_eq_sum_range (fun j => ((X + C ζ) ^ (i : ℕ)).coeff j * v ^ j) (δ + 1)
    rw [← h2] at h
    simp only [eval_pow, eval_add, eval_X, eval_C] at h
    rw [add_comm]
    exact h
  refine ⟨fun j k => ∑ i, P i j * w i k, fun v => ?_⟩
  calc polynomialPeriodicSum g w (ζ + v)
      = ∑ i : Fin (δ + 1), ∑ k : Fin N, ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (ee ζ * ee v)) := by
        simp only [polynomialPeriodicSum, expTwoPiI_add₅, hpow, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))
    _ = ∑ k : Fin N, ∑ i : Fin (δ + 1), ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (ee ζ * ee v)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin (δ + 1), ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (ee ζ * ee v)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ j : Fin (δ + 1), ∑ k : Fin N, ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (ee ζ * ee v)) := Finset.sum_comm
    _ = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * spanCoefficientFun g (fun j k => ∑ i, P i j * w i k) j (ee ζ * ee v) := by
        simp only [spanCoefficientFun, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun i _ => by ring)))

noncomputable def bf (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) (v : ℂ) : ℂ :=
  v ^ ((finProdFinEquiv.symm i).1 : ℕ) * ee ((((finProdFinEquiv.symm i).2 : ℕ) : ℂ) * v)

theorem differentiable_bf (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) : Differentiable ℂ (bf δ K i) := by
  unfold bf ee
  fun_prop

theorem sum_mul_bf_eq_double_sum (δ K : ℕ) (c : Fin ((δ + 1) * (K + 1)) → ℂ) (v : ℂ) :
    ∑ i, c i * bf δ K i v = ∑ j : Fin (δ + 1),
      v ^ (j : ℕ) * ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * ee v ^ (k : ℕ) := by
  rw [← finProdFinEquiv.sum_comp (fun i => c i * bf δ K i v), Fintype.sum_prod_type]
  simp only [bf, Equiv.symm_apply_apply, qParamOne_nat_mul_eq_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem omega_open : IsOpen {v : ℂ | -1 < v.im} := isOpen_lt continuous_const Complex.continuous_im

theorem omega_conn : IsConnected {v : ℂ | -1 < v.im} :=
  ⟨⟨0, by simp⟩, (convex_halfSpace_im_gt (r := -1)).isPreconnected⟩

theorem ball_sub_omega : ball (0 : ℂ) (2 * (1 / 4)) ⊆ {v : ℂ | -1 < v.im} := by
  intro v hv
  have h1 : ‖v‖ < 2 * (1 / 4) := by simpa using hv
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show -1 < v.im
  linarith

theorem linearIndependent_bf (δ K : ℕ) :
    LinearIndependent ℂ (fun i => fun u : ({v : ℂ | -1 < v.im} : Set ℂ) => bf δ K i u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ u ∈ UpperHalfPlaneSet₅, ∑ j : Fin (δ + 1), u ^ (j : ℕ) *
      (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) j (ee u) = 0 := by
    intro u hu
    have h0 : 0 < u.im := hu
    have hu' : -1 < u.im := by linarith
    have h := congrFun hc ⟨u, hu'⟩
    have h' : ∑ i, c i * bf δ K i u = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    rw [sum_mul_bf_eq_double_sum] at h'
    exact h'
  have h7 := ZilberPinkModularCurves.A.periodicCoefficientsVanish_holds δ
    (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) hz
  intro i
  have hc0 := coeffs_zero_of_infinite
    (fun k => c (finProdFinEquiv ((finProdFinEquiv.symm i).1, k))) _ infinite_range_qParamOne_I_mul (by
      rintro z ⟨m, rfl⟩
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine h7 (finProdFinEquiv.symm i).1 _ ?_
      show 0 < (Complex.I * ((m : ℂ) + 1)).im
      simpa [Complex.mul_im] using hm)
  have hh := hc0 (finProdFinEquiv.symm i).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hh
  exact hh

noncomputable def powerExpFamily {N δ : ℕ} (g : Fin N → ℂ → ℂ) (p : Fin ((δ + 1) * N)) (u : ℂ) : ℂ :=
  u ^ ((finProdFinEquiv.symm p).1 : ℕ) * g (finProdFinEquiv.symm p).2 (ee u)

theorem sum_mul_hfam_eq {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 * powerExpFamily (δ := δ) g p u =
      polynomialPeriodicSum g w u := by
  rw [← finProdFinEquiv.sum_comp (fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
    powerExpFamily (δ := δ) g p u), Fintype.sum_prod_type]
  simp only [powerExpFamily, Equiv.symm_apply_apply, polynomialPeriodicSum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem differentiableOn_hfam {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (p : Fin ((δ + 1) * N)) : DifferentiableOn ℂ (powerExpFamily (δ := δ) g p) UpperHalfPlaneSet₅ := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  unfold powerExpFamily
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact ((hg _).differentiableAt (isOpen_ball.mem_nhds (expTwoPiI_mem_ball hu))).comp u
    (differentiable_qParamOne u)

theorem hc_conn : IsConnected UpperHalfPlaneSet₅ :=
  ⟨⟨Complex.I, by simp [UpperHalfPlaneSet₅]⟩, ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_preconnected⟩

def CompactStripPart (S : ℝ) : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im ∧ u.im ≤ S}

theorem isCompact_compactStripPart (S : ℝ) : IsCompact (CompactStripPart S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [CompactStripPart, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2 + |S|, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have hre : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have him : |u.im| ≤ |S| := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans h4 (le_abs_self S)
    linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem shift_mem_Hc {ζ v : ℂ} (hζ : 3 / 4 ≤ ζ.im) (hv : v ∈ ball (0 : ℂ) (1 / 2)) : ζ + v ∈ UpperHalfPlaneSet₅ := by
  have h1 : ‖v‖ < 1 / 2 := by simpa using hv
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show 0 < (ζ + v).im
  rw [Complex.add_im]
  linarith

theorem ball_subset_Hc_of_mem_Kc (S : ℝ) {ζ : ℂ} (hζ : ζ ∈ CompactStripPart S) : ball ζ (2 * (1 / 4)) ⊆ UpperHalfPlaneSet₅ := by
  intro z hz
  have h : z = ζ + (z - ζ) := by ring
  rw [h]
  have hz' : ‖z - ζ‖ < 2 * (1 / 4) := by simpa [dist_eq_norm] using hz
  exact shift_mem_Hc hζ.2.2.1 (by rw [mem_ball_zero_iff]; linarith)

end ZilberPinkModularCurves.A.PeriodicPolynomialIndependence
