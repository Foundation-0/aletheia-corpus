import Ising.PaperII.Results.Definitions.FieldIdentification
import Ising.Shared.Pressure.Coercivity.Bipartite
import Ising.Shared.Pressure.ZeroField.Endpoint
import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.Shared.HighField.Virial.Main
import Ising.Shared.HighField.Virial.Inverse

set_option autoImplicit false

/-!
# Paper II challenge: C52 and C53 (section 6, the physical branch)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-- The derivative of `y ↦ log (2 cosh (a + y))` is `tanh (a + x)`. -/
theorem chBr_aux_hasDerivAt_log_two_cosh (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (2 * Real.cosh (a + y))) (Real.tanh (a + x)) x := by
  have h := Ising3D.coerc_hasDerivAt_log_two_cosh a 1 x
  simp only [mul_one, one_mul] at h
  exact h

/-- The derivative of `y ↦ tanh (a + y)` is `1 / cosh (a + x)²`. -/
theorem chBr_aux_hasDerivAt_tanh (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (a + y)) (1 / Real.cosh (a + x) ^ 2) x := by
  have h := (Ising3D.coerc_hasDerivAt_tanh (a + x)).comp x ((hasDerivAt_id x).const_add a)
  simp only [mul_one] at h
  exact h

/-- The single-sublattice comparison: if `|f_j| ≤ B` and `c ≤ #s`, then
`h ↦ h M + Σ_j log (2 cosh (f_j + h)) - c log (2 cosh (B + h))` is convex on `[0, ∞)`. -/
theorem chBr_aux_comb_convex {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M c B : ℝ)
    (hf : ∀ j ∈ s, |f j| ≤ B) (hc : c ≤ s.card) :
    ConvexOn ℝ (Set.Ici 0) fun h ↦ h * M + ∑ j ∈ s, Real.log (2 * Real.cosh (f j + h)) -
      c * Real.log (2 * Real.cosh (B + h)) := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun h ↦ h * M + ∑ j ∈ s, Real.log (2 * Real.cosh (f j + h)) -
      c * Real.log (2 * Real.cosh (B + h)))
      (M + ∑ j ∈ s, Real.tanh (f j + x) - c * Real.tanh (B + x)) x := by
    intro x
    have h1 : HasDerivAt (fun h : ℝ ↦ h * M) M x := by
      simpa using (hasDerivAt_id x).mul_const M
    exact (h1.add (HasDerivAt.fun_sum fun j _ ↦ chBr_aux_hasDerivAt_log_two_cosh (f j) x)).sub
      ((chBr_aux_hasDerivAt_log_two_cosh B x).const_mul c)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun h ↦ M + ∑ j ∈ s, Real.tanh (f j + h) -
      c * Real.tanh (B + h))
      (∑ j ∈ s, 1 / Real.cosh (f j + x) ^ 2 - c * (1 / Real.cosh (B + x) ^ 2)) x := by
    intro x
    exact ((HasDerivAt.fun_sum (u := s) fun j _ ↦ chBr_aux_hasDerivAt_tanh (f j) x).const_add
      M).sub ((chBr_aux_hasDerivAt_tanh B x).const_mul c)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd1 x).hasDerivWithinAt) (fun x _ ↦ (hd2 x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hB : 0 < Real.cosh (B + x) := Real.cosh_pos _
  have hterm : ∀ j ∈ s, 1 / Real.cosh (B + x) ^ 2 ≤ 1 / Real.cosh (f j + x) ^ 2 := by
    intro j hj
    have hfj := abs_le.1 (hf j hj)
    have habs : |f j + x| ≤ |B + x| :=
      (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
    have hcc := Real.cosh_le_cosh.2 habs
    have hpos : 0 < Real.cosh (f j + x) := Real.cosh_pos _
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le hcc 2)
  have hsum : (s.card : ℝ) * (1 / Real.cosh (B + x) ^ 2) ≤
      ∑ j ∈ s, 1 / Real.cosh (f j + x) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm
  have hc' : c * (1 / Real.cosh (B + x) ^ 2) ≤ (s.card : ℝ) * (1 / Real.cosh (B + x) ^ 2) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  linarith

/-- `log Σ_i exp (ψ_i)` is convex when every `ψ_i` is. -/
theorem chBr_aux_logSumExp_convexOn {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {D : Set ℝ} (ψ : ι → ℝ → ℝ) (hψ : ∀ i ∈ s, ConvexOn ℝ D (ψ i)) (hD : Convex ℝ D) :
    ConvexOn ℝ D fun x ↦ Real.log (∑ i ∈ s, Real.exp (ψ i x)) := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simp [this]
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simp [this]
  refine le_trans ?_ (Ising3D.zeroField_log_sum_exp_le s hs (fun i ↦ ψ i x) (fun i ↦ ψ i y)
    ha' hb' hab)
  refine Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs) ?_
  refine Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.2 ?_
  have h := (hψ i hi).2 hx hy ha hb hab
  simpa only [smul_eq_mul] using h


/-- Summing out the spins of the sublattice of parity `p`: the partition function of the box
in the field `h` is `Σ_T exp (h Σ_{o} σ_o + Σ_j log (2 cosh (field_j + h)))`, the sum over the
configurations `T` of the other sublattice. -/
theorem chBr_aux_partitionFn_marginal (Λ : Finset Ising3D.Site) (p : Bool) (K h : ℝ) :
    Ising3D.partitionFn Λ (fun _ ↦ K) h =
      ∑ T ∈ (Ising3D.coerc_side Λ (!p)).powerset,
        Real.exp (h * ∑ o ∈ Ising3D.coerc_side Λ (!p), Ising3D.spin T o +
          ∑ j ∈ Ising3D.coerc_side Λ p,
            Real.log (2 * Real.cosh (Ising3D.coerc_field Λ p (fun _ ↦ K) j T + h))) := by
  set I := Ising3D.coerc_side Λ p
  set O := Ising3D.coerc_side Λ (!p)
  have hU : I ∪ O = Λ := Ising3D.coerc_side_union Λ p
  have hdis : Disjoint I O := Ising3D.coerc_side_disjoint Λ p
  have key := Ising3D.coerc_marginal hdis
    (fun S ↦ Ising3D.coerc_wEnergy Λ (fun _ ↦ K) S + h * ∑ o ∈ O, Ising3D.spin S o)
    (fun S ↦ ∑ j ∈ I, Ising3D.spin S j) (fun T ↦ h * ∑ o ∈ O, Ising3D.spin T o)
    (fun j T ↦ Ising3D.coerc_field Λ p (fun _ ↦ K) j T) (fun _ _ ↦ 1)
    (fun X hX T hT ↦ by
      rw [Ising3D.coerc_wEnergy_eq_sum_side Λ p, add_comm]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun o ho ↦ ?_
        exact Ising3D.coerc_spin_union_right (Finset.mem_powerset.1 hX)
          (Finset.mem_filter.1 ho).2
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Ising3D.coerc_spin_union_left (Finset.mem_powerset.1 hT) (Finset.mem_filter.1 hj).2,
          Ising3D.coerc_field_union Λ p _ j (Finset.mem_powerset.1 hX)])
    (fun X hX T hT ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [Ising3D.coerc_spin_union_left (Finset.mem_powerset.1 hT) (Finset.mem_filter.1 hj).2,
        mul_one])
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) h
  simp only [one_mul, mul_one] at key
  rw [hU] at key
  rw [Ising3D.partitionFn, ← key]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Ising3D.boltzmann]
  congr 1
  have hsum : ∑ x ∈ Λ, Ising3D.spin S x =
      ∑ j ∈ I, Ising3D.spin S j + ∑ o ∈ O, Ising3D.spin S o := by
    rw [← hU, Finset.sum_union hdis]
  rw [hsum, Ising3D.coerc_wEnergy]
  simp only [Ising3D.bondSpin, mul_assoc]
  ring


/-- On a finite region `Λ`, for `K ≥ 0`,
`h ↦ log Z_Λ(K, h) - (#Λ/2) log (2 cosh (6K + h))` is convex on `[0, ∞)`: conditioning on the
smaller sublattice, the spins of the larger one are independent with local fields of modulus
at most `h + 6K`. -/
theorem chBr_aux_box_convex (Λ : Finset Ising3D.Site) {K : ℝ} (hK : 0 ≤ K) :
    ConvexOn ℝ (Set.Ici 0) fun h ↦ Real.log (Ising3D.partitionFn Λ (fun _ ↦ K) h) -
      (Λ.card : ℝ) / 2 * Real.log (2 * Real.cosh (6 * K + h)) := by
  have hcard : ∀ p : Bool, ((Ising3D.coerc_side Λ p).card : ℝ) +
      (Ising3D.coerc_side Λ (!p)).card = Λ.card := by
    intro p
    have h := Finset.card_union_of_disjoint (Ising3D.coerc_side_disjoint Λ p)
    rw [Ising3D.coerc_side_union Λ p] at h
    rw [h]
    push_cast
    ring
  obtain ⟨p, hp⟩ : ∃ p : Bool, (Λ.card : ℝ) / 2 ≤ (Ising3D.coerc_side Λ p).card := by
    by_cases ht : (Λ.card : ℝ) / 2 ≤ (Ising3D.coerc_side Λ true).card
    · exact ⟨true, ht⟩
    · refine ⟨false, ?_⟩
      have := hcard true
      simp only [Bool.not_true] at this
      linarith
  set O := Ising3D.coerc_side Λ (!p)
  set ψ : Finset Ising3D.Site → ℝ → ℝ := fun T h ↦ h * ∑ o ∈ O, Ising3D.spin T o +
    ∑ j ∈ Ising3D.coerc_side Λ p,
      Real.log (2 * Real.cosh (Ising3D.coerc_field Λ p (fun _ ↦ K) j T + h)) -
    (Λ.card : ℝ) / 2 * Real.log (2 * Real.cosh (6 * K + h)) with hψ
  have hconv : ∀ T ∈ O.powerset, ConvexOn ℝ (Set.Ici 0) (ψ T) := by
    intro T _
    refine chBr_aux_comb_convex _ _ _ _ _ (fun j _ ↦ ?_) hp
    have h := Ising3D.coerc_abs_field_le Λ p (u := fun _ ↦ K) (fun _ ↦ hK) j T
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have hne : O.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  refine (chBr_aux_logSumExp_convexOn O.powerset hne ψ hconv (convex_Ici 0)).congr ?_
  intro h _
  dsimp only
  rw [chBr_aux_partitionFn_marginal Λ p K h]
  have e : ∀ T, Real.exp (ψ T h) = Real.exp (h * ∑ o ∈ O, Ising3D.spin T o +
      ∑ j ∈ Ising3D.coerc_side Λ p,
        Real.log (2 * Real.cosh (Ising3D.coerc_field Λ p (fun _ ↦ K) j T + h))) /
      Real.exp ((Λ.card : ℝ) / 2 * Real.log (2 * Real.cosh (6 * K + h))) := by
    intro T
    rw [hψ, Real.exp_sub]
  simp only [e, ← Finset.sum_div]
  rw [Real.log_div (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne).ne' (Real.exp_pos _).ne',
    Real.log_exp]


/-- For `K ≥ 0`, `h ↦ ψ(K, h) - ½ log (2 cosh (6K + h))` is convex on `[0, ∞)`. -/
theorem chBr_aux_pressure_convex {K : ℝ} (hK : 0 ≤ K) :
    ConvexOn ℝ (Set.Ici 0) fun h ↦ Ising3D.pressure (fun _ ↦ K) h -
      1 / 2 * Real.log (2 * Real.cosh (6 * K + h)) := by
  refine Ising3D.coerc_convexOn_of_tendsto (l := atTop)
    (F := fun (L : Fin 3 → ℕ) h ↦ ((L 0 * L 1 * L 2 : ℕ) : ℝ)⁻¹ •
      (Real.log (Ising3D.partitionFn (Ising3D.box L) (fun _ ↦ K) h) -
        ((Ising3D.box L).card : ℝ) / 2 * Real.log (2 * Real.cosh (6 * K + h))))
    (convex_Ici 0) (fun L ↦ (chBr_aux_box_convex (Ising3D.box L) hK).smul (by positivity))
    fun h _ ↦ ?_
  refine ((Ising3D.tendsto_pressure (fun _ ↦ K) h).sub
    (tendsto_const_nhds (x := 1 / 2 * Real.log (2 * Real.cosh (6 * K + h))))).congr' ?_
  filter_upwards [eventually_ge_atTop (fun _ ↦ 1 : Fin 3 → ℕ)] with L hL
  have h0 : 1 ≤ L 0 := hL 0
  have h1 : 1 ≤ L 1 := hL 1
  have h2 : 1 ≤ L 2 := hL 2
  have hN : ((L 0 * L 1 * L 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < L 0 * L 1 * L 2 := by positivity
    exact_mod_cast this.ne'
  rw [Ising3D.card_box, smul_eq_mul]
  field_simp


/-- A function with a monotone restriction to `(0, ∞)` has a nonnegative derivative at every
`h > 0`. -/
theorem chBr_aux_deriv_nonneg_of_mono {g : ℝ → ℝ} {d h : ℝ} (hh : 0 < h)
    (hg : ∀ x y : ℝ, 0 < x → x < y → g x ≤ g y) (hd : HasDerivAt g d h) : 0 ≤ d := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono h (s := Set.Ioi h) fun x (hx : h < x) ↦ (ne_of_gt hx : x ≠ h))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : h < x)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hg h x hh hx)) (sub_nonneg.2 hx.le)

/-- **The finite-volume susceptibility bound in the limit.** For `K ≥ 0` and `h > 0`, if
`m(x) = 1 - 2 Re (t F_K'(t))`, `t = e^{-2x}`, has derivative `d` at `h`, then
`d ≥ ½ sech² (h + 6K)`. -/
theorem chBr_aux_secondDeriv_bound {K : ℝ} (hK : 0 ≤ K) {h d : ℝ} (hh : 0 < h)
    (hd : HasDerivAt (fun x : ℝ ↦ 1 - 2 * (((Real.exp (-2 * x) : ℝ) : ℂ) *
      deriv (Ising3D.hfScalar K) ((Real.exp (-2 * x) : ℝ) : ℂ)).re) d h) :
    1 / 2 * (1 / Real.cosh (h + 6 * K)) ^ 2 ≤ d := by
  set m : ℝ → ℝ := fun x ↦ 1 - 2 * (((Real.exp (-2 * x) : ℝ) : ℂ) *
    deriv (Ising3D.hfScalar K) ((Real.exp (-2 * x) : ℝ) : ℂ)).re with hm
  set D : ℝ → ℝ := fun x ↦ Ising3D.pressure (fun _ ↦ K) x -
    1 / 2 * Real.log (2 * Real.cosh (6 * K + x)) with hD
  have hconv : ConvexOn ℝ (Set.Ici 0) D := chBr_aux_pressure_convex hK
  have hDd : ∀ x : ℝ, 0 < x → HasDerivAt D (m x - 1 / 2 * Real.tanh (6 * K + x)) x := fun x hx ↦
    (Ising3D.zeroField_pressure_hasDerivAt_field hK hx).sub
      ((chBr_aux_hasDerivAt_log_two_cosh (6 * K) x).const_mul (1 / 2))
  have hmono : ∀ x y : ℝ, 0 < x → x < y →
      m x - 1 / 2 * Real.tanh (6 * K + x) ≤ m y - 1 / 2 * Real.tanh (6 * K + y) := by
    intro x y hx hxy
    have hx' : x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hx.le
    have hy' : y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (hx.trans hxy).le
    exact (hconv.le_slope_of_hasDerivAt hx' hy' hxy (hDd x hx)).trans
      (hconv.slope_le_of_hasDerivAt hx' hy' hxy (hDd y (hx.trans hxy)))
  have h2 := hd.sub ((chBr_aux_hasDerivAt_tanh (6 * K) h).const_mul (1 / 2))
  have h3 := chBr_aux_deriv_nonneg_of_mono hh hmono h2
  rw [one_div_pow, add_comm h]
  linarith


/-- On the real segment `(-1, 1)` the derivative of `F_K` is real. -/
theorem chBr_aux_deriv_real {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx : |x| < 1) :
    ∃ r : ℝ, deriv (Ising3D.hfScalar K) (x : ℂ) = (r : ℂ) := by
  have hn : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨∑' n : ℕ, (n : ℝ) * Ising3D.mayerCoeff n K * x ^ (n - 1), ?_⟩
  rw [(Ising3D.hfScalar_hasDerivAt hK hn).deriv, Complex.ofReal_tsum]
  push_cast
  rfl

/-- `ρ(z) = z F_K'(z)` is analytic on the unit disk. -/
theorem chBr_aux_rho_analytic {K : ℝ} (hK : 0 ≤ K) :
    AnalyticOnNhd ℂ (fun z ↦ z * deriv (Ising3D.hfScalar K) z) (ball 0 1) :=
  analyticOnNhd_id.mul (Ising3D.hfScalar_analyticOnNhd hK).deriv

/-- `ρ(z) = z F_K'(z)` is real on the real segment `(-1, 1)`. -/
theorem chBr_aux_rho_real {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx : |x| < 1) :
    (x : ℂ) * deriv (Ising3D.hfScalar K) (x : ℂ) =
      (((x : ℂ) * deriv (Ising3D.hfScalar K) (x : ℂ)).re : ℂ) := by
  obtain ⟨r, hr⟩ := chBr_aux_deriv_real hK hx
  rw [hr, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The derivative of `ρ(z) = z F_K'(z)` is real on the real segment `(-1, 1)`. -/
theorem chBr_aux_rho_deriv_real {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx : |x| < 1) :
    deriv (fun z ↦ z * deriv (Ising3D.hfScalar K) z) (x : ℂ) =
      ((deriv (fun z ↦ z * deriv (Ising3D.hfScalar K) z) (x : ℂ)).re : ℂ) := by
  set ρ : ℂ → ℂ := fun z ↦ z * deriv (Ising3D.hfScalar K) z
  have hmem : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hρ : HasDerivAt ρ (deriv ρ x) x :=
    (chBr_aux_rho_analytic hK x hmem).differentiableAt.hasDerivAt
  have hg := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hρ.comp_ofReal)
  have hz : HasDerivAt (fun s : ℝ ↦ Complex.imCLM (ρ s)) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    have hU : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds (abs_lt.1 hx).1 (abs_lt.1 hx).2
    filter_upwards [hU] with s hs
    have hs' : |s| < 1 := abs_lt.2 hs
    simp only [Complex.imCLM_apply, ρ]
    rw [chBr_aux_rho_real hK hs', Complex.ofReal_im]
  have him : (deriv ρ x).im = 0 := by
    have := hg.unique hz
    simpa using this
  exact Complex.ext (by simp) (by simp [him])


/-- For `0 < y ≤ 1`, `ρ_y(z) = z F_K'(z)` on the unit disk, `K = -¼ log y`. -/
theorem chBr_aux_minusDensity_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    minusDensity y z = z * deriv (Ising3D.hfScalar (Ising3D.p2D_K y)) z := by
  have hev : fy y =ᶠ[𝓝 z] Ising3D.hfScalar (Ising3D.p2D_K y) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (ch_fy_eq y hy0 hy1)
  rw [minusDensity, hev.deriv_eq]

/-- For `0 < y ≤ 1`, the derivatives of `ρ_y` and of `z ↦ z F_K'(z)` agree on the unit disk. -/
theorem chBr_aux_deriv_minusDensity_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (minusDensity y) z =
      deriv (fun w ↦ w * deriv (Ising3D.hfScalar (Ising3D.p2D_K y)) w) z := by
  have hev : minusDensity y =ᶠ[𝓝 z]
      fun w ↦ w * deriv (Ising3D.hfScalar (Ising3D.p2D_K y)) w :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ chBr_aux_minusDensity_eq hy0 hy1 hw
  exact hev.deriv_eq

/-- For `0 < y ≤ 1` and `h > 0`, `m(y, h) = 1 - 2 Re (t F_K'(t))`, `t = e^{-2h}`. -/
theorem chBr_aux_magnetization_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {h : ℝ} (hh : 0 < h) :
    magnetization y h = 1 - 2 * (((Real.exp (-2 * h) : ℝ) : ℂ) *
      deriv (Ising3D.hfScalar (Ising3D.p2D_K y)) ((Real.exp (-2 * h) : ℝ) : ℂ)).re := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1).1
  rw [chP_aux_magnetization_eq y hy0 hy1, Ising3D.exAG_mag, ← ch_couplingOf_eq, chU_aux_K]
  exact (Ising3D.zeroField_pressure_hasDerivAt_field hK hh).deriv


/-- The chain rule for `x ↦ 1 - 2 ρ(e^{-2x})`, `ρ(z) = z F_K'(z)`. -/
theorem chBr_aux_mag_hasDerivAt {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun x : ℝ ↦ 1 - 2 * (((Real.exp (-2 * x) : ℝ) : ℂ) *
        deriv (Ising3D.hfScalar K) ((Real.exp (-2 * x) : ℝ) : ℂ)))
      (4 * ((Real.exp (-2 * h) : ℝ) : ℂ) *
        deriv (fun z ↦ z * deriv (Ising3D.hfScalar K) z) ((Real.exp (-2 * h) : ℝ) : ℂ)) h := by
  set ρ : ℂ → ℂ := fun z ↦ z * deriv (Ising3D.hfScalar K) z with hρdef
  have hmem := chU_aux_exp_mem hh
  have hρ : HasDerivAt ρ (deriv ρ ((Real.exp (-2 * h) : ℝ) : ℂ)) ((Real.exp (-2 * h) : ℝ) : ℂ) :=
    (chBr_aux_rho_analytic hK _ hmem).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * h) * (-2 * 1)) h :=
    ((hasDerivAt_id h).const_mul (-2)).exp
  have hc := (hρ.comp_ofReal.scomp h he).const_mul 2 |>.const_sub 1
  refine hc.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring


/-- **C52 (eq:density-monotone, the physical branch is increasing).** For `0 < y < 1` and `h > 0`,
`t = e^{-2h}`: the magnetization is differentiable in `h`, and
`∂_h² ψ_3D(y, h) = 4 t ρ_y'(t) ≥ ½ sech²(h + 6K) > 0`. -/
theorem density_monotone (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (h : ℝ) (hh : 0 < h) :
    HasDerivAt (fun h' : ℝ ↦ ((magnetization y h' : ℝ) : ℂ))
      (4 * ((Real.exp (-2 * h) : ℝ) : ℂ) * deriv (minusDensity y) ((Real.exp (-2 * h) : ℝ) : ℂ))
      h ∧
    1 / 2 * (1 / Real.cosh (h + 6 * couplingOf y)) ^ 2 ≤
      (4 * ((Real.exp (-2 * h) : ℝ) : ℂ) *
        deriv (minusDensity y) ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
    0 < 1 / 2 * (1 / Real.cosh (h + 6 * couplingOf y)) ^ 2 := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1.le).1
  set K := Ising3D.p2D_K y with hKdef
  have hmem := chU_aux_exp_mem hh
  rw [chBr_aux_deriv_minusDensity_eq hy0 hy1.le hmem, chU_aux_K]
  have hc := chBr_aux_mag_hasDerivAt hK hh
  have hev : (fun x : ℝ ↦ 1 - 2 * (((Real.exp (-2 * x) : ℝ) : ℂ) *
      deriv (Ising3D.hfScalar K) ((Real.exp (-2 * x) : ℝ) : ℂ))) =ᶠ[𝓝 h]
      fun x ↦ ((magnetization y x : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hh] with x (hx : 0 < x)
    have hx1 : |Real.exp (-2 * x)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.2 (by linarith)
    rw [chBr_aux_magnetization_eq hy0 hy1.le hx, Complex.ofReal_sub, Complex.ofReal_mul,
      ← chBr_aux_rho_real hK hx1, Complex.ofReal_one, Complex.ofReal_ofNat]
  refine ⟨hc.congr_of_eventuallyEq hev.symm, ?_, by positivity⟩
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt h hc
  refine chBr_aux_secondDeriv_bound hK hh ?_
  convert hre using 1
  · funext x
    simp
  · rfl

/-- `ρ_y` is holomorphic on the unit disk. -/
theorem chBr_aux_minusDensity_analytic {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    AnalyticOnNhd ℂ (minusDensity y) (ball 0 1) :=
  (chBr_aux_rho_analytic (Ising3D.p2D_K_spec hy0 hy1).1).congr isOpen_ball
    fun _ hz ↦ (chBr_aux_minusDensity_eq hy0 hy1 hz).symm

/-- `ρ_y` is real on the real segment `(-1, 1)`. -/
theorem chBr_aux_minusDensity_real {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {s : ℝ} (hs : |s| < 1) :
    minusDensity y s = ((minusDensity y s).re : ℂ) := by
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  rw [chBr_aux_minusDensity_eq hy0 hy1 hmem]
  exact chBr_aux_rho_real (Ising3D.p2D_K_spec hy0 hy1).1 hs

/-- The real derivative of `s ↦ Re ρ_y(s)` on `(-1, 1)`. -/
theorem chBr_aux_R_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun x : ℝ ↦ (minusDensity y x).re) (deriv (minusDensity y) s).re s := by
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hd : HasDerivAt (minusDensity y) (deriv (minusDensity y) s) s :=
    (chBr_aux_minusDensity_analytic hy0 hy1 _ hmem).differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd.comp_ofReal

/-- `s ↦ Re ρ_y(s)` is real analytic on `(-1, 1)`. -/
theorem chBr_aux_R_analyticAt {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {s : ℝ} (hs : |s| < 1) :
    AnalyticAt ℝ (fun x : ℝ ↦ (minusDensity y x).re) s := by
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hA := (chBr_aux_minusDensity_analytic hy0 hy1 _ hmem).restrictScalars (𝕜 := ℝ)
  have h1 : AnalyticAt ℝ (fun x : ℝ ↦ minusDensity y (Complex.ofRealCLM x)) s :=
    hA.comp (Complex.ofRealCLM.analyticAt s)
  exact Complex.reCLM.analyticAt _ |>.comp h1

/-- For `0 < y < 1` the derivative of `ρ_y` is positive on `(0, 1)` (from C52). -/
theorem chBr_aux_deriv_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) : 0 < (deriv (minusDensity y) s).re := by
  set h := -Real.log s / 2 with hdef
  have hh : 0 < h := by
    have := Real.log_neg hs0 hs1
    rw [hdef]
    linarith
  have ht : Real.exp (-2 * h) = s := by
    rw [hdef, show -2 * (-Real.log s / 2) = Real.log s by ring, Real.exp_log hs0]
  obtain ⟨-, h2, h3⟩ := density_monotone y hy0 hy1 h hh
  rw [ht, show (4 : ℂ) * (s : ℂ) = ((4 * s : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul] at h2
  have h4 : 0 < 4 * s * (deriv (minusDensity y) s).re := h3.trans_le h2
  exact pos_of_mul_pos_right h4 (by positivity)

/-- For `0 < y < 1`, `s ↦ Re ρ_y(s)` is strictly increasing on `(0, 1)`. -/
theorem chBr_aux_strictMonoOn {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    StrictMonoOn (fun s : ℝ ↦ (minusDensity y s).re) (Set.Ioo 0 1) := by
  have hab : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |s| < 1 := fun s hs ↦
    abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun s hs ↦ (chBr_aux_R_hasDerivAt hy0 hy1.le (hab s hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  rw [(chBr_aux_R_hasDerivAt hy0 hy1.le (hab s hs)).deriv]
  exact chBr_aux_deriv_pos hy0 hy1 hs.1 hs.2

/-- `Re ρ_y(s) → 0` as `s → 0`. -/
theorem chBr_aux_R_tendsto_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (fun s : ℝ ↦ (minusDensity y s).re) (𝓝 0) (𝓝 0) := by
  have h := (chBr_aux_R_hasDerivAt hy0 hy1 (s := 0) (by simp)).continuousAt.tendsto
  simpa [minusDensity] using h

/-- `Re ρ_y(s) → (1 - m_sp(y))/2` as `s ↑ 1` (the endpoint density of the library). -/
theorem chBr_aux_R_tendsto_one {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (fun s : ℝ ↦ (minusDensity y s).re) (𝓝[<] 1)
      (𝓝 ((1 - spontaneousMag y) / 2)) := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1).1
  rw [chA_aux_spontaneousMag y hy0 hy1, ← ch_couplingOf_eq, chU_aux_K]
  refine (Ising3D.zeroField_endpoint_density hK).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  rw [chBr_aux_minusDensity_eq hy0 hy1 hmem]

/-- The endpoint `r_+(y)` is the limit of `Re ρ_y` at `1⁻` and equals `(1 - m_sp(y))/2`. -/
theorem chBr_aux_endpoint_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    densityEndpoint y = (1 - spontaneousMag y) / 2 :=
  (chBr_aux_R_tendsto_one hy0 hy1).limUnder_eq

/-- For `0 < y < 1` and `0 < s < 1`: `0 < Re ρ_y(s) < r_+(y)`. -/
theorem chBr_aux_R_mem {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    0 < (minusDensity y s).re ∧ (minusDensity y s).re < densityEndpoint y := by
  have hmono := chBr_aux_strictMonoOn hy0 hy1
  have hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (minusDensity y u).re := by
    intro u hu
    refine le_of_tendsto ((chBr_aux_R_tendsto_zero hy0 hy1.le).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT hu.1] with v hv
    exact (hmono ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2).le
  have hs2 : s / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs3 : (s + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(hnn _ hs2).trans_lt (hmono hs2 hs (by linarith [hs.1])), ?_⟩
  refine (hmono hs hs3 (by linarith [hs.2])).trans_le ?_
  rw [chBr_aux_endpoint_eq hy0 hy1.le]
  refine ge_of_tendsto (chBr_aux_R_tendsto_one hy0 hy1.le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (s + 1) / 2 < 1 by linarith [hs.2])] with v hv
  exact hmono.monotoneOn hs3 ⟨hs3.1.trans hv.1, hv.2⟩ hv.1.le

/-- For `0 < y < 1`, `r_+(y) > 0`. -/
theorem chBr_aux_endpoint_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : 0 < densityEndpoint y := by
  have h := chBr_aux_R_mem hy0 hy1 (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact h.1.trans h.2

/-- Every `r ∈ (0, r_+)` is a value `Re ρ_y(s)`, `s ∈ (0, 1)`. -/
theorem chBr_aux_R_surj {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (densityEndpoint y)) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, (minusDensity y s).re = r := by
  have hmono := chBr_aux_strictMonoOn hy0 hy1
  have hab : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |s| < 1 := fun s hs ↦
    abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨a, ha, hra⟩ : ∃ a ∈ Set.Ioo (0 : ℝ) 1, (minusDensity y a).re < r := by
    have h1 := ((chBr_aux_R_tendsto_zero hy0 hy1.le).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds hr.1)
    have h2 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨a, h1a, h2a⟩ := (h1.and h2).exists
    exact ⟨a, h2a, h1a⟩
  obtain ⟨b, hb, hrb⟩ : ∃ b ∈ Set.Ioo (0 : ℝ) 1, r < (minusDensity y b).re := by
    have ht := chBr_aux_R_tendsto_one hy0 hy1.le
    rw [← chBr_aux_endpoint_eq hy0 hy1.le] at ht
    have h1 := ht.eventually (lt_mem_nhds hr.2)
    have h2 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨b, h1b, h2b⟩ := (h1.and h2).exists
    exact ⟨b, h2b, h1b⟩
  have hab' : a ≤ b := by
    by_contra hba
    have := hmono hb ha (not_le.1 hba)
    linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ (minusDensity y s).re) (Set.Icc a b) := fun s hs ↦
    (chBr_aux_R_hasDerivAt hy0 hy1.le (hab s ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩)
      ).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hab' hcont ⟨hra.le, hrb.le⟩
  exact ⟨s, ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩, hsr⟩

/-- An inverse of `s ↦ Re ρ_y(s)` from `(0, r_+)` to `(0, 1)`, with the value `1` at `r_+`. -/
theorem chBr_aux_inverse_exists {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃ τ : ℝ → ℝ, (∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) ∧ τ (densityEndpoint y) = 1 := by
  classical
  refine ⟨fun r ↦ if h : r ∈ Set.Ioo 0 (densityEndpoint y) then
    (chBr_aux_R_surj hy0 hy1 h).choose else 1, fun r hr ↦ ?_, ?_⟩
  · simp only [hr, ↓reduceDIte]
    exact (chBr_aux_R_surj hy0 hy1 hr).choose_spec
  · simp

/-- The inverse is determined by its defining property. -/
theorem chBr_aux_inverse_unique {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    {r s : ℝ} (hr : r ∈ Set.Ioo 0 (densityEndpoint y)) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hrs : (minusDensity y s).re = r) : τ r = s :=
  (chBr_aux_strictMonoOn hy0 hy1).injOn (hτ r hr).1 hs ((hτ r hr).2.trans hrs.symm)

/-- `τ_y(r) → 1` as `r ↑ r_+`, from below. -/
theorem chBr_aux_inverse_tendsto_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) :
    Tendsto τ (𝓝[<] (densityEndpoint y)) (𝓝[<] 1) := by
  have hmono := chBr_aux_strictMonoOn hy0 hy1
  have key : ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝[<] (densityEndpoint y),
      r ∈ Set.Ioo 0 (densityEndpoint y) ∧ s₁ < τ r := by
    intro s₁ hs₁
    obtain ⟨h1, h2⟩ := chBr_aux_R_mem hy0 hy1 hs₁
    filter_upwards [Ioo_mem_nhdsLT h2] with r hr
    have hr' : r ∈ Set.Ioo 0 (densityEndpoint y) := ⟨h1.trans hr.1, hr.2⟩
    refine ⟨hr', ?_⟩
    rw [← hmono.lt_iff_lt hs₁ (hτ r hr').1, (hτ r hr').2]
    exact hr.1
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
  · have hs : max a (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_max_of_lt_right (by norm_num), max_lt ha (by norm_num)⟩
    filter_upwards [key _ hs] with r hr
    exact (le_max_left _ _).trans_lt hr.2
  · filter_upwards [key (1 / 2) ⟨by norm_num, by norm_num⟩] with r hr
    exact (hτ r hr.1).1.2.trans ha
  · filter_upwards [key (1 / 2) ⟨by norm_num, by norm_num⟩] with r hr
    exact (hτ r hr.1).1.2

/-- `τ_y(r) → 0` as `r ↓ 0`. -/
theorem chBr_aux_inverse_tendsto_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) :
    Tendsto τ (𝓝[>] 0) (𝓝 0) := by
  have hmono := chBr_aux_strictMonoOn hy0 hy1
  have hpos := chBr_aux_endpoint_pos hy0 hy1
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    exact ha.trans (hτ r hr).1.1
  · have hs : min a (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min ha (by norm_num), min_lt_of_right_lt (by norm_num)⟩
    obtain ⟨h1, h2⟩ := chBr_aux_R_mem hy0 hy1 hs
    filter_upwards [Ioo_mem_nhdsGT h1] with r hr
    have hr' : r ∈ Set.Ioo 0 (densityEndpoint y) := ⟨hr.1, hr.2.trans h2⟩
    have : τ r < min a (1 / 2) := by
      rw [← hmono.lt_iff_lt (hτ r hr').1 hs, (hτ r hr').2]
      exact hr.2
    exact this.trans_le (min_le_left _ _)

/-- The inverse `τ_y` is real analytic on `(0, r_+)` (real analytic inverse function theorem). -/
theorem chBr_aux_inverse_analytic {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) :
    AnalyticOnNhd ℝ τ (Set.Ioo 0 (densityEndpoint y)) := by
  intro r₀ hr₀
  obtain ⟨hs₀, hRs₀⟩ := hτ r₀ hr₀
  set s₀ := τ r₀
  have habs : |s₀| < 1 := abs_lt.2 ⟨by linarith [hs₀.1], hs₀.2⟩
  have hR := chBr_aux_R_analyticAt hy0 hy1.le habs
  have hne : deriv (fun x : ℝ ↦ (minusDensity y x).re) s₀ ≠ 0 := by
    rw [(chBr_aux_R_hasDerivAt hy0 hy1.le habs).deriv]
    exact (chBr_aux_deriv_pos hy0 hy1 hs₀.1 hs₀.2).ne'
  have hg := hR.analyticAt_localInverse hne
  have hleft := (hR.hasStrictDerivAt.eventually_left_inverse hne).self_of_nhds
  have hright := hR.hasStrictDerivAt.eventually_right_inverse hne
  set g := hR.hasStrictDerivAt.localInverse _ _ _ hne
  simp only [hRs₀] at hg hleft hright
  have hcont : ∀ᶠ r in 𝓝 r₀, g r ∈ Set.Ioo (0 : ℝ) 1 := by
    have := hg.continuousAt.tendsto
    rw [hleft] at this
    exact this.eventually (isOpen_Ioo.mem_nhds hs₀)
  refine hg.congr ?_
  filter_upwards [hcont, hright, isOpen_Ioo.mem_nhds hr₀] with r h1 h2 h3
  exact (chBr_aux_inverse_unique hy0 hy1 hτ h3 h1 h2).symm

/-- The block series `Φ_K(r) = B_K'(r)` is real at real `r`. -/
theorem chBr_aux_bder_real (K r : ℝ) :
    Ising3D.blockRed_bder K r = ((Ising3D.blockRed_bder K r).re : ℂ) := by
  have h : Ising3D.blockRed_bder K r =
      ((∑' m : ℕ, Ising3D.blockRed_bderCoeff K m * r ^ m : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, Ising3D.blockRed_bder]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-- (eq:density-inverse) along the branch: near `r = 0⁺`,
`log (r / (a τ_y(r))) = Φ_y(r)`. -/
theorem chBr_aux_phiHat_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ((Real.log (r / (y ^ 3 * τ r)) : ℝ) : ℂ) =
      blockPhi (couplingOf y) r := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1.le).1
  set K := Ising3D.p2D_K y with hKdef
  have ha : y ^ 3 = Ising3D.blockRed_act K := by
    rw [← gasActivity_couplingOf hy0, chS6_gasActivity_eq, couplingOf_eq_p2D_K]
  rw [chS6_blockPhi_eq, couplingOf_eq_p2D_K, ha]
  have hτc : Tendsto (fun r : ℝ ↦ ((τ r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (chBr_aux_inverse_tendsto_zero hy0 hy1 hτ)
    simpa [Function.comp_def] using this
  have hrad : 0 < Ising3D.blockRed_radius K := by
    unfold Ising3D.blockRed_radius
    have := Ising3D.blockEq_act_pos K
    positivity
  filter_upwards [hτc.eventually (Ising3D.blockRed_density_physical hK),
    Ioo_mem_nhdsGT (chBr_aux_endpoint_pos hy0 hy1), Ioo_mem_nhdsGT hrad] with r hD hr hr2
  obtain ⟨hs, hRs⟩ := hτ r hr
  have hsabs : |τ r| < 1 := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  have hmem : ((τ r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hρ : ((τ r : ℝ) : ℂ) * deriv (Ising3D.hfScalar K) ((τ r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← chBr_aux_minusDensity_eq hy0 hy1.le hmem, chBr_aux_minusDensity_real hy0 hy1.le hsabs,
      hRs]
  have hnorm : ‖(r : ℂ)‖ < Ising3D.blockRed_radius K := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr2.2
  rw [Ising3D.blockRed_DensityEq, hρ] at hD
  have hexp : Complex.exp (Ising3D.blockRed_bder K r) = Ising3D.blockRed_A K r ^ 6 /
      (1 - (r : ℂ)) ^ 5 * Complex.exp (Ising3D.blockRed_kernel K r) := by
    rw [Ising3D.blockRed_bder_eq hK hnorm, Complex.exp_add, Ising3D.blockEq_exp_g hK hnorm]
  set φ := (Ising3D.blockRed_bder K r).re
  have hφ := chBr_aux_bder_real K r
  have hD' : (r : ℂ) = ((Ising3D.blockRed_act K * τ r * Real.exp φ : ℝ) : ℂ) := by
    rw [hD, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, ← hφ, hexp]
    ring
  have hreal := Complex.ofReal_injective hD'
  have hpos : 0 < Ising3D.blockRed_act K * τ r := mul_pos (Ising3D.blockEq_act_pos K) hs.1
  have hq : r / (Ising3D.blockRed_act K * τ r) = Real.exp φ := by
    rw [div_eq_iff hpos.ne']
    linear_combination hreal
  rw [hq, Real.log_exp]
  exact hφ.symm

/-- The ratio `r / (a τ_y(r))` stays between two positive constants on `(0, r_+]`. -/
theorem chBr_aux_ratio_bounds {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    (hτ1 : τ (densityEndpoint y) = 1) :
    ∃ L U : ℝ, 0 < L ∧ ∀ r ∈ Set.Ioc 0 (densityEndpoint y),
      L ≤ r / (y ^ 3 * τ r) ∧ r / (y ^ 3 * τ r) ≤ U := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1.le).1
  set K := Ising3D.p2D_K y with hKdef
  set rp := densityEndpoint y with hrp
  have hrp0 : 0 < rp := chBr_aux_endpoint_pos hy0 hy1
  have ha : 0 < y ^ 3 := by positivity
  have hmono := chBr_aux_strictMonoOn hy0 hy1
  set u : ℝ → ℝ := fun s ↦ (deriv (Ising3D.hfScalar K) (s : ℂ)).re with hu
  have hRu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (minusDensity y s).re = s * u s := by
    intro s hs
    have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
    rw [chBr_aux_minusDensity_eq hy0 hy1.le hmem, Complex.re_ofReal_mul]
  have hcont : ContinuousOn u (Set.Icc 0 (1 / 2)) := by
    intro s hs
    have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := ((Ising3D.hfScalar_analyticOnNhd hK).deriv _ hmem).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (h1.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hupos : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < u s := by
    intro s hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, hu]
      simp only [Complex.ofReal_zero]
      rw [Ising3D.blockEq_deriv_hfScalar_zero hK, Complex.ofReal_re]
      exact Ising3D.blockEq_act_pos K
    · have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, by linarith [hs.2]⟩
      have h1 := (chBr_aux_R_mem hy0 hy1 hs').1
      rw [hRu s hs'] at h1
      exact pos_of_mul_pos_right h1 h0.le
  have hne : (Set.Icc (0 : ℝ) (1 / 2)).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨s₁, hs₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨s₂, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set c := (minusDensity y ((1 / 2 : ℝ) : ℂ)).re
  have hc := chBr_aux_R_mem hy0 hy1 hhalf
  refine ⟨min (u s₁ / y ^ 3) (c / y ^ 3), max (u s₂ / y ^ 3) (2 * rp / y ^ 3),
    lt_min (div_pos (hupos s₁ hs₁) ha) (div_pos hc.1 ha), fun r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with hreq | hrlt
  · rw [hreq, hτ1, mul_one]
    refine ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_right hc.2.le ha.le),
      le_trans ?_ (le_max_right _ _)⟩
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  obtain ⟨hs, hRs⟩ := hτ r ⟨hr.1, hrlt⟩
  set s := τ r
  by_cases hsh : s ≤ 1 / 2
  · have hsI : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs.1.le, hsh⟩
    have hq : r / (y ^ 3 * s) = u s / y ^ 3 := by
      rw [← hRs, hRu s hs]
      field_simp [hs.1.ne']
    rw [hq]
    exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right (hmin hsI) ha.le),
      (div_le_div_of_nonneg_right (hmax hsI) ha.le).trans (le_max_left _ _)⟩
  · push Not at hsh
    have hcr : c < r := by
      rw [← hRs]
      exact hmono hhalf hs hsh
    have hden : 0 < y ^ 3 * s := mul_pos ha hs.1
    refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
    · rw [div_le_div_iff₀ ha hden]
      have : c * (y ^ 3 * s) ≤ c * y ^ 3 := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right ha.le hs.2.le) hc.1.le
      nlinarith
    · rw [div_le_div_iff₀ hden ha]
      have e1 : r * y ^ 3 ≤ rp * y ^ 3 := mul_le_mul_of_nonneg_right hrlt.le ha.le
      have e2 : rp * y ^ 3 * 1 ≤ rp * y ^ 3 * (2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith

/-- `Φ̂_y(r) = log (r / (a τ_y(r)))` is bounded on `(0, r_+]`. -/
theorem chBr_aux_phiHat_bound {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    (hτ1 : τ (densityEndpoint y) = 1) :
    ∃ M : ℝ, ∀ r ∈ Set.Ioc 0 (densityEndpoint y), |Real.log (r / (y ^ 3 * τ r))| ≤ M := by
  obtain ⟨L, U, hL, hLU⟩ := chBr_aux_ratio_bounds hy0 hy1 hτ hτ1
  refine ⟨|Real.log L| + |Real.log U|, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hLU r hr
  have l1 := Real.log_le_log hL h1
  have l2 := Real.log_le_log (hL.trans_le h1) h2
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log L), le_abs_self (Real.log U),
    abs_nonneg (Real.log L), abs_nonneg (Real.log U)]

/-- `Φ̂_y` is continuous on `(0, r_+)`. -/
theorem chBr_aux_phiHat_continuousOn {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) :
    ContinuousOn (fun r ↦ Real.log (r / (y ^ 3 * τ r))) (Set.Ioo 0 (densityEndpoint y)) := by
  intro r hr
  have hτc := (chBr_aux_inverse_analytic hy0 hy1 hτ r hr).continuousAt
  have hs := (hτ r hr).1
  have hden : y ^ 3 * τ r ≠ 0 := (mul_pos (by positivity) hs.1).ne'
  have hq : r / (y ^ 3 * τ r) ≠ 0 := div_ne_zero hr.1.ne' hden
  exact (continuousAt_id.div (continuousAt_const.mul hτc) hden).log hq |>.continuousWithinAt

/-- `Φ̂_y` is integrable on `[0, r_+]`. -/
theorem chBr_aux_phiHat_integrable {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    (hτ1 : τ (densityEndpoint y) = 1) :
    IntervalIntegrable (fun r ↦ Real.log (r / (y ^ 3 * τ r))) volume 0 (densityEndpoint y) := by
  obtain ⟨M, hM⟩ := chBr_aux_phiHat_bound hy0 hy1 hτ hτ1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (chBr_aux_endpoint_pos hy0 hy1).le]
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    ((chBr_aux_phiHat_continuousOn hy0 hy1 hτ).aestronglyMeasurable measurableSet_Ioo) M ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM r ⟨hr.1, hr.2.le⟩

/-- The real part of `F_K` on `(-1, 1)` has derivative `Re F_K'`. -/
theorem chBr_aux_fR_hasDerivAt {K : ℝ} (hK : 0 ≤ K) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun x : ℝ ↦ (Ising3D.hfScalar K x).re)
      (deriv (Ising3D.hfScalar K) s).re s := by
  have hn : ‖(s : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hd := (Ising3D.hfScalar_hasDerivAt hK hn).differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd.comp_ofReal

/-- Along the branch, `G(r) = f_y(τ(r)) - r + r Φ̂(r) - ∫_0^r Φ̂` has derivative `0`. -/
theorem chBr_aux_branch_deriv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    (hint : IntervalIntegrable (fun r ↦ Real.log (r / (y ^ 3 * τ r))) volume 0
      (densityEndpoint y))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 (densityEndpoint y)) :
    HasDerivAt (fun v ↦ (Ising3D.hfScalar (Ising3D.p2D_K y) (τ v)).re - v +
      v * Real.log (v / (y ^ 3 * τ v)) - ∫ w in (0 : ℝ)..v, Real.log (w / (y ^ 3 * τ w))) 0 r := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1.le).1
  set K := Ising3D.p2D_K y with hKdef
  obtain ⟨hs, hRs⟩ := hτ r hr
  have ha : 0 < y ^ 3 := by positivity
  have hsabs : |τ r| < 1 := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  have hτd : HasDerivAt τ (deriv τ r) r :=
    (chBr_aux_inverse_analytic hy0 hy1 hτ r hr).differentiableAt.hasDerivAt
  have h1 := (chBr_aux_fR_hasDerivAt hK hsabs).comp r hτd
  have hΦ : HasDerivAt (fun v ↦ Real.log (v / (y ^ 3 * τ v)))
      (r⁻¹ - deriv τ r / τ r) r := by
    have h := ((Real.hasDerivAt_log hr.1.ne').sub_const (Real.log (y ^ 3))).sub
      (hτd.log hs.1.ne')
    refine h.congr_of_eventuallyEq ?_
    have hτc := (chBr_aux_inverse_analytic hy0 hy1 hτ r hr).continuousAt
    filter_upwards [isOpen_Ioo.mem_nhds hr, hτc.eventually (lt_mem_nhds hs.1)] with v hv hτv
    rw [Real.log_div hv.1.ne' (mul_pos ha hτv).ne', Real.log_mul ha.ne' hτv.ne']
    simp only [Pi.sub_apply]
    ring
  have h3 := (hasDerivAt_id r).mul hΦ
  have hmeas := (chBr_aux_phiHat_continuousOn hy0 hy1 hτ).stronglyMeasurableAtFilter isOpen_Ioo
    r hr (μ := volume)
  have h4 := intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (by
      rw [Set.uIcc_of_le hr.1.le, Set.uIcc_of_le (hr.1.trans hr.2).le]
      exact Set.Icc_subset_Icc le_rfl hr.2.le)) hmeas
    ((chBr_aux_phiHat_continuousOn hy0 hy1 hτ).continuousAt (isOpen_Ioo.mem_nhds hr))
  have h := ((h1.sub (hasDerivAt_id r)).add h3).sub h4
  refine h.congr_deriv ?_
  have hu : τ r * (deriv (Ising3D.hfScalar K) (τ r)).re = r := by
    have hmem : ((τ r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have h' := hRs
    rw [chBr_aux_minusDensity_eq hy0 hy1.le hmem, Complex.re_ofReal_mul] at h'
    exact h'
  simp only [id]
  have hτ0 : τ r ≠ 0 := hs.1.ne'
  have hr0 : r ≠ 0 := hr.1.ne'
  field_simp
  linear_combination (deriv τ r) * hu

/-- The branch function `G` vanishes on `(0, r_+)`: it is constant there and tends to `0` at
`0⁺`. -/
theorem chBr_aux_branch_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    (hτ1 : τ (densityEndpoint y) = 1) {r : ℝ} (hr : r ∈ Set.Ioo 0 (densityEndpoint y)) :
    (Ising3D.hfScalar (Ising3D.p2D_K y) (τ r)).re - r + r * Real.log (r / (y ^ 3 * τ r)) -
      ∫ w in (0 : ℝ)..r, Real.log (w / (y ^ 3 * τ w)) = 0 := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1.le).1
  set K := Ising3D.p2D_K y with hKdef
  set rp := densityEndpoint y with hrp
  have hrp0 : 0 < rp := chBr_aux_endpoint_pos hy0 hy1
  set Φ : ℝ → ℝ := fun v ↦ Real.log (v / (y ^ 3 * τ v)) with hΦ
  set H : ℝ → ℝ := fun v ↦ (Ising3D.hfScalar K (τ v)).re - v + v * Φ v -
    ∫ w in (0 : ℝ)..v, Φ w with hH
  have hint := chBr_aux_phiHat_integrable hy0 hy1 hτ hτ1
  obtain ⟨M, hM⟩ := chBr_aux_phiHat_bound hy0 hy1 hτ hτ1
  have hderiv : ∀ v ∈ Set.Ioo 0 rp, HasDerivAt H 0 v := fun v hv ↦
    chBr_aux_branch_deriv hy0 hy1 hτ hint hv
  have hconst : ∀ v ∈ Set.Ioo 0 rp, H v = H r := fun v hv ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by simpa using (hderiv w hw).deriv) hv hr
  have T1 : Tendsto (fun v ↦ (Ising3D.hfScalar K (τ v)).re) (𝓝[>] 0) (𝓝 0) := by
    have h := (chBr_aux_fR_hasDerivAt hK (s := 0) (by simp)).continuousAt.tendsto.comp
      (chBr_aux_inverse_tendsto_zero hy0 hy1 hτ)
    simpa [Function.comp_def, Ising3D.hfScalar_zero hK] using h
  have T2 : Tendsto (fun v : ℝ ↦ v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have T3 : Tendsto (fun v ↦ v * Φ v) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using T2.const_mul M)
    filter_upwards [Ioo_mem_nhdsGT hrp0] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM v ⟨hv.1, hv.2.le⟩) hv.1.le
  have T4 : Tendsto (fun v ↦ ∫ w in (0 : ℝ)..v, Φ w) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using T2.const_mul M)
    filter_upwards [Ioo_mem_nhdsGT hrp0] with v hv
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := Φ) (a := 0) (b := v)
      (C := M) fun x hx ↦ by
        rw [Set.uIoc_of_le hv.1.le] at hx
        rw [Real.norm_eq_abs]
        exact hM x ⟨hx.1, hx.2.trans hv.2.le⟩
    rwa [sub_zero, abs_of_pos hv.1] at h
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    simpa using ((T1.sub T2).add T3).sub T4
  have hlim' : Tendsto H (𝓝[>] 0) (𝓝 (H r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hrp0] with v hv
    exact (hconst v hv).symm
  exact tendsto_nhds_unique hlim' hlim

/-- The pressure identity along the branch: the limit `r ↑ r_+` of `G(r) = 0`. -/
theorem chBr_aux_pressure_identity {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {τ : ℝ → ℝ}
    (hτ : ∀ r ∈ Set.Ioo 0 (densityEndpoint y),
      τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r)
    (hτ1 : τ (densityEndpoint y) = 1) :
    pressure3D y 0 = 3 * couplingOf y + densityEndpoint y +
      (∫ v in (0 : ℝ)..densityEndpoint y, Real.log (v / (y ^ 3 * τ v))) -
      densityEndpoint y * Real.log (densityEndpoint y / y ^ 3) := by
  have hK := (Ising3D.p2D_K_spec hy0 hy1.le).1
  set K := Ising3D.p2D_K y with hKdef
  set rp := densityEndpoint y with hrp
  have hrp0 : 0 < rp := chBr_aux_endpoint_pos hy0 hy1
  have ha : 0 < y ^ 3 := by positivity
  set Φ : ℝ → ℝ := fun v ↦ Real.log (v / (y ^ 3 * τ v)) with hΦ
  have hint := chBr_aux_phiHat_integrable hy0 hy1 hτ hτ1
  obtain ⟨M, hM⟩ := chBr_aux_phiHat_bound hy0 hy1 hτ hτ1
  have hτlim := chBr_aux_inverse_tendsto_one hy0 hy1 hτ
  have S1 : Tendsto (fun v ↦ (Ising3D.hfScalar K (τ v)).re) (𝓝[<] rp)
      (𝓝 (Ising3D.p2D_psi y 0 - 3 * K)) := by
    have hrad := (Ising3D.p2D_field_of_eqOn hy0 hy1.le (F := Ising3D.p2D_f y)
      fun _ _ ↦ rfl).2
    have h := ((Complex.continuous_re.tendsto _).comp hrad).comp hτlim
    simpa [Function.comp_def, Ising3D.p2D_f] using h
  have S2 : Tendsto (fun v : ℝ ↦ v) (𝓝[<] rp) (𝓝 rp) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hτ1' : Tendsto τ (𝓝[<] rp) (𝓝 1) := hτlim.mono_right nhdsWithin_le_nhds
  have S3 : Tendsto (fun v ↦ v * Φ v) (𝓝[<] rp) (𝓝 (rp * Real.log (rp / y ^ 3))) := by
    have h := (S2.div ((tendsto_const_nhds (x := y ^ 3)).mul hτ1') (by positivity)).log
      (by rw [mul_one]; positivity)
    rw [mul_one] at h
    exact S2.mul h
  have S4 : Tendsto (fun v ↦ ∫ w in (0 : ℝ)..v, Φ w) (𝓝[<] rp) (𝓝 (∫ w in (0 : ℝ)..rp, Φ w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun v : ℝ ↦ M * |rp - v|) (𝓝[<] rp) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := rp)).sub S2).abs.const_mul M
      simpa using h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsLT hrp0] with v hv
    have hiv : IntervalIntegrable Φ volume 0 v := hint.mono_set (by
      rw [Set.uIcc_of_le hv.1.le, Set.uIcc_of_le hrp0.le]
      exact Set.Icc_subset_Icc le_rfl hv.2.le)
    rw [norm_norm, intervalIntegral.integral_interval_sub_left hiv hint]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := Φ) (a := rp) (b := v)
      (C := M) fun x hx ↦ by
        rw [Set.uIoc_of_ge hv.2.le] at hx
        rw [Real.norm_eq_abs]
        exact hM x ⟨hv.1.trans hx.1, hx.2⟩
    rwa [abs_sub_comm] at h
  have hlim := ((S1.sub S2).add S3).sub S4
  have hzero : Tendsto (fun v ↦ (Ising3D.hfScalar K (τ v)).re - v + v * Φ v -
      ∫ w in (0 : ℝ)..v, Φ w) (𝓝[<] rp) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hrp0] with v hv
    exact (chBr_aux_branch_zero hy0 hy1 hτ hτ1 hv).symm
  have heq := tendsto_nhds_unique hlim hzero
  rw [chU_aux_psi hy0 hy1.le, chU_aux_K]
  linarith

/-- **C53 (eq:density-endpoint, the zero-field pressure from the physical branch).** Fix
`0 < y < 1`, `a = y³`. On `0 < t < 1` the density `ρ_y(t)` is real and strictly increasing; its
limit `r_+(y)` at `t = 1⁻` is `(1 - m_sp(y))/2` (section 6.7), so `0 < r_+(y) ≤ 1/2`, with
`r_+(y) < 1/2` in the ordered phase. `ρ_y` has a real analytic inverse `τ_y` on `0 < r < r_+`, with
`τ_y(r) → 1` as `r ↑ r_+`. The continuation `Φ̂_y(r) = log(r/(a τ_y(r)))` of (eq:density-inverse)
agrees with `Φ_y` near `r = 0⁺` and has the endpoint value `log(r_+/a)`, and
`ψ_3D(y, 0) = 3K + r_+ + ∫_0^{r_+} Φ̂_y(v) dv - r_+ log(r_+/a)`. -/
theorem density_endpoint (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    (∀ s : ℝ, 0 < s → s < 1 → (minusDensity y s).im = 0) ∧
    StrictMonoOn (fun s : ℝ ↦ (minusDensity y s).re) (Set.Ioo 0 1) ∧
    Tendsto (fun s : ℝ ↦ (minusDensity y s).re) (𝓝[<] 1) (𝓝 (densityEndpoint y)) ∧
    densityEndpoint y = (1 - spontaneousMag y) / 2 ∧
    0 < densityEndpoint y ∧ densityEndpoint y ≤ 1 / 2 ∧
    (0 < spontaneousMag y → densityEndpoint y < 1 / 2) ∧
    ∃ τ : ℝ → ℝ, AnalyticOnNhd ℝ τ (Set.Ioo 0 (densityEndpoint y)) ∧
      (∀ r ∈ Set.Ioo 0 (densityEndpoint y), τ r ∈ Set.Ioo 0 1 ∧ (minusDensity y (τ r)).re = r) ∧
      Tendsto τ (𝓝[<] (densityEndpoint y)) (𝓝 1) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, ((Real.log (r / (y ^ 3 * τ r)) : ℝ) : ℂ) = blockPhi (couplingOf y) r) ∧
      Tendsto (fun r ↦ Real.log (r / (y ^ 3 * τ r))) (𝓝[<] (densityEndpoint y))
        (𝓝 (Real.log (densityEndpoint y / y ^ 3))) ∧
      IntervalIntegrable (fun r ↦ Real.log (r / (y ^ 3 * τ r))) volume 0 (densityEndpoint y) ∧
      pressure3D y 0 = 3 * couplingOf y + densityEndpoint y +
        (∫ v in (0 : ℝ)..densityEndpoint y, Real.log (v / (y ^ 3 * τ v))) -
        densityEndpoint y * Real.log (densityEndpoint y / y ^ 3) := by
  obtain ⟨τ, hτ, hτ1⟩ := chBr_aux_inverse_exists hy0 hy1
  have hep := chBr_aux_endpoint_eq hy0 hy1.le
  have hpos := chBr_aux_endpoint_pos hy0 hy1
  have hmsp : 0 ≤ spontaneousMag y := by
    rw [chA_aux_spontaneousMag y hy0 hy1.le]
    exact Ising3D.spontaneousMagnetization_nonneg _
  have hτ1' : Tendsto τ (𝓝[<] (densityEndpoint y)) (𝓝 1) :=
    (chBr_aux_inverse_tendsto_one hy0 hy1 hτ).mono_right nhdsWithin_le_nhds
  have hΦ : Tendsto (fun r ↦ Real.log (r / (y ^ 3 * τ r))) (𝓝[<] (densityEndpoint y))
      (𝓝 (Real.log (densityEndpoint y / y ^ 3))) := by
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds).div
      ((tendsto_const_nhds (x := y ^ 3)).mul hτ1') (by positivity)).log
      (by rw [mul_one]; positivity)
    rw [mul_one] at h
    exact h
  refine ⟨fun s hs0 hs1 ↦ ?_, chBr_aux_strictMonoOn hy0 hy1, ?_, hep, hpos, ?_, fun hm ↦ ?_, τ,
    chBr_aux_inverse_analytic hy0 hy1 hτ, hτ, hτ1', chBr_aux_phiHat_eq hy0 hy1 hτ, hΦ,
    chBr_aux_phiHat_integrable hy0 hy1 hτ hτ1, chBr_aux_pressure_identity hy0 hy1 hτ hτ1⟩
  · rw [chBr_aux_minusDensity_real hy0 hy1.le (abs_lt.2 ⟨by linarith, hs1⟩), Complex.ofReal_im]
  · rw [hep]
    exact chBr_aux_R_tendsto_one hy0 hy1.le
  · rw [hep]
    linarith
  · rw [hep]
    linarith

end IsingGalois
