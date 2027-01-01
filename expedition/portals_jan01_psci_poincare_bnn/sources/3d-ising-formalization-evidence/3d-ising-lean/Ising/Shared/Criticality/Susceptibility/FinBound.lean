import Ising.Shared.Analyticity.Pressure.FieldZeroFree

/-!
# The finite-volume susceptibility at complex coupling: holomorphy and a uniform bound

For a finite region `Λ` and a complex coupling `K`,

  `suscFin Λ K = Σ_S (Σ_{x ∈ Λ} σ_x)² e^{K · bondSum S} / (|Λ| · Z_Λ(K, 0))`

is the finite-volume susceptibility per site (free boundary, zero field). At a real coupling it
is `|Λ|⁻¹ Σ_{x, y ∈ Λ} ⟨σ_x σ_y⟩_Λ` (`suscFin_ofReal`).

If the partition function `Z_Λ(β₀ + z, w)` has no zero in the polydisc `‖z‖, ‖w‖ < ε`, then
`z ↦ suscFin Λ (β₀ + z)` is holomorphic on `‖z‖ < ε` (`suscFin_differentiableOn`) and

  `‖suscFin Λ (β₀ + z)‖ ≤ 136 / ε`   for `‖z‖ < ε / 2`   (`suscFin_norm_le`),

uniformly in `Λ` (with at most three bonds per site). Proof: for fixed `z`,
`f(w) = Z_Λ(β₀ + z, w) / Z_Λ(β₀ + z, 0)` is zero-free on `‖w‖ < ε`, `f(0) = 1`, `f'(0) = 0` (spin
flip) and `f''(0) = |Λ| · suscFin Λ (β₀ + z)`. Its holomorphic logarithm has real part at most
`(17/2) ε |Λ|` (trivial upper bound on the numerator, lower bound on the denominator from the
bounded logarithm of `Z_Λ(β₀ + z, 0) / Z_Λ(β₀, 0)`), so Borel–Carathéodory and Cauchy's estimate
bound its second derivative at `0`, which is `f''(0) - f'(0)²` (`suscLog_norm_deriv_two_le`).
-/

open Filter Topology

namespace Ising3D

/-! ### The second derivative of a logarithm -/

/-- **Second logarithmic derivative from a bound.** Let `f` be holomorphic and zero-free on the
disc `|w| < ε`, with `f 0 = 1` and `‖f‖ ≤ e^A` there. Then the second derivative at `0` of its
logarithm, `f''(0) - f'(0)²`, is at most `16 A / ε²` in norm (holomorphic logarithm,
Borel–Carathéodory on the half disc, Cauchy's estimate). -/
theorem suscLog_norm_deriv_two_le {f : ℂ → ℂ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ε))
    (hf0 : ∀ w ∈ Metric.ball (0 : ℂ) ε, f w ≠ 0) (h1 : f 0 = 1)
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖f w‖ ≤ Real.exp A) :
    ‖deriv (deriv f) 0 - deriv f 0 ^ 2‖ ≤ 16 * A / ε ^ 2 := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε) := Metric.isOpen_ball
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ε := Metric.mem_ball_self hε
  obtain ⟨F, hFd, hF0, hFexp⟩ := ottLimit_exists_holomorphic_log hε hf hf0 h1
  have hre : ∀ w ∈ Metric.ball (0 : ℂ) ε, (F w).re ≤ A := by
    intro w hw
    have h := hbd w hw
    rw [← hFexp w hw, Complex.norm_exp] at h
    exact Real.exp_le_exp.1 h
  have hFb := ottLimit_norm_le_of_re_le hε hA hFd hF0 hre
  have hsub : Metric.ball (0 : ℂ) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (by linarith)
  have hC := ottLimit_norm_taylorCoeff_mul_pow_le (half_pos hε) (hFd.mono hsub) hFb 2
  -- `F' = f' / f` on the disc
  have hdF : ∀ w ∈ Metric.ball (0 : ℂ) ε, deriv F w = deriv f w / f w := by
    intro w hw
    have hFw : HasDerivAt F (deriv F w) w :=
      (hFd.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    have hfw : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    have hexp : HasDerivAt (fun u ↦ Complex.exp (F u)) (Complex.exp (F w) * deriv F w) w :=
      hFw.cexp
    have heq : f =ᶠ[𝓝 w] fun u ↦ Complex.exp (F u) := by
      filter_upwards [hopen.mem_nhds hw] with u hu using (hFexp u hu).symm
    have h2 := (hexp.congr_of_eventuallyEq heq).unique hfw
    rw [hFexp w hw] at h2
    rw [← h2, mul_div_cancel_left₀ _ (hf0 w hw)]
  have hev : deriv F =ᶠ[𝓝 0] fun w ↦ deriv f w / f w := by
    filter_upwards [hopen.mem_nhds h0mem] with w hw using hdF w hw
  have hd2 : deriv (deriv F) 0 = deriv (deriv f) 0 - deriv f 0 ^ 2 := by
    rw [hev.deriv_eq]
    have hf' : HasDerivAt f (deriv f 0) 0 :=
      (hf.differentiableAt (hopen.mem_nhds h0mem)).hasDerivAt
    have hf'' : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
      ((hf.deriv hopen).differentiableAt (hopen.mem_nhds h0mem)).hasDerivAt
    have h := (hf''.fun_div hf' (by rw [h1]; exact one_ne_zero)).deriv
    rw [h, h1]
    ring
  have hT : ottLimitTaylorCoeff F 2 = 2⁻¹ * deriv (deriv F) 0 := by
    rw [ottLimitTaylorCoeff, iteratedDeriv_succ, iteratedDeriv_one]
    norm_num
  rw [← hd2]
  rw [hT, norm_mul, norm_inv, Complex.norm_ofNat] at hC
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  rw [le_div_iff₀ hε2]
  nlinarith

/-! ### The moment sums of the magnetisation -/

/-- The moment sum `Σ_S (mag S)^k exp (K · bondSum S + w · mag S)`: the `k`-th derivative in the
field `w` of the partition function `Z_Λ(K, w)`. -/
noncomputable def suscMoment (Λ : Finset Site) (k : ℕ) (K w : ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset, (ottField_totalMag Λ S : ℂ) ^ k *
    Complex.exp (K * (ottLimitBondSum Λ S : ℂ) + w * (ottField_totalMag Λ S : ℂ))

/-- The zeroth moment sum is the partition function. -/
theorem suscMoment_zero (Λ : Finset Site) (K w : ℂ) :
    suscMoment Λ 0 K w = ottLimitPartitionFn Λ (fun _ ↦ K) w := by
  rw [ottField_partitionFn_iso]
  simp [suscMoment]

/-- The derivative in the field of a moment sum is the next moment sum. -/
theorem suscMoment_hasDerivAt (Λ : Finset Site) (k : ℕ) (K w : ℂ) :
    HasDerivAt (fun u ↦ suscMoment Λ k K u) (suscMoment Λ (k + 1) K w) w := by
  unfold suscMoment
  refine HasDerivAt.fun_sum fun S _ ↦ ?_
  have h : HasDerivAt (fun u : ℂ ↦ K * (ottLimitBondSum Λ S : ℂ) +
      u * (ottField_totalMag Λ S : ℂ)) (ottField_totalMag Λ S : ℂ) w := by
    simpa using ((hasDerivAt_id w).mul_const (ottField_totalMag Λ S : ℂ)).const_add
      (K * (ottLimitBondSum Λ S : ℂ))
  convert (h.cexp).const_mul ((ottField_totalMag Λ S : ℂ) ^ k) using 1
  ring

/-- The moment sums are entire functions of the coupling. -/
theorem suscMoment_differentiable (Λ : Finset Site) (k : ℕ) (K w : ℂ) :
    Differentiable ℂ fun z : ℂ ↦ suscMoment Λ k (K + z) w := by
  unfold suscMoment
  fun_prop

/-- Flipping all the spins of `Λ` negates the spin at every site of `Λ`. -/
theorem suscMoment_spin_sdiff (Λ S : Finset Site) {x : Site} (hx : x ∈ Λ) :
    spin (Λ \ S) x = -spin S x := by
  by_cases hS : x ∈ S <;> simp [spin, hS, hx]

/-- The global spin flip negates the magnetisation. -/
theorem suscMoment_totalMag_sdiff (Λ S : Finset Site) :
    ottField_totalMag Λ (Λ \ S) = -ottField_totalMag Λ S := by
  unfold ottField_totalMag
  rw [Finset.sum_congr rfl fun x hx ↦ suscMoment_spin_sdiff Λ S hx, Finset.sum_neg_distrib]

/-- The global spin flip keeps the bond sum. -/
theorem suscMoment_bondSum_sdiff (Λ S : Finset Site) :
    ottLimitBondSum Λ (Λ \ S) = ottLimitBondSum Λ S := by
  unfold ottLimitBondSum
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [mem_bonds_iff] at hb
  rw [suscMoment_spin_sdiff Λ S hb.1, suscMoment_spin_sdiff Λ S hb.2]
  ring

/-- **Spin-flip symmetry.** At zero field the first moment sum vanishes, for every complex
coupling. -/
theorem suscMoment_one_zero (Λ : Finset Site) (K : ℂ) : suscMoment Λ 1 K 0 = 0 := by
  have key : suscMoment Λ 1 K 0 = -suscMoment Λ 1 K 0 := by
    unfold suscMoment
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S _
      simp
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro S _
      rw [suscMoment_totalMag_sdiff, suscMoment_bondSum_sdiff]
      push_cast
      simp
  linear_combination key / 2

/-! ### The trivial bound on the partition function in a field -/

/-- The trivial bound `|Z_Λ(β₀ + z, w)| ≤ exp (|z| · #bonds + |w| · |Λ|) · Z_Λ(β₀, 0)`. -/
theorem suscPartitionFn_norm_le (Λ : Finset Site) (β₀ : ℝ) (z w : ℂ) :
    ‖ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) w‖ ≤
      Real.exp (‖z‖ * (bonds Λ).card + ‖w‖ * Λ.card) * partitionFn Λ (fun _ ↦ β₀) 0 := by
  rw [ottField_partitionFn_iso, ottLimit_partitionFn_iso, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  have hre : (((β₀ : ℂ) + z) * (ottLimitBondSum Λ S : ℂ) +
      w * (ottField_totalMag Λ S : ℂ)).re =
      (β₀ + z.re) * ottLimitBondSum Λ S + w.re * ottField_totalMag Λ S := by
    rw [Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.add_re,
      Complex.ofReal_re]
  have h1 : z.re * ottLimitBondSum Λ S ≤ ‖z‖ * (bonds Λ).card :=
    calc z.re * ottLimitBondSum Λ S ≤ |z.re * ottLimitBondSum Λ S| := le_abs_self _
      _ = |z.re| * |ottLimitBondSum Λ S| := abs_mul _ _
      _ ≤ ‖z‖ * (bonds Λ).card :=
        mul_le_mul (Complex.abs_re_le_norm z) (ottLimit_abs_bondSum_le Λ S) (abs_nonneg _)
          (norm_nonneg _)
  have h2 : w.re * ottField_totalMag Λ S ≤ ‖w‖ * Λ.card :=
    calc w.re * ottField_totalMag Λ S ≤ |w.re * ottField_totalMag Λ S| := le_abs_self _
      _ = |w.re| * |ottField_totalMag Λ S| := abs_mul _ _
      _ ≤ ‖w‖ * Λ.card :=
        mul_le_mul (Complex.abs_re_le_norm w) (ottField_abs_totalMag_le Λ S) (abs_nonneg _)
          (norm_nonneg _)
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, hre]
  linarith

/-! ### The finite-volume susceptibility -/

/-- The finite-volume susceptibility per site at the complex coupling `K` (free boundary, zero
field): `Σ_S (Σ_{x ∈ Λ} σ_x)² e^{K · bondSum S} / (|Λ| · Z_Λ(K, 0))`. -/
noncomputable def suscFin (Λ : Finset Site) (K : ℂ) : ℂ :=
  suscMoment Λ 2 K 0 / ((Λ.card : ℂ) * ottLimitPartitionFn Λ (fun _ ↦ K) 0)

/-- The finite-volume susceptibility per site at a real coupling:
`|Λ|⁻¹ Σ_{x, y ∈ Λ} ⟨σ_x σ_y⟩_Λ`. -/
noncomputable def suscFinReal (Λ : Finset Site) (β : ℝ) : ℝ :=
  (∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y)) / Λ.card

/-- At a real coupling the complex finite-volume susceptibility is the real one. -/
theorem suscFin_ofReal (Λ : Finset Site) (β : ℝ) :
    suscFin Λ (β : ℂ) = (suscFinReal Λ β : ℂ) := by
  have hZ : ottLimitPartitionFn Λ (fun _ ↦ (β : ℂ)) 0 = (partitionFn Λ (fun _ ↦ β) 0 : ℂ) := by
    have := ottLimitPartitionFn_iso_ofReal Λ β 0
    simpa only [Complex.ofReal_zero, add_zero] using this
  have hM : suscMoment Λ 2 (β : ℂ) 0 =
      ((∑ S ∈ Λ.powerset, ottField_totalMag Λ S ^ 2 * boltzmann Λ (fun _ ↦ β) 0 S : ℝ) : ℂ) := by
    unfold suscMoment
    push_cast
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [ottExp_boltzmann_iso, Complex.ofReal_exp]
    push_cast
    rw [zero_mul, add_zero]
  have hG : ∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) =
      (∑ S ∈ Λ.powerset, ottField_totalMag Λ S ^ 2 * boltzmann Λ (fun _ ↦ β) 0 S) /
        partitionFn Λ (fun _ ↦ β) 0 := by
    have hsq : ∀ S : Finset Site, ottField_totalMag Λ S ^ 2 * boltzmann Λ (fun _ ↦ β) 0 S =
        ∑ x ∈ Λ, ∑ y ∈ Λ, spin S x * spin S y * boltzmann Λ (fun _ ↦ β) 0 S := by
      intro S
      unfold ottField_totalMag
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul _ _ _
    simp only [gibbs]
    rw [Finset.sum_congr rfl fun S (_ : S ∈ Λ.powerset) ↦ hsq S]
    calc ∑ x ∈ Λ, ∑ y ∈ Λ, (∑ S ∈ Λ.powerset,
          spin S x * spin S y * boltzmann Λ (fun _ ↦ β) 0 S) / partitionFn Λ (fun _ ↦ β) 0
        = (∑ x ∈ Λ, ∑ y ∈ Λ, ∑ S ∈ Λ.powerset,
          spin S x * spin S y * boltzmann Λ (fun _ ↦ β) 0 S) / partitionFn Λ (fun _ ↦ β) 0 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_div _ _ _).symm
      _ = (∑ x ∈ Λ, ∑ S ∈ Λ.powerset, ∑ y ∈ Λ,
          spin S x * spin S y * boltzmann Λ (fun _ ↦ β) 0 S) / partitionFn Λ (fun _ ↦ β) 0 := by
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = (∑ S ∈ Λ.powerset, ∑ x ∈ Λ, ∑ y ∈ Λ,
          spin S x * spin S y * boltzmann Λ (fun _ ↦ β) 0 S) / partitionFn Λ (fun _ ↦ β) 0 := by
          congr 1
          exact Finset.sum_comm
  rw [suscFin, suscFinReal, hZ, hM, hG]
  push_cast
  rw [div_div, mul_comm ((partitionFn Λ (fun _ ↦ β) 0 : ℝ) : ℂ)]

/-- The finite-volume susceptibility is holomorphic in the coupling on a disc where the
zero-field partition function does not vanish. -/
theorem suscFin_differentiableOn {Λ : Finset Site} (hΛ : Λ.Nonempty) {β₀ ε : ℝ}
    (hzero : ∀ z : ℂ, ‖z‖ < ε → ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ suscFin Λ ((β₀ : ℂ) + z)) (Metric.ball 0 ε) := by
  have hcard : (Λ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.card_pos.ne'
  have h1 : Differentiable ℂ fun z : ℂ ↦ suscMoment Λ 2 ((β₀ : ℂ) + z) 0 :=
    suscMoment_differentiable Λ 2 _ 0
  have h2 : Differentiable ℂ fun z : ℂ ↦
      (Λ.card : ℂ) * ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0 :=
    (ottLimitPartitionFn_differentiable Λ (β₀ : ℂ)).const_mul _
  intro z hz
  unfold suscFin
  exact ((h1 z).fun_div (h2 z)
    (mul_ne_zero hcard (hzero z (by simpa using hz)))).differentiableWithinAt

/-- **Uniform bound on the finite-volume susceptibility at complex coupling.** Let `Λ` be a
nonempty region with at most three bonds per site. If `Z_Λ(β₀ + z, w) ≠ 0` on the polydisc
`‖z‖, ‖w‖ < ε`, then `‖suscFin Λ (β₀ + z)‖ ≤ 136 / ε` for `‖z‖ < ε / 2`. -/
theorem suscFin_norm_le {Λ : Finset Site} (hΛ : Λ.Nonempty)
    (hb : (bonds Λ).card ≤ 3 * Λ.card) {β₀ ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ z w : ℂ, ‖z‖ < ε → ‖w‖ < ε →
      ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) w ≠ 0)
    {z : ℂ} (hz : ‖z‖ < ε / 2) : ‖suscFin Λ ((β₀ : ℂ) + z)‖ ≤ 136 / ε := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Λ.card := ⟨_, rfl⟩
  have hV0 : 0 < V := by
    rw [hV]
    exact Nat.cast_pos.2 hΛ.card_pos
  have hbR : ((bonds Λ).card : ℝ) ≤ 3 * V := by
    rw [hV]
    exact_mod_cast hb
  have hZ0 : 0 < partitionFn Λ (fun _ ↦ β₀) 0 := partitionFn_pos _ _ _
  have hzε : ‖z‖ < ε := by linarith
  obtain ⟨Zz, hZz⟩ : ∃ Zz : ℂ, Zz = ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0 := ⟨_, rfl⟩
  have hZz0 : Zz ≠ 0 := by
    rw [hZz]
    exact hzero z 0 hzε (by simpa using hε)
  -- lower bound on the denominator
  have hlow : Real.exp (-(6 * ε * V)) * partitionFn Λ (fun _ ↦ β₀) 0 ≤ ‖Zz‖ := by
    obtain ⟨G, -, -, hGexp, hGb⟩ := ottLimit_exists_log_of_zeroFree Λ (β₀ := β₀)
      (B := 3 * ε * V) hε (by positivity) (by nlinarith)
      (fun u hu ↦ hzero u 0 (by simpa using hu) (by simpa using hε))
    have hzb : z ∈ Metric.ball (0 : ℂ) (ε / 2) := by simpa using hz
    have hzb' : z ∈ Metric.ball (0 : ℂ) ε := by simpa using hzε
    have h0 : ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ)) 0 =
        (partitionFn Λ (fun _ ↦ β₀) 0 : ℂ) := by
      have := ottLimitPartitionFn_iso_ofReal Λ β₀ 0
      simpa only [Complex.ofReal_zero, add_zero] using this
    have h1 := hGexp z hzb'
    rw [h0, ← hZz] at h1
    have h2 : Real.exp (G z).re = ‖Zz‖ / partitionFn Λ (fun _ ↦ β₀) 0 := by
      rw [← Complex.norm_exp, h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ0.le]
    have h3 : -(2 * (3 * ε * V)) ≤ (G z).re := by
      have h := (Complex.abs_re_le_norm (G z)).trans (hGb z hzb)
      linarith [neg_abs_le (G z).re]
    have h4 : Real.exp (-(6 * ε * V)) ≤ ‖Zz‖ / partitionFn Λ (fun _ ↦ β₀) 0 := by
      rw [← h2]
      exact Real.exp_le_exp.2 (by linarith)
    rwa [le_div_iff₀ hZ0] at h4
  -- the normalised partition function in the field
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w ↦ suscMoment Λ 0 ((β₀ : ℂ) + z) w / Zz := ⟨_, rfl⟩
  have hd1 : ∀ w, HasDerivAt f (suscMoment Λ 1 ((β₀ : ℂ) + z) w / Zz) w := fun w ↦ by
    rw [hf]
    exact (suscMoment_hasDerivAt Λ 0 ((β₀ : ℂ) + z) w).div_const Zz
  have hderiv : deriv f = fun w ↦ suscMoment Λ 1 ((β₀ : ℂ) + z) w / Zz :=
    funext fun w ↦ (hd1 w).deriv
  have hderiv0 : deriv f 0 = 0 := by
    rw [hderiv]
    simp only [suscMoment_one_zero, zero_div]
  have hderiv2 : deriv (deriv f) 0 = suscMoment Λ 2 ((β₀ : ℂ) + z) 0 / Zz := by
    rw [hderiv]
    exact ((suscMoment_hasDerivAt Λ 1 ((β₀ : ℂ) + z) 0).div_const Zz).deriv
  have hf1 : f 0 = 1 := by
    rw [hf]
    simp only [suscMoment_zero, ← hZz]
    exact div_self hZz0
  have hfne : ∀ w ∈ Metric.ball (0 : ℂ) ε, f w ≠ 0 := by
    intro w hw
    rw [hf]
    simp only [suscMoment_zero]
    exact div_ne_zero (hzero z w hzε (by simpa using hw)) hZz0
  have hA : (0 : ℝ) < 17 / 2 * ε * V := by positivity
  have hfb : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖f w‖ ≤ Real.exp (17 / 2 * ε * V) := by
    intro w hw
    have hw' : ‖w‖ < ε := by simpa using hw
    have hnum := suscPartitionFn_norm_le Λ β₀ z w
    have hexp : ‖z‖ * (bonds Λ).card + ‖w‖ * Λ.card ≤ 5 / 2 * ε * V := by
      rw [← hV]
      have h1 : ‖z‖ * (bonds Λ).card ≤ ε / 2 * (3 * V) :=
        mul_le_mul hz.le hbR (Nat.cast_nonneg _) (by positivity)
      have h2 : ‖w‖ * V ≤ ε * V := mul_le_mul_of_nonneg_right hw'.le hV0.le
      linarith
    have hZzpos : 0 < ‖Zz‖ := norm_pos_iff.2 hZz0
    rw [hf]
    simp only [suscMoment_zero]
    rw [norm_div, div_le_iff₀ hZzpos]
    calc ‖ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) w‖
        ≤ Real.exp (‖z‖ * (bonds Λ).card + ‖w‖ * Λ.card) * partitionFn Λ (fun _ ↦ β₀) 0 :=
          hnum
      _ ≤ Real.exp (5 / 2 * ε * V) * partitionFn Λ (fun _ ↦ β₀) 0 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) hZ0.le
      _ = Real.exp (17 / 2 * ε * V) *
            (Real.exp (-(6 * ε * V)) * partitionFn Λ (fun _ ↦ β₀) 0) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (17 / 2 * ε * V) * ‖Zz‖ :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 ε) := fun w _ ↦
    (hd1 w).differentiableAt.differentiableWithinAt
  have hmain := suscLog_norm_deriv_two_le hε hA hfd hfne hf1 hfb
  rw [hderiv0, hderiv2, zero_pow two_ne_zero, sub_zero] at hmain
  have hVc : ((Λ.card : ℂ)) = ((V : ℝ) : ℂ) := by
    rw [hV]
    simp
  have hsplit : suscFin Λ ((β₀ : ℂ) + z) =
      suscMoment Λ 2 ((β₀ : ℂ) + z) 0 / Zz / ((V : ℝ) : ℂ) := by
    rw [suscFin, hVc, ← hZz, div_div, mul_comm]
  rw [hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg hV0.le, div_le_iff₀ hV0]
  refine hmain.trans (le_of_eq ?_)
  field_simp
  ring

end Ising3D
