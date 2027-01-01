import Ising.Shared.LowTemperature.Analysis.Definitions

/-!
# The low-temperature obstruction, analytic endpoint: convergent double power series

`lowTA_DSOn φ G r` says that the function `G` of two complex variables is the absolutely
convergent sum `Σ_e [q^{e₀} u^{e₁}] φ · q^{e₀} u^{e₁}` of the formal series `φ ∈ ℂ⟦q, u⟧` at every
point of the open polydisc of radius `r`. Such sums

* are holomorphic: grouping the terms by total degree gives a power series expansion
  `HasFPowerSeriesOnBall` at the origin on the polydisc (`lowTA_DSOn_hasFPowerSeriesOnBall`,
  `lowTA_DSOn_analyticOnNhd`);
* determine their coefficients (`lowTA_DSOn_unique`, for `r > 0`): the homogeneous parts of a
  power series of the zero function vanish, and a homogeneous polynomial in two variables
  vanishing identically has zero coefficients;
* are compatible with sums, products and polynomials (`lowTA_DSOn_add`, `lowTA_DSOn_mul`,
  `lowTA_DSOn_coe`), with the Euler derivative `δ = u ∂/∂u` and with `∂/∂u` taken termwise
  (`lowTA_DSOn_deltaU`, `lowTA_DSOn_derivU`): this is the agreement of analytic and formal
  differentiation used by `LT-ANALYTIC-ODE-BRIDGE`.
-/

open Filter Topology

namespace Ising3D

/-- `G` is the absolutely convergent sum of the double power series `φ` on the open polydisc of
radius `r`. -/
def lowTA_DSOn (φ : MvPowerSeries (Fin 2) ℂ) (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ x ∈ lowTA_polydisc r,
    Summable (fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖) ∧
      HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1) (G x)

/-! ### Elementary bounds -/

/-- The norm of a monomial term. -/
theorem lowTA_norm_term (c : ℂ) (x : ℂ × ℂ) (e : Fin 2 →₀ ℕ) :
    ‖c * x.1 ^ e 0 * x.2 ^ e 1‖ = ‖c‖ * ‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1 := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow]

/-- At a real point with nonnegative coordinates in the polydisc, the majorant series converges. -/
theorem lowTA_DSOn_summable_real {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h1r : s₁ < r)
    (h2r : s₂ < r) :
    Summable fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e φ‖ * s₁ ^ e 0 * s₂ ^ e 1 := by
  have hx : ((s₁ : ℂ), (s₂ : ℂ)) ∈ lowTA_polydisc r := by
    refine ⟨?_, ?_⟩
    · simpa [Complex.norm_real, abs_of_nonneg h1] using h1r
    · simpa [Complex.norm_real, abs_of_nonneg h2] using h2r
  refine (hφ _ hx).1.congr fun e ↦ ?_
  rw [lowTA_norm_term]
  simp [Complex.norm_real, abs_of_nonneg h1, abs_of_nonneg h2]

/-- Domination of a term by the term at a larger real point. -/
theorem lowTA_norm_term_le (c : ℂ) {x : ℂ × ℂ} {s₁ s₂ : ℝ} (h1 : ‖x.1‖ ≤ s₁) (h2 : ‖x.2‖ ≤ s₂)
    (e : Fin 2 →₀ ℕ) : ‖c * x.1 ^ e 0 * x.2 ^ e 1‖ ≤ ‖c‖ * s₁ ^ e 0 * s₂ ^ e 1 := by
  have hs₁ : 0 ≤ s₁ := (norm_nonneg _).trans h1
  rw [lowTA_norm_term]
  gcongr

/-- `n ρⁿ ≤ 1/(1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem lowTA_nat_mul_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    (n : ℝ) * ρ ^ n ≤ 1 / (1 - ρ) := by
  have hgeom : ∑ k ∈ Finset.range n, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ ↦ pow_nonneg h0 _
  calc (n : ℝ) * ρ ^ n = ∑ _k ∈ Finset.range n, ρ ^ n := by simp
    _ ≤ ∑ k ∈ Finset.range n, ρ ^ k := Finset.sum_le_sum fun k hk ↦
        pow_le_pow_of_le_one h0 h1.le (Finset.mem_range.1 hk).le
    _ ≤ 1 / (1 - ρ) := hgeom

/-! ### The power series expansion at the origin -/

/-- The multilinear monomial `(v₁, …, vₙ) ↦ ∏_{i < a} (vᵢ).1 · ∏_{i ≥ a} (vᵢ).2`. -/
noncomputable def lowTA_monoML (n a : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    fun i ↦ if (i : ℕ) < a then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

/-- Values of the multilinear monomial. -/
theorem lowTA_monoML_apply (n a : ℕ) (v : Fin n → ℂ × ℂ) :
    lowTA_monoML n a v = ∏ i : Fin n, if (i : ℕ) < a then (v i).1 else (v i).2 := by
  simp only [lowTA_monoML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

/-- On the diagonal the multilinear monomial is `q^a u^{n - a}`. -/
theorem lowTA_monoML_diag (n a : ℕ) (y : ℂ × ℂ) (ha : a ≤ n) :
    lowTA_monoML n a (fun _ ↦ y) = y.1 ^ a * y.2 ^ (n - a) := by
  rw [lowTA_monoML_apply, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < a).card = a := by
    simp [Fin.card_filter_val_lt, ha]
  have h2 : (Finset.univ.filter fun i : Fin n ↦ ¬(i : ℕ) < a).card = n - a := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ (i : ℕ) < a)
    rw [h1, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2]

/-- The multilinear monomial has norm at most `1`. -/
theorem lowTA_norm_monoML_le (n a : ℕ) : ‖lowTA_monoML n a‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [lowTA_monoML_apply, norm_prod, one_mul]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  split_ifs
  · exact norm_fst_le _
  · exact norm_snd_le _

/-- The formal multilinear series of a double power series: its degree-`n` part is
`Σ_{a + b = n} [q^a u^b] φ · q^a u^b`. -/
noncomputable def lowTA_fms (φ : MvPowerSeries (Fin 2) ℂ) :
    FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun n ↦ ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
    MvPowerSeries.coeff e φ • lowTA_monoML n (e 0)

/-- The degree-`n` part on the diagonal. -/
theorem lowTA_fms_diag (φ : MvPowerSeries (Fin 2) ℂ) (n : ℕ) (y : ℂ × ℂ) :
    lowTA_fms φ n (fun _ ↦ y) = ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
      MvPowerSeries.coeff e φ * y.1 ^ e 0 * y.2 ^ e 1 := by
  simp only [lowTA_fms]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h : e 0 + e 1 = n := by
    rw [Finset.mem_finsuppAntidiag] at he
    simpa [Fin.sum_univ_two] using he.1
  rw [smul_apply, smul_eq_mul, lowTA_monoML_diag _ _ _ (by omega),
    show n - e 0 = e 1 by omega, mul_assoc]

/-- The norm of the degree-`n` part. -/
theorem lowTA_norm_fms_le (φ : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    ‖lowTA_fms φ n‖ ≤ ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
      ‖MvPowerSeries.coeff e φ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (lowTA_norm_monoML_le _ _)

/-- The fibre of the total degree over `n` is the antidiagonal. -/
theorem lowTA_degree_fiber (n : ℕ) :
    Finsupp.degree ⁻¹' {n} =
      (((Finset.univ : Finset (Fin 2)).finsuppAntidiag n : Finset (Fin 2 →₀ ℕ)) :
        Set (Fin 2 →₀ ℕ)) := by
  ext e
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

/-- **Power series expansion.** A convergent double power series has the power series expansion
`lowTA_fms φ` at the origin on the polydisc. -/
theorem lowTA_DSOn_hasFPowerSeriesOnBall {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hφ : lowTA_DSOn φ G r) :
    HasFPowerSeriesOnBall G (lowTA_fms φ) 0 (ENNReal.ofReal r) where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs' : (s : ℝ) < r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hs
      exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hs
    have hsum := lowTA_DSOn_summable_real hφ s.2 s.2 hs' hs'
    refine (lowTA_fms φ).le_radius_of_bound
      (∑' e, ‖MvPowerSeries.coeff e φ‖ * (s : ℝ) ^ e 0 * (s : ℝ) ^ e 1) fun n ↦ ?_
    calc ‖lowTA_fms φ n‖ * (s : ℝ) ^ n
        ≤ (∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
            ‖MvPowerSeries.coeff e φ‖) * (s : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (lowTA_norm_fms_le φ n) (pow_nonneg s.2 _)
      _ = ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
            ‖MvPowerSeries.coeff e φ‖ * (s : ℝ) ^ e 0 * (s : ℝ) ^ e 1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have h : e 0 + e 1 = n := by
            rw [Finset.mem_finsuppAntidiag] at he
            simpa [Fin.sum_univ_two] using he.1
          rw [← h, pow_add, mul_assoc]
      _ ≤ _ := hsum.sum_le_tsum _ fun _ _ ↦ by positivity
  r_pos := ENNReal.ofReal_pos.2 hr
  hasSum := by
    intro y hy
    rw [Metric.eball_ofReal, mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hy
    obtain ⟨hs, hG⟩ := hφ y hy
    rw [zero_add]
    set f : (Fin 2 →₀ ℕ) → ℂ := fun e ↦ MvPowerSeries.coeff e φ * y.1 ^ e 0 * y.2 ^ e 1
      with hf
    have hreg := hs.of_norm.hasSum.tsum_fiberwise Finsupp.degree
    rw [hG.tsum_eq] at hreg
    refine hreg.congr_fun fun n ↦ ?_
    rw [tsum_congr_set_coe f (lowTA_degree_fiber n), Finset.tsum_subtype', lowTA_fms_diag]

/-- **Holomorphy.** The sum of a convergent double power series is analytic on the polydisc. -/
theorem lowTA_DSOn_analyticOnNhd {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) : AnalyticOnNhd ℂ G (lowTA_polydisc r) := by
  intro x hx
  have hr : 0 < r := (norm_nonneg _).trans_lt hx.1
  refine (lowTA_DSOn_hasFPowerSeriesOnBall hr hφ).analyticAt_of_mem ?_
  rw [Metric.eball_ofReal, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  exact hx

/-- **Uniqueness of the coefficients** of a convergent double power series. -/
theorem lowTA_DSOn_unique {φ ψ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : lowTA_DSOn φ G r) (hψ : lowTA_DSOn ψ G r) : φ = ψ := by
  have h0 := (lowTA_DSOn_hasFPowerSeriesOnBall hr hφ).hasFPowerSeriesAt.sub
    (lowTA_DSOn_hasFPowerSeriesOnBall hr hψ).hasFPowerSeriesAt
  rw [sub_self] at h0
  have hz := h0.apply_eq_zero
  ext e
  set n := e 0 + e 1 with hn
  set S := (Finset.univ : Finset (Fin 2)).finsuppAntidiag n
  have hpoly : ∀ t : ℂ, ∑ e' ∈ S,
      (MvPowerSeries.coeff e' φ - MvPowerSeries.coeff e' ψ) * t ^ e' 0 = 0 := by
    intro t
    have h := hz n (t, 1)
    rw [FormalMultilinearSeries.sub_apply, sub_apply, lowTA_fms_diag,
      lowTA_fms_diag, ← Finset.sum_sub_distrib] at h
    simpa [sub_mul] using h
  set Q : Polynomial ℂ := ∑ e' ∈ S,
    Polynomial.C (MvPowerSeries.coeff e' φ - MvPowerSeries.coeff e' ψ) * Polynomial.X ^ e' 0
  have hQ : Q = 0 := Polynomial.funext fun t ↦ by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    exact hpoly t
  have hc := congrArg (fun P : Polynomial ℂ ↦ P.coeff (e 0)) hQ
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  have he : e ∈ S := by
    rw [Finset.mem_finsuppAntidiag]
    simp [Fin.sum_univ_two, hn]
  rw [Finset.sum_eq_single e (fun e' he' hne ↦ ?_) (fun h ↦ absurd he h)] at hc
  · simp only [↓reduceIte] at hc
    exact sub_eq_zero.1 hc
  · have h1 : e' 0 + e' 1 = n := by
      rw [Finset.mem_finsuppAntidiag] at he'
      simpa [Fin.sum_univ_two] using he'.1
    have hne' : e 0 ≠ e' 0 := by
      intro h
      apply hne
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.isValue, Fin.mk_one]
        omega
    simp [hne']

/-! ### Algebraic operations -/

/-- Sums of convergent double power series. -/
theorem lowTA_DSOn_add {φ ψ : MvPowerSeries (Fin 2) ℂ} {G H : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (hψ : lowTA_DSOn ψ H r) : lowTA_DSOn (φ + ψ) (G + H) r := by
  intro x hx
  obtain ⟨hs1, hG⟩ := hφ x hx
  obtain ⟨hs2, hH⟩ := hψ x hx
  refine ⟨(hs1.add hs2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ ?_, ?_⟩
  · simp only [map_add, add_mul]
    exact norm_add_le _ _
  · simp only [map_add, add_mul, Pi.add_apply]
    exact hG.add hH

/-- The Cauchy product of two absolutely summable families indexed by the monomials. -/
theorem lowTA_cauchy_aux {f g h : (Fin 2 →₀ ℕ) → ℂ} (hf : Summable fun e ↦ ‖f e‖)
    (hg : Summable fun e ↦ ‖g e‖)
    (hh : ∀ e, h e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, f p.1 * g p.2) :
    (Summable fun e ↦ ‖h e‖) ∧ HasSum h ((∑' e, f e) * ∑' e, g e) := by
  have hfg : Summable fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ ‖f p.1‖ * ‖g p.2‖ :=
    Summable.mul_of_nonneg (f := fun e ↦ ‖f e‖) (g := fun e ↦ ‖g e‖) hf hg
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _
  have hsn := summable_sum_mul_antidiagonal_of_summable_mul (f := fun e ↦ ‖f e‖)
    (g := fun e ↦ ‖g e‖) hfg
  have hnorm : Summable fun e ↦ ‖h e‖ := by
    refine hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ ?_
    rw [hh]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_mul_le _ _)
  refine ⟨hnorm, ?_⟩
  rw [hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm
    (summable_mul_of_summable_norm hf hg)]
  have : h = fun e ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, f p.1 * g p.2 := funext hh
  rw [← this]
  exact hnorm.of_norm.hasSum

/-- Products of convergent double power series (Cauchy product). -/
theorem lowTA_DSOn_mul {φ ψ : MvPowerSeries (Fin 2) ℂ} {G H : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (hψ : lowTA_DSOn ψ H r) : lowTA_DSOn (φ * ψ) (G * H) r := by
  intro x hx
  obtain ⟨hs1, hG⟩ := hφ x hx
  obtain ⟨hs2, hH⟩ := hψ x hx
  have hterm : ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e (φ * ψ) * x.1 ^ e 0 * x.2 ^ e 1 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        (MvPowerSeries.coeff p.1 φ * x.1 ^ p.1 0 * x.2 ^ p.1 1) *
          (MvPowerSeries.coeff p.2 ψ * x.1 ^ p.2 0 * x.2 ^ p.2 1) := by
    intro e
    rw [MvPowerSeries.coeff_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
    ring
  obtain ⟨h1, h2⟩ := lowTA_cauchy_aux
    (f := fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1)
    (g := fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e ψ * x.1 ^ e 0 * x.2 ^ e 1)
    (h := fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e (φ * ψ) * x.1 ^ e 0 * x.2 ^ e 1)
    hs1 hs2 hterm
  refine ⟨h1, ?_⟩
  rw [Pi.mul_apply, ← hG.tsum_eq, ← hH.tsum_eq]
  exact h2

/-- A polynomial is the sum of its own power series everywhere. -/
theorem lowTA_DSOn_coe (p : MvPolynomial (Fin 2) ℂ) (r : ℝ) :
    lowTA_DSOn (p : MvPowerSeries (Fin 2) ℂ) (fun x ↦ MvPolynomial.eval ![x.1, x.2] p) r := by
  intro x _
  have hzero : ∀ e ∉ p.support,
      MvPowerSeries.coeff e (p : MvPowerSeries (Fin 2) ℂ) * x.1 ^ e 0 * x.2 ^ e 1 = 0 := by
    intro e he
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 he, zero_mul, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := p.support) fun e he ↦ by rw [hzero e he, norm_zero],
    ?_⟩
  have hval : MvPolynomial.eval ![x.1, x.2] p = ∑ e ∈ p.support,
      MvPowerSeries.coeff e (p : MvPowerSeries (Fin 2) ℂ) * x.1 ^ e 0 * x.2 ^ e 1 := by
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.coeff_coe, mul_assoc]
    congr 1
    rw [Finset.prod_subset (Finset.subset_univ e.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero], Fin.prod_univ_two]
    simp
  show HasSum _ (MvPolynomial.eval ![x.1, x.2] p)
  rw [hval]
  exact hasSum_sum_of_ne_finset_zero hzero

/-! ### Termwise differentiation in `u` -/

/-- `n aⁿ ≤ K s'ⁿ` for `0 ≤ a ≤ s < s'`, `K = 1/(1 - s/s')`. -/
theorem lowTA_nat_mul_pow_le_of_le {a s s' : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : 0 < s)
    (hss : s < s') (n : ℕ) : (n : ℝ) * a ^ n ≤ 1 / (1 - s / s') * s' ^ n := by
  have hs' : 0 < s' := hs.trans hss
  have hρ0 : 0 ≤ s / s' := div_nonneg hs.le hs'.le
  have hρ1 : s / s' < 1 := (div_lt_one hs').2 hss
  calc (n : ℝ) * a ^ n ≤ n * s ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha has n) (Nat.cast_nonneg n)
    _ = (n * (s / s') ^ n) * s' ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos hs' n).ne']
    _ ≤ 1 / (1 - s / s') * s' ^ n :=
        mul_le_mul_of_nonneg_right (lowTA_nat_mul_pow_le hρ0 hρ1 n) (pow_nonneg hs'.le n)

/-- `n aⁿ⁻¹ ≤ (K / s) s'ⁿ` for `0 ≤ a ≤ s < s'`, `K = 1/(1 - s/s')`. -/
theorem lowTA_nat_mul_pow_pred_le {a s s' : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : 0 < s)
    (hss : s < s') (n : ℕ) : (n : ℝ) * a ^ (n - 1) ≤ 1 / (1 - s / s') / s * s' ^ n := by
  have hK : 0 ≤ 1 / (1 - s / s') := by
    have : s / s' < 1 := (div_lt_one (hs.trans hss)).2 hss
    have : 0 < 1 - s / s' := by linarith
    positivity
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  · rw [Nat.add_sub_cancel]
    have h := lowTA_nat_mul_pow_le_of_le hs.le le_rfl hs hss (m + 1)
    have h2 : ((m + 1 : ℕ) : ℝ) * a ^ m ≤ ((m + 1 : ℕ) : ℝ) * s ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha has m) (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    calc ((m + 1 : ℕ) : ℝ) * a ^ m * s ≤ ((m + 1 : ℕ) : ℝ) * s ^ m * s :=
          mul_le_mul_of_nonneg_right h2 hs.le
      _ = ((m + 1 : ℕ) : ℝ) * s ^ (m + 1) := by ring
      _ ≤ _ := h

/-- Coefficients of the formal Euler derivative: `[q^a u^b] u ∂φ/∂u = b [q^a u^b] φ`. -/
theorem lowTA_coeff_X_mul_pderiv (φ : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 φ) =
      (e 1 : ℂ) * MvPowerSeries.coeff e φ := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le h]
    have h1 : 1 ≤ e 1 := by simpa using (Finsupp.single_le_iff.1 h)
    have h2 : (e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = e 1 - 1 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [h2, mul_comm]
    congr 1
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
  · have h0 : e 1 = 0 := by
      by_contra hne
      exact h (Finsupp.single_le_iff.2 (by omega))
    simp [h0]

/-- Coefficients of the formal derivative: `[q^a u^b] ∂φ/∂u = (b + 1) [q^a u^{b+1}] φ`. -/
theorem lowTA_coeff_pderiv_one (φ : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.pderiv 1 φ) =
      MvPowerSeries.coeff (e + Finsupp.single 1 1) φ * ((e 1 : ℂ) + 1) := by
  rw [MvPowerSeries.coeff_pderiv]

/-- The derivative in `u` of a convergent double power series at an interior point, as the sum
of the termwise derivatives, with a summable majorant for the latter. -/
theorem lowTA_DSOn_deriv_tsum {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) {x : ℂ × ℂ} (hx : x ∈ lowTA_polydisc r) :
    (Summable fun e : Fin 2 →₀ ℕ ↦
      ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ (e 1 - 1))‖) ∧
    (Summable fun e : Fin 2 →₀ ℕ ↦
      ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ e 1)‖) ∧
    deriv (fun u ↦ G (x.1, u)) x.2 =
      ∑' e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ (e 1 - 1)) := by
  obtain ⟨hq, hu⟩ := hx
  obtain ⟨s, hus, hsr⟩ := exists_between hu
  obtain ⟨s', hss', hs'r⟩ := exists_between hsr
  have hs0 : 0 < s := (norm_nonneg _).trans_lt hus
  have hmaj := lowTA_DSOn_summable_real hφ (norm_nonneg x.1) (by linarith) hq hs'r
  set K : ℝ := 1 / (1 - s / s') with hK
  set g : (Fin 2 →₀ ℕ) → ℂ → ℂ := fun e u ↦ MvPowerSeries.coeff e φ * x.1 ^ e 0 * u ^ e 1
    with hg
  set g' : (Fin 2 →₀ ℕ) → ℂ → ℂ := fun e u ↦
    MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * u ^ (e 1 - 1)) with hg'
  have hderiv : ∀ e, ∀ u ∈ Metric.ball (0 : ℂ) s, HasDerivAt (g e) (g' e u) u :=
    fun e u _ ↦ (hasDerivAt_pow (e 1) u).const_mul _
  have hbound : ∀ e, ∀ u ∈ Metric.ball (0 : ℂ) s,
      ‖g' e u‖ ≤ K / s * (‖MvPowerSeries.coeff e φ‖ * ‖x.1‖ ^ e 0 * s' ^ e 1) := by
    intro e u hu'
    have hu'' : ‖u‖ ≤ s := (mem_ball_zero_iff.1 hu').le
    simp only [hg', norm_mul, norm_pow, Complex.norm_natCast]
    have h := lowTA_nat_mul_pow_pred_le (norm_nonneg u) hu'' hs0 hss' (e 1)
    calc ‖MvPowerSeries.coeff e φ‖ * ‖x.1‖ ^ e 0 * ((e 1 : ℝ) * ‖u‖ ^ (e 1 - 1))
        ≤ ‖MvPowerSeries.coeff e φ‖ * ‖x.1‖ ^ e 0 * (K / s * s' ^ e 1) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hsumu : Summable fun e ↦ K / s * (‖MvPowerSeries.coeff e φ‖ * ‖x.1‖ ^ e 0 * s' ^ e 1) :=
    hmaj.mul_left _
  have hg0 : Summable fun e ↦ g e x.2 := (hφ x ⟨hq, hu⟩).1.of_norm
  have hxs : x.2 ∈ Metric.ball (0 : ℂ) s := mem_ball_zero_iff.2 hus
  have hD := hasDerivAt_tsum_of_isPreconnected hsumu Metric.isOpen_ball
    (convex_ball (0 : ℂ) s).isPreconnected hderiv hbound hxs hg0 hxs
  have heq : (fun u ↦ G (x.1, u)) =ᶠ[𝓝 x.2] fun u ↦ ∑' e, g e u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxs] with u hu'
    exact ((hφ (x.1, u) ⟨hq, (mem_ball_zero_iff.1 hu').trans hsr⟩).2.tsum_eq).symm
  refine ⟨hsumu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ hbound e x.2 hxs, ?_, ?_⟩
  · refine (hmaj.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    have h := lowTA_nat_mul_pow_le_of_le (norm_nonneg x.2) hus.le hs0 hss' (e 1)
    calc ‖MvPowerSeries.coeff e φ‖ * ‖x.1‖ ^ e 0 * ((e 1 : ℝ) * ‖x.2‖ ^ e 1)
        ≤ ‖MvPowerSeries.coeff e φ‖ * ‖x.1‖ ^ e 0 * (K * s' ^ e 1) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · rw [heq.deriv_eq]
    exact hD.deriv

/-- **Termwise Euler derivative.** The Euler derivative `u ∂G/∂u` of a convergent double power
series is the sum of the formal Euler derivative `u ∂φ/∂u`. -/
theorem lowTA_DSOn_deltaU {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) :
    lowTA_DSOn (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 φ) (lowTA_deltaU G) r := by
  intro x hx
  obtain ⟨-, hs2, hD⟩ := lowTA_DSOn_deriv_tsum hφ hx
  have hterm : ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 φ) * x.1 ^ e 0 *
        x.2 ^ e 1 = MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ e 1) := by
    intro e
    rw [lowTA_coeff_X_mul_pderiv]
    ring
  have hterm' : ∀ e : Fin 2 →₀ ℕ,
      x.2 * (MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ (e 1 - 1))) =
        MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ e 1) := by
    intro e
    rcases Nat.eq_zero_or_pos (e 1) with h | h
    · simp [h]
    · obtain ⟨m, hm⟩ : ∃ m, e 1 = m + 1 := ⟨e 1 - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]
      ring
  simp only [hterm]
  refine ⟨hs2, ?_⟩
  rw [lowTA_deltaU, hD, ← tsum_mul_left]
  simp only [hterm']
  exact hs2.of_norm.hasSum

/-- **Termwise derivative.** The derivative `∂G/∂u` of a convergent double power series is the
sum of the formal derivative `∂φ/∂u`. -/
theorem lowTA_DSOn_derivU {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) : lowTA_DSOn (MvPowerSeries.pderiv 1 φ) (lowTA_derivU G) r := by
  intro x hx
  obtain ⟨hs1, -, hD⟩ := lowTA_DSOn_deriv_tsum hφ hx
  set g' : (Fin 2 →₀ ℕ) → ℂ := fun e ↦
    MvPowerSeries.coeff e φ * x.1 ^ e 0 * ((e 1 : ℂ) * x.2 ^ (e 1 - 1)) with hg'
  set ι : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun e ↦ e + Finsupp.single 1 1 with hι
  have hinj : Function.Injective ι := fun a b h ↦ add_right_cancel h
  have hcomp : ∀ e, g' (ι e) =
      MvPowerSeries.coeff e (MvPowerSeries.pderiv 1 φ) * x.1 ^ e 0 * x.2 ^ e 1 := by
    intro e
    simp only [hg', hι, lowTA_coeff_pderiv_one, Finsupp.add_apply, Finsupp.single_eq_same,
      Fin.isValue, Finsupp.single_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero,
      Nat.add_sub_cancel]
    push_cast
    ring
  have hzero : ∀ e ∉ Set.range ι, g' e = 0 := by
    intro e he
    have h0 : e 1 = 0 := by
      by_contra hne
      refine he ⟨e - Finsupp.single 1 1, ?_⟩
      simp only [hι]
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
    simp [hg', h0]
  refine ⟨?_, ?_⟩
  · have := hs1.comp_injective hinj
    refine this.congr fun e ↦ ?_
    simp only [Function.comp_apply]
    rw [← hcomp]
  · rw [lowTA_derivU, hD]
    have h := (hinj.hasSum_iff hzero).2 hs1.of_norm.hasSum
    refine h.congr_fun fun e ↦ ?_
    rw [← hcomp]
    rfl

end Ising3D
