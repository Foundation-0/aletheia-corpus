import Ising.Shared.LowTemperature.Extensions.Slit

/-!
# The low-temperature obstruction, supplements: the square root on the slit disc

Let `g(u) = B u^{-1/2} e^{F(q₀, u)}` on the slit disc (`B ≠ 0`; principal branch), e.g. the
slice `u ↦ 𝒵(q₀, u) = q₀^{-1/4} u^{-1/2} e^{F(q₀, u)}` of the full partition function per site.
With `E(u) = B e^{-½ log u}` and `G(u) = e^{F(q₀, u)}`, the Euler jets are
`θ^a g = E · K_a`, `K_0 = G`, `K_{a+1} = θK_a - ½ K_a`, so `K_a = (θ - ½)^a G`.

A relation `P(u; θ^a g) = 0` splits by homogeneous components:
`Σ_d E^d c_d(u) = 0`, `c_d = P_d(u; K_•)` holomorphic on the full disc. Monodromy
`log u ↦ log u + 2πi` changes `E` into `-E` (strip argument of `LowTExtraSlit`), so the even and
odd parts vanish separately; as `E² = B²/u`, the part of parity `p` becomes, after multiplication
by `u^N E^{-p}`, a polynomial relation `Q(u; K_•) = 0` with coefficients in `ℂ[u]`, nonzero
since its homogeneous components are nonzero multiples of those of `P`. By the identity theorem
and the one-variable transfer it holds formally for the series `κ_a = (θ - ½)^a γ` of the slice
`γ` of `exp f`; the unitriangular substitution `κ_a = Σ_{k ≤ a} [T^k](T - ½)^a θ^k γ` turns it
into an Euler equation for `γ`, excluded for transcendental `q₀` by
`lowTC_partitionSlice_not_ADEEuler`.
-/

open scoped Polynomial PowerSeries
open Filter Topology

namespace Ising3D

/-! ## The twisted jets `(θ - ½)^a` -/

/-- `(T - ½)^a`. -/
noncomputable def lowTX_twistPoly (a : ℕ) : ℂ[X] :=
  (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ^ a

/-- `(T - ½)^a` is monic of degree `a`. -/
theorem lowTX_twistPoly_natDegree (a : ℕ) : (lowTX_twistPoly a).natDegree = a := by
  rw [lowTX_twistPoly, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- The leading coefficient of `(T - ½)^a` is `1`. -/
theorem lowTX_twistPoly_coeff_self (a : ℕ) : (lowTX_twistPoly a).coeff a = 1 := by
  have h := ((Polynomial.monic_X_sub_C (1 / 2 : ℂ)).pow a).leadingCoeff
  rwa [Polynomial.leadingCoeff, ← lowTX_twistPoly, lowTX_twistPoly_natDegree] at h

/-- The substitution `φ(Y_a) = Σ_{k ≤ a} [T^k](T - ½)^a · Y_k`. -/
noncomputable def lowTX_phiT (a : ℕ) : MvPolynomial ℕ ℂ[X] :=
  ∑ k ∈ Finset.range (a + 1),
    MvPolynomial.C (Polynomial.C ((lowTX_twistPoly a).coeff k)) * MvPolynomial.X k

/-- The left inverse of `φ`: `ψ(Y_a) = Y_a - Σ_{k < a} [T^k](T - ½)^a ψ(Y_k)`. -/
noncomputable def lowTX_psiT : ℕ → MvPolynomial ℕ ℂ[X]
  | a => MvPolynomial.X a - ∑ k : Fin a,
      MvPolynomial.C (Polynomial.C ((lowTX_twistPoly a).coeff k)) * lowTX_psiT k
termination_by a => a
decreasing_by exact k.isLt

/-- `ψ(φ(Y_a)) = Y_a`. -/
theorem lowTX_psiT_phiT (a : ℕ) :
    MvPolynomial.aeval lowTX_psiT (lowTX_phiT a) = MvPolynomial.X a := by
  rw [lowTX_phiT, map_sum, Finset.sum_range_succ, lowTX_twistPoly_coeff_self]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_one, one_mul,
    MvPolynomial.algebraMap_eq]
  conv_rhs => rw [show MvPolynomial.X a = (MvPolynomial.X a - ∑ k : Fin a,
      MvPolynomial.C (Polynomial.C ((lowTX_twistPoly a).coeff k)) * lowTX_psiT k) +
      ∑ k : Fin a, MvPolynomial.C (Polynomial.C ((lowTX_twistPoly a).coeff k)) * lowTX_psiT k by
    ring]
  rw [← lowTX_psiT, Fin.sum_univ_eq_sum_range
    (fun k ↦ MvPolynomial.C (Polynomial.C ((lowTX_twistPoly a).coeff k)) * lowTX_psiT k) a]
  ring

/-- The substitution `φ` is injective. -/
theorem lowTX_phiT_injective :
    Function.Injective (MvPolynomial.aeval (R := ℂ[X]) lowTX_phiT) := by
  have h : (MvPolynomial.aeval (R := ℂ[X]) lowTX_psiT).comp (MvPolynomial.aeval lowTX_phiT) =
      AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, lowTX_psiT_phiT, AlgHom.id_apply]
  intro Q Q' hQ
  have := congrArg (MvPolynomial.aeval (R := ℂ[X]) lowTX_psiT) hQ
  rwa [← AlgHom.comp_apply, h, ← AlgHom.comp_apply, h, AlgHom.id_apply, AlgHom.id_apply] at this

/-- The Euler derivative `θ = u d/du` as a linear map. -/
noncomputable def lowTX_thetaOp : Module.End ℂ ℂ⟦X⟧ where
  toFun H := PowerSeries.X * PowerSeries.derivative H
  map_add' a b := by rw [map_add, mul_add]
  map_smul' c H := by
    rw [Derivation.map_smul, RingHom.id_apply, mul_smul_comm]

/-- Powers of `θ` are the iterated Euler derivatives. -/
theorem lowTX_thetaOp_pow (k : ℕ) (H : ℂ⟦X⟧) : (lowTX_thetaOp ^ k) H = spread_iterTheta k H := by
  rw [pow_apply_eq_iterate, spread_iterTheta]
  rfl

/-- The twisted jets `κ_a = (θ - ½)^a γ`. -/
noncomputable def lowTX_kappa (γ : ℂ⟦X⟧) (a : ℕ) : ℂ⟦X⟧ :=
  (Polynomial.aeval lowTX_thetaOp (lowTX_twistPoly a)) γ

/-- `κ_{a+1} = θκ_a - ½ κ_a`. -/
theorem lowTX_kappa_succ (γ : ℂ⟦X⟧) (a : ℕ) :
    lowTX_kappa γ (a + 1) = (1 : ℂ) • (PowerSeries.X * PowerSeries.derivative (lowTX_kappa γ a)) +
      (-(1 / 2) : ℂ) • lowTX_kappa γ a := by
  rw [lowTX_kappa, lowTX_twistPoly, pow_succ', map_mul, mul_apply_eq_comp, ← lowTX_twistPoly,
    ← lowTX_kappa]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, one_smul]
  rw [neg_smul, sub_eq_add_neg]
  rfl

/-- `κ_a = φ(Y_a)` evaluated on the Euler jets of `γ`. -/
theorem lowTX_kappa_eq (γ : ℂ⟦X⟧) (a : ℕ) :
    lowTX_kappa γ a = MvPolynomial.aeval (fun k ↦ spread_iterTheta k γ) (lowTX_phiT a) := by
  rw [lowTX_kappa, Polynomial.aeval_eq_sum_range, lowTX_twistPoly_natDegree, LinearMap.sum_apply,
    lowTX_phiT, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, LinearMap.smul_apply,
    lowTX_thetaOp_pow, spread_algebraMap_coe, Polynomial.coe_C, PowerSeries.smul_eq_C_mul]

/-- The analytic twisted jets `K_0 = G`, `K_{a+1} = θK_a - ½ K_a`. -/
noncomputable def lowTX_twistJet (G : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => G
  | a + 1 => fun v ↦ 1 * lowTX_theta (lowTX_twistJet G a) v + (-(1 / 2)) * lowTX_twistJet G a v

/-- The twisted jets of a sum are the sums of the twisted jets. -/
theorem lowTX_DS1_twist {γ : ℂ⟦X⟧} {G : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 γ G r) (hr : 0 < r)
    (a : ℕ) : lowTX_DS1 (lowTX_kappa γ a) (lowTX_twistJet G a) r := by
  induction a with
  | zero =>
    simpa [lowTX_kappa, lowTX_twistPoly, lowTX_twistJet] using h
  | succ a ih =>
    rw [lowTX_kappa_succ]
    exact lowTX_DS1_lin (lowTX_DS1_theta ih hr) ih 1 (-(1 / 2))

/-! ## Homogeneous components and parity -/

/-- `P(t x) = Σ_d t^d P_d(x)`. -/
theorem lowTX_eval₂_mul_homog (P : MvPolynomial ℕ ℂ[X]) (v t : ℂ) (x : ℕ → ℂ) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ t * x a) P =
      ∑ d ∈ Finset.range (P.totalDegree + 1), t ^ d *
        MvPolynomial.eval₂ (Polynomial.evalRingHom v) x
          (MvPolynomial.homogeneousComponent d P) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  rw [← MvPolynomial.coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.coe_eval₂Hom]
  have h := (MvPolynomial.homogeneousComponent_isHomogeneous d P).eval₂_smul
    (Polynomial.evalRingHom v) (Polynomial.C t) x
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, map_pow] at h
  rw [← h]
  rfl

/-- `2 · [d ≡ p] y = y + (-1)^p (-1)^d y`. -/
theorem lowTX_parity_term (d p : ℕ) (hp : p < 2) (y : ℂ) :
    2 * (if d % 2 = p then y else 0) = y + (-1) ^ p * ((-1) ^ d * y) := by
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.neg_one_pow, Nat.even_iff.1 hd]
    interval_cases p <;> simp [two_mul]
  · rw [hd.neg_one_pow, Nat.odd_iff.1 hd]
    interval_cases p <;> simp [two_mul]

/-- **Parity split.** If `Σ_d t^d c_d = 0` and `Σ_d (-t)^d c_d = 0`, the part of each parity
vanishes. -/
theorem lowTX_parity_split (s : Finset ℕ) (c : ℕ → ℂ) (t : ℂ) (p : ℕ) (hp : p < 2)
    (h1 : ∑ d ∈ s, t ^ d * c d = 0) (h2 : ∑ d ∈ s, (-t) ^ d * c d = 0) :
    ∑ d ∈ s.filter (fun d ↦ d % 2 = p), t ^ d * c d = 0 := by
  rw [Finset.sum_filter]
  have h : 2 * ∑ d ∈ s, (if d % 2 = p then t ^ d * c d else 0) =
      ∑ d ∈ s, t ^ d * c d + (-1) ^ p * ∑ d ∈ s, (-t) ^ d * c d := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [lowTX_parity_term d p hp, neg_pow]
    ring
  rw [h1, h2, mul_zero, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-! ## The square-root factor -/

/-- `E(u) = B e^{-½ log u}` (`= B u^{-1/2}`, principal branch). -/
noncomputable def lowTX_sqrtFactor (B v : ℂ) : ℂ := B * Complex.exp (-(1 / 2) * Complex.log v)

/-- `E' = -E/(2u)` on the slit plane. -/
theorem lowTX_sqrtFactor_hasDerivAt (B : ℂ) {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    HasDerivAt (lowTX_sqrtFactor B) (lowTX_sqrtFactor B v * (-(1 / 2) * v⁻¹)) v := by
  have h := (((Complex.hasStrictDerivAt_log hv).hasDerivAt.const_mul (-(1 / 2))).cexp).const_mul B
  have hfun : lowTX_sqrtFactor B = fun y ↦ B * Complex.exp (-(1 / 2) * Complex.log y) := rfl
  rw [hfun]
  convert h using 1
  show B * Complex.exp (-(1 / 2) * Complex.log v) * (-(1 / 2) * v⁻¹) =
    B * (Complex.exp (-(1 / 2) * Complex.log v) * (-(1 / 2) * v⁻¹))
  ring

/-- `E² = B²/u`. -/
theorem lowTX_sqrtFactor_sq (B : ℂ) {v : ℂ} (hv : v ≠ 0) :
    lowTX_sqrtFactor B v ^ 2 = B ^ 2 * v⁻¹ := by
  rw [lowTX_sqrtFactor, mul_pow, ← Complex.exp_natCast_mul]
  push_cast
  rw [show (2 : ℂ) * (-(1 / 2) * Complex.log v) = -Complex.log v by ring, Complex.exp_neg,
    Complex.exp_log hv]

/-- The Euler jets of `E · G` on the slit disc are `E · K_a`. -/
theorem lowTX_twist_jets {g G : ℂ → ℂ} {B : ℂ} {r : ℝ}
    (hG : ∀ a, AnalyticOnNhd ℂ (lowTX_twistJet G a) (Metric.ball 0 r))
    (hg : ∀ v ∈ lowTX_slitDisc r, g v = lowTX_sqrtFactor B v * G v) (a : ℕ) :
    ∀ v ∈ lowTX_slitDisc r,
      (lowTX_theta^[a] g) v = lowTX_sqrtFactor B v * lowTX_twistJet G a v := by
  induction a with
  | zero => simpa [lowTX_twistJet] using hg
  | succ a ih =>
    intro v hv
    rw [Function.iterate_succ_apply', lowTX_theta_congr (lowTX_isOpen_slitDisc r) ih v hv]
    have hK := (hG a v (mem_ball_zero_iff.2 hv.1)).differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun w ↦ lowTX_sqrtFactor B w * lowTX_twistJet G a w)
        (lowTX_sqrtFactor B v * (-(1 / 2) * v⁻¹) * lowTX_twistJet G a v +
          lowTX_sqrtFactor B v * deriv (lowTX_twistJet G a) v) v :=
      (lowTX_sqrtFactor_hasDerivAt B hv.2).mul hK
    have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv.2
    rw [lowTX_theta, hprod.deriv]
    simp only [lowTX_twistJet, lowTX_theta]
    field_simp
    ring

/-- **Monodromy of the square root.** If `Σ_d E^d c_d = 0` on the slit disc with `c_d`
holomorphic on the disc, then also `Σ_d (-E)^d c_d = 0`. -/
theorem lowTX_sqrt_monodromy {r : ℝ} (hr : 0 < r) (B : ℂ) (s : Finset ℕ) {c : ℕ → ℂ → ℂ}
    (hc : ∀ d, AnalyticOnNhd ℂ (c d) (Metric.ball 0 r))
    (h : ∀ v ∈ lowTX_slitDisc r, ∑ d ∈ s, lowTX_sqrtFactor B v ^ d * c d v = 0) :
    ∀ v ∈ lowTX_slitDisc r, ∑ d ∈ s, (-lowTX_sqrtFactor B v) ^ d * c d v = 0 := by
  set U : Set ℂ := {z | z.re < Real.log r} with hU
  set H : ℂ → ℂ := fun z ↦
    ∑ d ∈ s, (B * Complex.exp (-(1 / 2) * z)) ^ d * c d (Complex.exp z) with hH
  have hHan : AnalyticOnNhd ℂ H U := by
    refine Finset.analyticOnNhd_fun_sum s fun d _ ↦ ?_
    refine ((analyticOnNhd_const.mul
      ((analyticOnNhd_const.mul analyticOnNhd_id).cexp)).pow d).mul fun z hz ↦ ?_
    exact AnalyticAt.comp (f := Complex.exp)
      (hc d _ (mem_ball_zero_iff.2 (lowTX_norm_exp_lt hr hz))) analyticAt_cexp
  have hH0 : ∀ z : ℂ, z.re < Real.log r → H z = 0 := by
    refine lowTX_strip hHan fun z hz hzi ↦ ?_
    obtain ⟨hs, hlog⟩ := lowTX_exp_strip hzi
    have := h (Complex.exp z) ⟨lowTX_norm_exp_lt hr hz, hs⟩
    simp only [lowTX_sqrtFactor, hlog] at this
    exact this
  intro v hv
  have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv.2
  set z : ℂ := Complex.log v + 2 * Real.pi * Complex.I with hz
  have hzre : z.re < Real.log r := by
    have : z.re = Real.log ‖v‖ := by simp [hz, Complex.log_re]
    rw [this]
    exact Real.log_lt_log (norm_pos_iff.2 hv0) hv.1
  have hez : Complex.exp z = v := by
    rw [hz, Complex.exp_add, Complex.exp_log hv0, Complex.exp_two_pi_mul_I, mul_one]
  have hHz := hH0 z hzre
  simp only [hH] at hHz
  rw [hez] at hHz
  rw [← hHz]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 2
  rw [lowTX_sqrtFactor, hz, show -(1 / 2) * (Complex.log v + 2 * Real.pi * Complex.I) =
    -(1 / 2) * Complex.log v + -(Real.pi * Complex.I) by ring, Complex.exp_add,
    Complex.exp_neg_pi_mul_I]
  ring

/-- **The square-root factor on slices.** For transcendental `q₀` with `|q₀| < ρ` and `B ≠ 0`,
a function equal to `B u^{-1/2} e^{F(q₀, u)}` on the slit disc of radius `0 < r ≤ ρ` satisfies no
algebraic differential equation in `θ = u d/du` over `ℂ(u)` there. -/
theorem lowTX_sqrtSlice_not_ADE (q₀ : ℂ) (htr : Transcendental ℚ q₀) (hq : ‖q₀‖ < lowTA_rho)
    (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) {B : ℂ} (hB : B ≠ 0) {g : ℂ → ℂ}
    (hg : ∀ v ∈ lowTX_slitDisc r,
      g v = lowTX_sqrtFactor B v * Complex.exp (lowTA_F (q₀, v))) :
    ¬ lowTX_ADEEulerOnSlit g r := by
  rintro ⟨P, hP0, hP⟩
  set γ := lowTC_evalSlice lowTC_partition q₀ with hγ
  set G : ℂ → ℂ := fun v ↦ Complex.exp (lowTA_F (q₀, v)) with hGdef
  have hDS : lowTX_DS1 γ G r := lowTX_DS1_mono (lowTX_DS1_slicePartition hq) hrρ
  have hK : ∀ a, lowTX_DS1 (lowTX_kappa γ a) (lowTX_twistJet G a) r :=
    lowTX_DS1_twist hDS hr
  have hKan : ∀ a, AnalyticOnNhd ℂ (lowTX_twistJet G a) (Metric.ball 0 r) := fun a ↦
    lowTX_DS1_analytic (hK a) hr
  have hjet := lowTX_twist_jets hKan hg
  set N := P.totalDegree + 1 with hN
  set c : ℕ → ℂ → ℂ := fun d v ↦ MvPolynomial.eval₂ (Polynomial.evalRingHom v)
    (fun a ↦ lowTX_twistJet G a v) (MvPolynomial.homogeneousComponent d P) with hc
  have hcan : ∀ d, AnalyticOnNhd ℂ (c d) (Metric.ball 0 r) := fun d ↦
    lowTX_analytic_eval₂ (k := fun z ↦ z) analyticOnNhd_id hKan _
  have hrel : ∀ v ∈ lowTX_slitDisc r,
      ∑ d ∈ Finset.range N, lowTX_sqrtFactor B v ^ d * c d v = 0 := by
    intro v hv
    have h := hP v hv.1 hv.2
    have heq : (fun a ↦ (lowTX_theta^[a] g) v) =
        fun a ↦ lowTX_sqrtFactor B v * lowTX_twistJet G a v :=
      funext fun a ↦ hjet a v hv
    rw [heq, lowTX_eval₂_mul_homog] at h
    exact h
  have hrel' := lowTX_sqrt_monodromy hr B (Finset.range N) hcan hrel
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, MvPolynomial.homogeneousComponent d₀ P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hP0
    rw [← MvPolynomial.sum_homogeneousComponent P]
    exact Finset.sum_eq_zero fun d _ ↦ hcon d
  have hd₀N : d₀ ∈ Finset.range N := by
    rw [Finset.mem_range]
    by_contra hlt
    exact hd₀ (MvPolynomial.homogeneousComponent_eq_zero d₀ P (by omega))
  set p := d₀ % 2 with hp
  set s := (Finset.range N).filter (fun d ↦ d % 2 = p) with hs
  have hsplit : ∀ v ∈ lowTX_slitDisc r, ∑ d ∈ s, lowTX_sqrtFactor B v ^ d * c d v = 0 :=
    fun v hv ↦ lowTX_parity_split _ _ _ p (Nat.mod_lt _ two_pos) (hrel v hv) (hrel' v hv)
  set Q : MvPolynomial ℕ ℂ[X] := ∑ d ∈ s,
    MvPolynomial.C (Polynomial.C (B ^ (d - p)) * Polynomial.X ^ (N - (d - p) / 2)) *
      MvPolynomial.homogeneousComponent d P with hQdef
  have hQ : ∀ v ∈ lowTX_slitDisc r, MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ lowTX_twistJet G a v) Q = 0 := by
    intro v hv
    have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv.2
    have hE0 : lowTX_sqrtFactor B v ≠ 0 := mul_ne_zero hB (Complex.exp_ne_zero _)
    have hE2 := lowTX_sqrtFactor_sq B hv0
    have heval : MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ lowTX_twistJet G a v) Q =
        (v ^ N / lowTX_sqrtFactor B v ^ p) *
          ∑ d ∈ s, lowTX_sqrtFactor B v ^ d * c d v := by
      rw [hQdef, ← MvPolynomial.coe_eval₂Hom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [hs, Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨j, hj⟩ : ∃ j, d = p + 2 * j := ⟨d / 2, by omega⟩
      have hdp : d - p = 2 * j := by omega
      have hjN : j ≤ N := by omega
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      simp only [hc, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hdp, Nat.mul_div_cancel_left j two_pos, hj,
        show lowTX_sqrtFactor B v ^ (p + 2 * j) =
          lowTX_sqrtFactor B v ^ p * (lowTX_sqrtFactor B v ^ 2) ^ j by rw [pow_add, pow_mul],
        hE2, pow_sub₀ v hv0 hjN, pow_mul, mul_pow, inv_pow]
      field_simp
    rw [heval, hsplit v hv, mul_zero]
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.homogeneousComponent d₀) h0
    rw [map_zero, hQdef, map_sum] at h1
    simp only [MvPolynomial.homogeneousComponent_C_mul] at h1
    rw [Finset.sum_eq_single d₀] at h1
    · rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.homogeneousComponent_mem d₀ P)] at h1
      simp only [↓reduceIte] at h1
      refine mul_ne_zero ?_ hd₀ h1
      rw [Ne, MvPolynomial.C_eq_zero]
      exact mul_ne_zero (Polynomial.C_ne_zero.2 (pow_ne_zero _ hB))
        (pow_ne_zero _ Polynomial.X_ne_zero)
    · intro d _ hne
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_mem d P)]
      simp only [Ne.symm hne, ↓reduceIte, mul_zero]
    · intro hns
      exact (hns (by rw [hs, Finset.mem_filter]; exact ⟨hd₀N, rfl⟩)).elim
  have hQdisc : ∀ v : ℂ, ‖v‖ < r → MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ lowTX_twistJet G a v) Q = 0 := fun v hv ↦
    lowTX_eq_zero_on_ball_of_slit hr
      (lowTX_analytic_eval₂ (k := fun z ↦ z) analyticOnNhd_id hKan Q) hQ v
      (mem_ball_zero_iff.2 hv)
  have hform := lowTX_aeval_eq_zero_of_onDisc hr hK Q hQdisc
  apply lowTC_partitionSlice_not_ADEEuler q₀ htr
  refine ⟨MvPolynomial.aeval lowTX_phiT Q,
    fun h0 ↦ hQ0 (lowTX_phiT_injective (h0.trans (map_zero _).symm)), ?_⟩
  have hfun : (fun i ↦ MvPolynomial.aeval (fun k ↦ spread_iterTheta k γ) (lowTX_phiT i)) =
      lowTX_kappa γ := funext fun a ↦ (lowTX_kappa_eq γ a).symm
  rw [MvPolynomial.comp_aeval_apply, hfun]
  exact hform

end Ising3D
