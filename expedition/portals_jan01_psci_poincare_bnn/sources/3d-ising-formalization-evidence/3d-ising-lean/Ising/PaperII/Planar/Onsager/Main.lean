import Ising.PaperII.Planar.Onsager.Cyl
import Ising.PaperII.Planar.Onsager.Fermi
import Ising.PaperII.Planar.Onsager.Analysis
import Ising.PaperII.Arithmetic.SpinReversal.Pressure
import Ising.PaperII.Arithmetic.SpinReversal.Onsager

set_option autoImplicit false

/-!
# Onsager's formula for the square-lattice Ising model (stage P2U)

`p2U_onsager`: the proposition `p2N_OnsagerFormula`, that is
`ψ_{2D}(K₁, K₂, 0) = log 2 + (1/8π²) ∬ log(c₁c₂ - s₁ cos θ₁ - s₂ cos θ₂) dθ₁ dθ₂` for all
`K₁, K₂ ≥ 0`, proved. With it the two statements of Appendix G of Paper II that stage P2N proves
under this hypothesis hold without it: `p2U_onsager_comparison`, `p2U_boxed_identity`.

The proof assembles the exact factorization of the cylinder (`P2UCyl`, `P2UFermi`) with the limits
of `P2UAna`: for rows of length `2q` and `m + 1` rows,
`log Z_cyl = 2q log 2 + 2qm log(2 cosh K₂) + Σ_{p<q} log x_p(m)`.
-/

open Finset Filter Topology

namespace Ising3D

/-- The logarithm of the cylinder partition function for rows of even length. -/
theorem p2U_log_cyl (q m : ℕ) [NeZero (2 * q)] (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    Real.log (p2U_Zcyl (2 * q) m K₁ K₂) =
      (2 * q : ℕ) * Real.log 2 + ((2 * q) * m : ℕ) * Real.log (2 * Real.cosh K₂) +
        ∑ p : Fin q, Real.log (p2U_x K₁ K₂ (p2U_mode q p) m) := by
  have hq : 0 < q := by
    have := NeZero.ne (2 * q)
    omega
  have hmode : ∀ p : Fin q, p2U_mode q p ∈ Set.Ioo 0 Real.pi := by
    intro p
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hp : ((p : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast p.2
    have hpi := Real.pi_pos
    constructor
    · rw [p2U_mode]
      positivity
    · rw [p2U_mode, div_lt_iff₀ (by positivity)]
      nlinarith
  have hx : ∀ p : Fin q, 0 < p2U_x K₁ K₂ (p2U_mode q p) m := fun p ↦
    p2U_x_pos K₁ K₂ _ h₁ h₂ (hmode p) m
  have hz : p2U_Zcyl (2 * q) m K₁ K₂ = 2 ^ (2 * q) * (2 * Real.cosh K₂) ^ ((2 * q) * m) *
      ∏ p : Fin q, p2U_x K₁ K₂ (p2U_mode q p) m := by
    have h := p2U_cyl_amp (2 * q) m K₁ K₂
    rw [p2U_amp_prod] at h
    exact_mod_cast h
  have hc : 0 < 2 * Real.cosh K₂ := by
    have := Real.cosh_pos K₂
    positivity
  rw [hz, Real.log_mul (by positivity) (Finset.prod_pos fun p _ ↦ hx p).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod fun p _ ↦ (hx p).ne']

/-- **Onsager's formula**, for all couplings `K₁, K₂ ≥ 0`. -/
theorem p2U_onsager : p2N_OnsagerFormula := by
  intro K₁ K₂ h₁ h₂
  have hK : ∀ i, 0 ≤ (![K₁, K₂] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> simpa
  rw [p2N_OnsagerAt, ← p2U_angular K₁ K₂ h₁ h₂]
  set ψ := p2N_psi ![K₁, K₂] 0 with hψ
  set I := 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.log (p2U_lam K₁ K₂ θ) with hI
  have hbox := p2N_psi_tendsto ![K₁, K₂] hK 0
  -- the pressure of the cylinder as the number of rows tends to infinity
  have hrows : ∀ q : ℕ, 0 < q → Tendsto (fun m : ℕ ↦
      (∑ p : Fin q, Real.log (p2U_x K₁ K₂ (p2U_mode q p) m)) / m) atTop
      (𝓝 (∑ p : Fin q, Real.log (p2U_lam K₁ K₂ (p2U_mode q p)))) := by
    intro q hq
    simp only [Finset.sum_div]
    refine tendsto_finsetSum _ fun p _ ↦ p2U_x_limit K₁ K₂ _ h₁ h₂ ?_
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hp : ((p : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast p.2
    have hpi := Real.pi_pos
    constructor
    · rw [p2U_mode]
      positivity
    · rw [p2U_mode, div_lt_iff₀ (by positivity)]
      nlinarith
  -- for every `ε` the limit is within `ε` of the claimed value
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  have hbox' := (Metric.tendsto_nhds.mp hbox) (ε / 4) hε4
  rw [Filter.eventually_atTop] at hbox'
  obtain ⟨L₀, hL₀⟩ := hbox'
  have hrie := (Metric.tendsto_nhds.mp (p2U_riemann K₁ K₂ h₁ h₂)) (ε / 4) hε4
  have hclose : Tendsto (fun q : ℕ ↦ |K₁| / (2 * (q : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hclose' := (Metric.tendsto_nhds.mp hclose) (ε / 4) hε4
  obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩ := (((hrie.and hclose').and
    (eventually_ge_atTop (L₀ 0))).and (eventually_gt_atTop 0)).exists
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq4
  have : NeZero (2 * q) := ⟨by omega⟩
  set sq := ∑ p : Fin q, Real.log (p2U_lam K₁ K₂ (p2U_mode q p)) with hsq
  -- the limit `m → ∞` of the pressure of the cylinder of circumference `2q`
  have hcyl : Tendsto (fun m : ℕ ↦ Real.log (p2U_Zcyl (2 * q) m K₁ K₂) /
      ((2 * q : ℕ) * ((m : ℝ) + 1))) atTop
      (𝓝 (Real.log (2 * Real.cosh K₂) + 1 / (2 * (q : ℝ)) * sq)) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) / (m + 1))) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h2 : Tendsto (fun m : ℕ ↦ Real.log 2 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := (h2.add (h1.mul_const (Real.log (2 * Real.cosh K₂)))).add
      ((h1.mul (hrows q hq4)).const_mul (1 / (2 * (q : ℝ))))
    rw [zero_add, one_mul, one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [p2U_log_cyl q m K₁ K₂ h₁ h₂]
    push_cast
    field_simp
  have hcyl' := (Metric.tendsto_nhds.mp hcyl) (ε / 4) hε4
  obtain ⟨m, hm1, hm2⟩ := (hcyl'.and (eventually_ge_atTop (L₀ 1))).exists
  have hb := hL₀ ![2 * q, m + 1] (by
    intro i
    fin_cases i
    · change L₀ 0 ≤ 2 * q
      omega
    · change L₀ 1 ≤ m + 1
      omega)
  have hV : ((∏ i, (![2 * q, m + 1] : Fin 2 → ℕ) i : ℕ) : ℝ) = (2 * q : ℕ) * ((m : ℝ) + 1) := by
    rw [Fin.prod_univ_two]
    simp
  rw [hV] at hb
  have hVpos : (0 : ℝ) < (2 * q : ℕ) * ((m : ℝ) + 1) := by
    push_cast
    positivity
  have hd : |Real.log (p2U_Zcyl (2 * q) m K₁ K₂) / ((2 * q : ℕ) * ((m : ℝ) + 1)) -
      Real.log (p2N_ZF (p2N_box ![2 * q, m + 1]) ![K₁, K₂] 0) / ((2 * q : ℕ) * ((m : ℝ) + 1))| ≤
      |K₁| / (2 * (q : ℝ)) := by
    rw [← sub_div, abs_div, abs_of_pos hVpos, div_le_div_iff₀ hVpos (by positivity)]
    have h := p2U_cyl_free (2 * q) m K₁ K₂
    push_cast
    nlinarith [abs_nonneg K₁]
  rw [Real.dist_eq] at hb hq1 hm1 hq2 ⊢
  rw [sub_zero, abs_of_nonneg (by positivity)] at hq2
  rw [abs_lt] at hb hq1 hm1
  rw [abs_le] at hd ⊢
  constructor <;> linarith [hb.1, hb.2, hq1.1, hq1.2, hm1.1, hm1.2, hd.1, hd.2]

/-- (Appendix G of Paper II, l.288-296) "The series for decoupled layers and Onsager's solution
give the same pressure": `p2N_onsager_comparison` without its hypothesis. -/
theorem p2U_onsager_comparison (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    p2N_psi ![K₁, K₂] 0 = Real.log 2 + K₁ + K₂ -
        ∑' n : ℕ, p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) /
          (n * 4 ^ n) ∧
      Real.log 2 + K₁ + K₂ -
          ∑' n : ℕ, p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) /
            (n * 4 ^ n) =
        Real.log 2 + 1 / (8 * Real.pi ^ 2) *
          ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
            Real.log (p2N_A K₁ K₂ θ₁ θ₂) :=
  p2N_onsager_comparison p2U_onsager K₁ K₂ h₁ h₂

/-- (Appendix G of Paper II, l.310-316) The boxed identity, without hypothesis: for
`0 < y₁, y₂ ≤ 1`,
`Σ_{n ≥ 1} C_n^{(3)}(y₁, y₂, 1)/(n 4^n) = -(1/8π²) ∬ log(P₂/4) dθ₁ dθ₂`. -/
theorem p2U_boxed_identity (y₁ y₂ : ℝ) (h₁ : y₁ ∈ Set.Ioc (0 : ℝ) 1)
    (h₂ : y₂ ∈ Set.Ioc (0 : ℝ) 1) :
    ∑' n : ℕ, p2N_ev ![y₁, y₂, 1] (p2N_C 3 n) / (n * 4 ^ n) =
      -(1 / (8 * Real.pi ^ 2)) *
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          Real.log (p2N_P2 y₁ y₂ θ₁ θ₂ / 4) :=
  p2N_boxed_identity p2U_onsager y₁ y₂ h₁ h₂

end Ising3D
