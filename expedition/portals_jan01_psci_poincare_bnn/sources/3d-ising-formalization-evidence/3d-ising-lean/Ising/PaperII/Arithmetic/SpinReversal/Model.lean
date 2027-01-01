import Ising.PaperII.Arithmetic.SpinReversal.Fold
import Ising.Shared.Pressure.Anisotropic.LeeYang

set_option autoImplicit false

/-!
# Paper II, stage P2N: edge projectors, Lee--Yang, moments and the uniform bound

Source: Appendix G of the paper, l.134-157 (`appendices/G-dimensional-reduction.tex`).

* `P_{ab} = (θ_a - θ_b)²` on multiaffine polynomials and the product formula for the torus
  polynomial with vertex fugacities (`p2N_P_idempotent`, `p2N_P_monomial`, `p2N_edge_product`,
  G.16).
* The multivariate Lee--Yang theorem for the torus with couplings `K_i ≥ 0` (`p2N_lee_yang`, G.17)
  and the zeros of `Q_V(t, 𝐲)` on the unit circle (`p2N_zeros_circle`).
* The moments `m_{V,n} = 2 C_{V,n}/4^n` (`p2N_moment_measure`, G.18).
* The magnetization and the bound `m_{V,n} ≤ 1/√(n+1)`, uniform in the couplings and the volume,
  and its limit (`p2N_magnetization`, `p2N_moment_bound`, `p2N_moment_limit_bound`, G.19).
-/

open Polynomial MeasureTheory Filter Topology
open scoped PowerSeries ENNReal

namespace Ising3D

/-! ### Edge projectors (G.16) -/

/-- Coefficients of a sum. -/
theorem p2N_coeff_add {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

/-- Coefficients of a difference. -/
theorem p2N_coeff_sub {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by simp

/-- Coefficients of a scalar multiple. -/
theorem p2N_coeff_smul {σ R : Type*} [CommRing R] (c : R) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (c • p).coeff m = c * p.coeff m := by simp

/-- An operator on polynomials that multiplies the coefficient of every monomial `m` by `l m`. -/
def p2N_Diag {σ R : Type*} [CommRing R] (T : Module.End R (MvPolynomial σ R))
    (l : (σ →₀ ℕ) → R) : Prop :=
  ∀ (F : MvPolynomial σ R) (m : σ →₀ ℕ),
    (T F).coeff m = l m * F.coeff m

/-- An operator is diagonal as soon as it is on monomials. -/
theorem p2N_diag_of_monomial {σ R : Type*} [CommRing R] (T : Module.End R (MvPolynomial σ R))
    (l : (σ →₀ ℕ) → R)
    (h : ∀ m c, T (MvPolynomial.monomial m c) = l m • MvPolynomial.monomial m c) :
    p2N_Diag T l := by
  classical
  intro F
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    intro m
    rw [h, p2N_coeff_smul, MvPolynomial.coeff_monomial]
    by_cases hu : u = m
    · rw [hu]
    · simp only [hu, ↓reduceIte, mul_zero]
  | add p q hp hq =>
    intro m
    rw [map_add, p2N_coeff_add, hp m, hq m, p2N_coeff_add, mul_add]

/-- Products of diagonal operators. -/
theorem p2N_diag_mul {σ R : Type*} [CommRing R] {T T' : Module.End R (MvPolynomial σ R)}
    {l l' : (σ →₀ ℕ) → R} (h : p2N_Diag T l) (h' : p2N_Diag T' l') :
    p2N_Diag (T * T') fun m ↦ l m * l' m := by
  intro F m
  rw [mul_apply_eq_comp, h, h', mul_assoc]

/-- Diagonal operators with equal eigenvalues are equal. -/
theorem p2N_diag_ext {σ R : Type*} [CommRing R] {T T' : Module.End R (MvPolynomial σ R)}
    {l l' : (σ →₀ ℕ) → R} (h : p2N_Diag T l) (h' : p2N_Diag T' l') (hl : ∀ m, l m = l' m) :
    T = T' := by
  refine LinearMap.ext fun F ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  rw [h, h', hl]

/-- `θ_j` multiplies `t^m` by `m_j`. -/
theorem p2N_diag_theta {σ R : Type*} [CommRing R] (j : σ) :
    p2N_Diag (p2N_theta j : Module.End R (MvPolynomial σ R)) fun m ↦ (m j : R) := by
  classical
  refine p2N_diag_of_monomial _ _ fun s a ↦ ?_
  rw [p2N_theta, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial s a) = _
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial]
  rcases Nat.eq_zero_or_pos (s j) with h | h
  · simp [h]
  · have hs : Finsupp.single j 1 + (s - Finsupp.single j 1) = s := by
      ext k
      rcases eq_or_ne k j with rfl | hk
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
        omega
      · simp [Finsupp.single_eq_of_ne hk]
    rw [hs]
    congr 1
    simp [mul_comm]

/-- `P_{ab}` multiplies `t^m` by `(m_a - m_b)²`. -/
theorem p2N_diag_P {σ R : Type*} [CommRing R] (a b : σ) :
    p2N_Diag (p2N_P a b : Module.End R (MvPolynomial σ R)) fun m ↦
      ((m a : R) - (m b : R)) ^ 2 := by
  have h : p2N_Diag (p2N_theta a - p2N_theta b : Module.End R (MvPolynomial σ R)) fun m ↦
      (m a : R) - (m b : R) := by
    intro F m
    rw [LinearMap.sub_apply, p2N_coeff_sub, p2N_diag_theta, p2N_diag_theta, sub_mul]
  intro F m
  rw [p2N_P, sq, p2N_diag_mul h h F m]
  ring

/-- `1 + c P_{ab}` multiplies `t^m` by `1 + c (m_a - m_b)²`. -/
theorem p2N_diag_factor {σ R : Type*} [CommRing R] (a b : σ) (c : R) :
    p2N_Diag (1 + c • p2N_P a b : Module.End R (MvPolynomial σ R)) fun m ↦
      1 + c * ((m a : R) - (m b : R)) ^ 2 := by
  intro F m
  rw [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, p2N_coeff_add,
    p2N_coeff_smul, p2N_diag_P]
  ring

/-- The exponents of `∏_{v ∈ S} t_v`. -/
theorem p2N_indicator_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (a : σ) :
    (∑ v ∈ S, Finsupp.single v 1 : σ →₀ ℕ) a = if a ∈ S then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

/-- `c ∏_{v ∈ S} t_v` as a monomial. -/
theorem p2N_C_mul_prod_X {σ R : Type*} [CommRing R] (S : Finset σ) (c : R) :
    MvPolynomial.C c * ∏ v ∈ S, MvPolynomial.X v =
      MvPolynomial.monomial (∑ v ∈ S, Finsupp.single v 1) c := by
  rw [MvPolynomial.monomial_sum_index]
  rfl

/-- A diagonal operator on `c ∏_{v ∈ S} t_v`. -/
theorem p2N_diag_prod_X {σ R : Type*} [CommRing R] {T : Module.End R (MvPolynomial σ R)}
    {l : (σ →₀ ℕ) → R} (h : p2N_Diag T l) (S : Finset σ) (c : R) :
    T (MvPolynomial.C c * ∏ v ∈ S, MvPolynomial.X v) =
      MvPolynomial.C (l (∑ v ∈ S, Finsupp.single v 1) * c) * ∏ v ∈ S, MvPolynomial.X v := by
  classical
  rw [p2N_C_mul_prod_X, p2N_C_mul_prod_X]
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  rw [h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases hm : ∑ v ∈ S, Finsupp.single v 1 = m
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, mul_zero]

/-- (Appendix G l.136-138) "On multiaffine polynomials `P_{ab} = (θ_a - θ_b)²` is idempotent", and
it maps multiaffine polynomials to multiaffine polynomials. -/
theorem p2N_P_idempotent {σ R : Type*} [CommRing R] (a b : σ) (F : MvPolynomial σ R)
    (hF : p2N_Multiaffine F) :
    p2N_Multiaffine (p2N_P a b F) ∧ p2N_P a b (p2N_P a b F) = p2N_P a b F := by
  have h1 := p2N_diag_P (R := R) a b
  refine ⟨fun m hm j ↦ hF m ?_ j, MvPolynomial.ext _ _ fun m ↦ ?_⟩
  · rw [MvPolynomial.mem_support_iff, h1] at hm
    rw [MvPolynomial.mem_support_iff]
    exact right_ne_zero_of_mul hm
  · rw [h1, h1]
    by_cases hm : F.coeff m = 0
    · rw [hm, mul_zero, mul_zero]
    · have h2 := hF m (MvPolynomial.mem_support_iff.2 hm)
      have ha := h2 a
      have hb := h2 b
      rw [← mul_assoc]
      congr 1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with ha' | ha' <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with hb' | hb' <;> simp [ha', hb']

/-- (Appendix G l.137-138) `P_{ab}` "selects the monomials for which the spins at `a` and `b` have
opposite signs": on `c ∏_{v ∈ S} t_v`, the monomial of the configuration with minus spins `S`, it is
the identity if exactly one of `a`, `b` lies in `S`, and zero otherwise. -/
theorem p2N_P_monomial {σ R : Type*} [CommRing R] [DecidableEq σ] (a b : σ) (S : Finset σ)
    (c : R) :
    p2N_P a b (MvPolynomial.C c * ∏ v ∈ S, MvPolynomial.X v) =
      if a ∈ S ↔ b ∈ S then 0 else MvPolynomial.C c * ∏ v ∈ S, MvPolynomial.X v := by
  rw [p2N_diag_prod_X (p2N_diag_P a b)]
  simp only [p2N_indicator_apply]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

/-- The operators `P_{ab}` commute, so that the product over the edges in (eq:thermal-evolution)
does not depend on an order; here with the factors `1 + c P_{ab}`. -/
theorem p2N_P_commute {σ R : Type*} [CommRing R] (a b a' b' : σ) (c c' : R) :
    Commute (1 + c • p2N_P a b : Module.End R (MvPolynomial σ R)) (1 + c' • p2N_P a' b') := by
  exact p2N_diag_ext (p2N_diag_mul (p2N_diag_factor a b c) (p2N_diag_factor a' b' c'))
    (p2N_diag_mul (p2N_diag_factor a' b' c') (p2N_diag_factor a b c)) fun m ↦ mul_comm _ _

/-- A product of commuting diagonal operators is diagonal. -/
theorem p2N_diag_noncommProd {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Module.End R (MvPolynomial σ R)) (l : ι → (σ →₀ ℕ) → R)
    (h : ∀ i, p2N_Diag (f i) (l i)) (hc : (s : Set ι).Pairwise (Function.onFun Commute f)) :
    p2N_Diag (s.noncommProd f hc) fun m ↦ ∏ i ∈ s, l i m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro F m
    change ((∅ : Finset ι).noncommProd f hc F).coeff m = (∏ i ∈ ∅, l i m) * F.coeff m
    rw [Finset.noncommProd_empty, one_apply_eq_self, Finset.prod_empty, one_mul]
  | insert a s ha ih =>
    have hc' : (s : Set ι).Pairwise (Function.onFun Commute f) :=
      hc.mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have h1 : (fun m ↦ ∏ i ∈ insert a s, l i m) = fun m ↦ l a m * ∏ i ∈ s, l i m :=
      funext fun m ↦ Finset.prod_insert ha
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, h1]
    exact p2N_diag_mul (h a) (ih hc')

/-- Products over the bonds of the torus cut by `S`: direction `i` contributes `2 p_i(S)` factors.
-/
theorem p2N_cut_prod {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {M : Type*} [CommMonoid M]
    (c : Fin d → M) (S : Finset (p2A_TorusSite N)) :
    ∏ b ∈ Finset.univ.filter (fun b : p2A_TorusSite N × Fin d ↦
        ¬(b.1 ∈ S ↔ b.1 + p2N_tu N b.2 ∈ S)), c b.2 =
      ∏ i, c i ^ (2 * p2N_pi (p2N_tu N) S i) := by
  rw [Finset.prod_filter, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change ∏ x, (if ¬(x ∈ S ↔ x + p2N_tu N i ∈ S) then c i else 1) = _
  rw [← Finset.prod_filter, Finset.prod_const, p2N_boundary_torus]

/-- (Appendix G l.138-145) The anisotropic form of (eq:thermal-evolution) on the torus:
`Q_V^{(d)}(𝐭, 𝐲) = [∏_i ∏_{{a,b} ∈ E_i} (1 + (√y_i - 1) P_{ab})] ∏_a (1 + t_a)`, for elements `s_i`
of a commutative ring with `s_i² = y_i`. "The commuting factors give `(√y_i)^{2 p_i(S)}` in
direction `i`." The product runs over the bonds `(x, i) = {x, x + e_i}`, the edges of the torus when
all sides are at least three. -/
theorem p2N_edge_product {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (s y : Fin d → R) (hs : ∀ i, s i ^ 2 = y i) :
    p2N_Qmv N y =
      ((Finset.univ : Finset (p2A_TorusSite N × Fin d)).noncommProd
        (fun b ↦ (1 + (s b.2 - 1) • p2N_P b.1 (b.1 + p2N_tu N b.2) :
          Module.End R (MvPolynomial (p2A_TorusSite N) R)))
        fun _ _ _ _ _ ↦ p2N_P_commute _ _ _ _ _ _)
        (∏ a, (1 + MvPolynomial.X a)) := by
  classical
  have hd := p2N_diag_noncommProd (Finset.univ : Finset (p2A_TorusSite N × Fin d))
    (fun b ↦ (1 + (s b.2 - 1) • p2N_P b.1 (b.1 + p2N_tu N b.2) :
      Module.End R (MvPolynomial (p2A_TorusSite N) R))) _
    (fun b ↦ p2N_diag_factor _ _ _) fun _ _ _ _ _ ↦ p2N_P_commute _ _ _ _ _ _
  rw [Finset.prod_one_add, map_sum, Finset.powerset_univ, p2N_Qmv]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 := p2N_diag_prod_X hd S 1
  rw [map_one, one_mul, mul_one] at h1
  rw [h1]
  congr 2
  simp only [p2N_indicator_apply]
  have h2 : ∀ b : p2A_TorusSite N × Fin d,
      1 + (s b.2 - 1) * ((((if b.1 ∈ S then 1 else 0 : ℕ) : R) -
        ((if b.1 + p2N_tu N b.2 ∈ S then 1 else 0 : ℕ) : R)) ^ 2) =
      if ¬(b.1 ∈ S ↔ b.1 + p2N_tu N b.2 ∈ S) then s b.2 else 1 := by
    intro b
    by_cases ha : b.1 ∈ S <;> by_cases hb : b.1 + p2N_tu N b.2 ∈ S <;> simp [ha, hb]
  rw [Finset.prod_congr rfl fun b _ ↦ h2 b, ← Finset.prod_filter, p2N_cut_prod N s S]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pow_mul, hs]

/-- The same formula at real couplings, with the square roots `√y_i ∈ (0, 1]` of
`y_i = e^{-4K_i}`, `K_i ≥ 0`. -/
theorem p2N_edge_product_real {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) :
    (∀ i, Real.sqrt (p2N_y K i) ∈ Set.Ioc (0 : ℝ) 1) ∧
    p2N_Qmv N (p2N_y K) =
      ((Finset.univ : Finset (p2A_TorusSite N × Fin d)).noncommProd
        (fun b ↦ (1 + (Real.sqrt (p2N_y K b.2) - 1) • p2N_P b.1 (b.1 + p2N_tu N b.2) :
          Module.End ℝ (MvPolynomial (p2A_TorusSite N) ℝ)))
        fun _ _ _ _ _ ↦ p2N_P_commute _ _ _ _ _ _)
        (∏ a, (1 + MvPolynomial.X a)) := by
  refine ⟨fun i ↦ ⟨Real.sqrt_pos.2 (Real.exp_pos _), ?_⟩, ?_⟩
  · rw [Real.sqrt_le_iff, one_pow, p2N_y, Real.exp_le_one_iff]
    have := hK i
    exact ⟨zero_le_one, by linarith⟩
  · exact p2N_edge_product N (fun i ↦ Real.sqrt (p2N_y K i)) (p2N_y K)
      fun i ↦ Real.sq_sqrt (Real.exp_pos _).le

/-! ### Lee--Yang (G.17) -/

/-- (Appendix G l.146-148) "Thus the polynomial is nonzero for all `|t_a| < 1`, as in the
multivariate Lee--Yang theorem": `Q_V^{(d)}(𝐭, 𝐲) ≠ 0` for `0 < y_i ≤ 1` and complex fugacities
`t_a` in the open unit disk. Setting `t_a = t` gives `Q_V^{(d)}(t, 𝐲)`. -/
theorem p2N_lee_yang {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ z : p2A_TorusSite N → ℂ, (∀ a, ‖z a‖ < 1) → MvPolynomial.aeval z (p2N_Qmv N y) ≠ 0) ∧
      ∀ t : ℂ, MvPolynomial.aeval (fun _ ↦ t) (p2N_Qmv N y) =
        p2N_QT N t fun i ↦ (y i : ℂ) := by
  classical
  have hev : ∀ z : p2A_TorusSite N → ℂ, MvPolynomial.aeval z (p2N_Qmv N y) =
      ∑ S : Finset (p2A_TorusSite N), ((∏ i, y i ^ p2N_pi (p2N_tu N) S i : ℝ) : ℂ) *
        ∏ a ∈ S, z a := by
    intro z
    rw [p2N_Qmv, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C]
    refine congrArg₂ (· * ·) rfl ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun a _ ↦ MvPolynomial.aeval_X _ _
  refine ⟨fun z hz ↦ ?_, fun t ↦ ?_⟩
  · have h1 := anisoBS_mv_ne_zero (Finset.univ : Finset (p2A_TorusSite N))
      (Finset.univ : Finset (p2A_TorusSite N × Fin d)) (fun b ↦ b.1)
      (fun b ↦ b.1 + p2N_tu N b.2) (fun b ↦ Real.sqrt (y b.2))
      (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun b _ ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff, one_pow]
        exact ⟨zero_le_one, (hy b.2).2⟩) z (fun x _ ↦ hz x)
    rw [hev]
    convert h1 using 1
    rw [anisoBS_mv, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_comm, p2N_cut_prod N (fun i ↦ ((Real.sqrt (y i) : ℝ) : ℂ)) S]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h2 : ((Real.sqrt (y i) : ℝ) : ℂ) ^ 2 = (y i : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hy i).1.le]
    rw [pow_mul, h2]
  · rw [hev, p2N_QT, p2N_Q, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const, mul_comm]
    push_cast
    rfl

/-- `V > 0`. -/
theorem p2N_vol_pos {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] : 0 < ∏ i, N i :=
  Finset.prod_pos fun i _ ↦ NeZero.pos (N i)

/-- `0 < y_i ≤ 1` for `K_i ≥ 0`. -/
theorem p2N_y_mem {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (i : Fin d) :
    p2N_y K i ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [p2N_y, Real.exp_le_one_iff]
  have := hK i
  linarith

/-- `Q_V(t, 𝐲) ∈ R[t]` mapped by a ring homomorphism of the coefficients. -/
theorem p2N_QT_map {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (y : Fin d → R) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).map f = p2N_QT N (X : S[X]) fun i ↦ C (f (y i)) := by
  rw [← coe_mapRingHom, p2N_QT, p2N_Q_map]
  simp [p2N_QT]

/-- The value of the polynomial `Q_V(·, 𝐲)` at a point. -/
theorem p2N_QT_eval {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (y : Fin d → R) (t : R) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).eval t = p2N_QT N t y := by
  rw [← coe_evalRingHom, p2N_QT, p2N_Q_map]
  simp [p2N_QT]

/-- `Q_V(t, 𝐲) > 0` for `t ≥ 0` and real couplings. -/
theorem p2N_QT_pos {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (t : ℝ)
    (ht : 0 ≤ t) : 0 < p2N_QT N t (p2N_y K) := by
  rw [p2N_QT, p2N_Q]
  have h0 : ∀ S : Finset (p2A_TorusSite N),
      0 ≤ t ^ S.card * ∏ i, p2N_y K i ^ p2N_pi (p2N_tu N) S i := fun S ↦
    mul_nonneg (pow_nonneg ht _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Real.exp_pos _).le _)
  refine Finset.sum_pos' (fun S _ ↦ h0 S) ⟨∅, Finset.empty_mem_powerset _, ?_⟩
  simp [p2N_pi_empty]

/-- `Q_V(t, 𝐲)` at real couplings `K_i ≥ 0` is a Lee--Yang polynomial of degree `V`. -/
theorem p2N_isLeeYang {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) : anisoBS_IsLeeYangPoly (p2N_QR N K) (∏ i, N i) := by
  obtain ⟨h1, h2⟩ := p2N_QT_reflect N (p2N_y K)
  refine ⟨p2N_Q_coeff_zero _ _ _, fun k ↦ ?_, h1, h2, fun z hz ↦ ?_⟩
  · rw [p2N_QR, p2N_QT, p2N_Q_coeff]
    exact Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (Real.exp_pos _).le _
  · obtain ⟨h3, h4⟩ := p2N_lee_yang N (p2N_y K) (p2N_y_mem K hK)
    have h5 : aeval z (p2N_QR N K) = p2N_QT N z fun i ↦ (p2N_y K i : ℂ) := by
      rw [aeval_def, ← eval_map, p2N_QR, p2N_QT_map, p2N_QT_eval]
      rfl
    rw [h5, ← h4]
    exact h3 _ fun _ ↦ hz

/-- The zeros are the roots over `ℂ` of `Q_V(t, 𝐲)`. -/
theorem p2N_zeros_eq {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) :
    p2N_zeros N K = (p2N_QT N (X : ℂ[X]) fun i ↦ C ((p2N_y K i : ℝ) : ℂ)).roots := by
  rw [p2N_zeros, aroots, p2N_QR, p2N_QT_map]
  rfl

/-- There are `V` zeros. -/
theorem p2N_zeros_card {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) :
    Multiset.card (p2N_zeros N K) = ∏ i, N i := by
  rw [p2N_zeros, IsAlgClosed.card_aroots_eq_natDegree]
  exact (p2N_QT_reciprocal N (p2N_y K)).2.1

/-- The zeros of `Q_V(t, 𝐲)` at real couplings `K_i ≥ 0`: there are `V`, all on the unit circle,
none equal to one; `λ = (2 + r + r⁻¹)/4` lies in `[0, 1)`. -/
theorem p2N_zeros_circle {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) :
    Multiset.card (p2N_zeros N K) = ∏ i, N i ∧
      ∀ r ∈ p2N_zeros N K, ‖r‖ = 1 ∧ r ≠ 1 ∧ (exAH_fold r : ℂ) = (2 + r + r⁻¹) / 4 ∧
        exAH_fold r ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨p2N_zeros_card N K, fun r hr ↦ ?_⟩
  have hLY := p2N_isLeeYang N K hK
  obtain ⟨c, hc, hP⟩ := anisoBS_poly_exists_roots hLY
  have hr1 : ((p2N_QR N K).map (algebraMap ℝ ℂ)).eval r = 0 := (mem_roots'.1 hr).2
  have hnorm : ‖r‖ = 1 := by
    rw [hP, eval_prod] at hr1
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hr1
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hi
    have h1 := congrArg norm (sub_eq_zero.1 hi)
    rw [norm_one, norm_mul, hc, one_mul] at h1
    exact h1.symm
  have hne : r ≠ 1 := by
    rintro rfl
    have h1 : (((p2N_QR N K).eval 1 : ℝ) : ℂ) = 0 := by
      rw [← hr1, eval_map, ← aeval_def, ← Complex.ofReal_one, ← Complex.coe_algebraMap,
        aeval_algebraMap_apply]
      rfl
    rw [Complex.ofReal_eq_zero, p2N_QR, p2N_QT_eval] at h1
    exact (p2N_QT_pos N K 1 zero_le_one).ne' h1
  obtain ⟨-, h2, -, h3, -⟩ := p2E_fold_circle r hnorm
  exact ⟨hnorm, hne, h2, h3, p2E_fold_lt_one r hnorm hne⟩

/-! ### The moments (G.18) -/

/-- `V > 0` as a real number. -/
theorem p2N_vol_real {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (0 : ℝ) < ((∏ i, N i : ℕ) : ℝ) :=
  Nat.cast_pos.2 (p2N_vol_pos N)

/-- Integrals against `p2N_nu` are averages over the folded zeros. -/
theorem p2N_integral_nu {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (f : ℝ → ℝ) :
    ∫ l, f l ∂(p2N_nu N K) =
      ((p2N_zeros N K).map fun r ↦ f (exAH_fold r)).sum / ((∏ i, N i : ℕ) : ℝ) := by
  rw [p2N_nu, integral_smul_measure, (exAH_multiset_dirac_integral _ f).2, Multiset.map_map]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, Function.comp_def]
  rw [div_eq_inv_mul]

/-- The moments of the folded zeros are `2 C_{V,n}(𝐲)/4^n`. -/
theorem p2N_mom_eq_CV {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (n : ℕ) (hn : 1 ≤ n) :
    p2N_mom N K n = 2 * MvPolynomial.aeval (p2N_y K) (p2N_CV N n) / 4 ^ n := by
  have h1 := (p2N_CV_roots N (fun i ↦ ((p2N_y K i : ℝ) : ℂ)) (IsAlgClosed.splits _) n hn).2
  rw [← p2N_zeros_eq] at h1
  have h2 : MvPolynomial.aeval (fun i ↦ ((p2N_y K i : ℝ) : ℂ)) (p2N_CV N n) =
      ((MvPolynomial.aeval (p2N_y K) (p2N_CV N n) : ℝ) : ℂ) := by
    have h3 := MvPolynomial.aeval_algebraMap_apply (A := ℝ) ℂ (p2N_y K) (p2N_CV N n)
    exact h3
  have h4 : ((p2N_zeros N K).map fun r ↦ (2 + r + r⁻¹) ^ n) =
      (p2N_zeros N K).map fun r ↦ (4 : ℂ) ^ n * ((exAH_fold r ^ n : ℝ) : ℂ) := by
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    rw [Complex.ofReal_pow, ((p2N_zeros_circle N K hK).2 r hr).2.2.1, ← mul_pow]
    congr 1
    ring
  rw [h2, h4, Multiset.sum_map_mul_left] at h1
  have h5 : ((p2N_zeros N K).map fun r ↦ ((exAH_fold r ^ n : ℝ) : ℂ)).sum =
      ((((p2N_zeros N K).map fun r ↦ exAH_fold r ^ n).sum : ℝ) : ℂ) := by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
    rfl
  rw [h5] at h1
  have h6 : MvPolynomial.aeval (p2N_y K) (p2N_CV N n) = (2 * ((∏ i, N i : ℕ) : ℝ))⁻¹ *
      (4 ^ n * ((p2N_zeros N K).map fun r ↦ exAH_fold r ^ n).sum) := by
    apply Complex.ofReal_injective
    rw [h1, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  have hV := (p2N_vol_real N).ne'
  rw [h6, p2N_mom]
  field_simp

/-- (Appendix G l.149-151) "The coefficients `m_{V,n} = 2 C_{V,n}/4^n` for `n ≥ 1` are moments of a
probability measure on `[0, 1]`", `0 < y_i ≤ 1`: the measure is `p2N_nu N K`, the empirical measure
of the folded zeros. -/
theorem p2N_moment_measure {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) :
    IsProbabilityMeasure (p2N_nu N K) ∧ p2N_nu N K (Set.Icc 0 1)ᶜ = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * MvPolynomial.aeval (p2N_y K) (p2N_CV N n) / 4 ^ n = ∫ l, l ^ n ∂(p2N_nu N K)) ∧
      ∀ n : ℕ, p2N_mom N K n = ∫ l, l ^ n ∂(p2N_nu N K) := by
  have hmom : ∀ n : ℕ, p2N_mom N K n = ∫ l, l ^ n ∂(p2N_nu N K) := by
    intro n
    rw [p2N_integral_nu N K fun l ↦ l ^ n, p2N_mom]
  refine ⟨⟨?_⟩, ?_, fun n hn ↦ ?_, hmom⟩
  · rw [p2N_nu, _root_.smul_apply, exAH_multiset_dirac_univ, Multiset.card_map, p2N_zeros_card,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (p2N_vol_pos N).ne') (ENNReal.natCast_ne_top _)
  · rw [p2N_nu, _root_.smul_apply, exAH_multiset_dirac_null _ _ measurableSet_Icc.compl, smul_zero]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have h := ((p2N_zeros_circle N K hK).2 r hr).2.2.2
    exact fun h1 ↦ h1 ⟨h.1, h.2.le⟩
  · rw [← hmom, p2N_mom_eq_CV N K hK n hn]

/-! ### The magnetization and the uniform bound (G.19) -/

/-- `4η = 1/cosh² h`. -/
theorem p2N_four_eta (h : ℝ) : 4 * p2N_eta h = 1 / Real.cosh h ^ 2 := by
  rw [p2N_eta]
  have := Real.cosh_pos h
  field_simp

/-- `P(t)² = ∏_r ((1 + t)² - 4 λ_r t)` for `Q_V(t, 𝐲)` at real couplings, `t` real. -/
theorem p2N_QT_sq {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (t : ℝ) :
    p2N_QT N t (p2N_y K) ^ 2 =
      ((p2N_zeros N K).map fun r ↦ (1 + t) ^ 2 - 4 * exAH_fold r * t).prod := by
  obtain ⟨hm, -, h0, -⟩ := p2N_QT_reciprocal N fun i ↦ ((p2N_y K i : ℝ) : ℂ)
  have h1 := p2N_sq_roots _ hm h0 (p2N_QT_field N _) (IsAlgClosed.splits _) (t : ℂ)
  rw [← p2N_zeros_eq, p2N_QT_eval] at h1
  have h2 : p2N_QT N (t : ℂ) (fun i ↦ ((p2N_y K i : ℝ) : ℂ)) =
      ((p2N_QT N t (p2N_y K) : ℝ) : ℂ) := (p2N_Q_map _ _ Complex.ofRealHom _ _).symm
  have h3 : ((p2N_zeros N K).map fun r ↦ (1 + (t : ℂ)) ^ 2 - (2 + r + r⁻¹) * t) =
      (p2N_zeros N K).map fun r ↦ (((1 + t) ^ 2 - 4 * exAH_fold r * t : ℝ) : ℂ) := by
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    push_cast
    rw [((p2N_zeros_circle N K hK).2 r hr).2.2.1]
    ring
  have h5 : ((p2N_zeros N K).map fun r ↦ (((1 + t) ^ 2 - 4 * exAH_fold r * t : ℝ) : ℂ)).prod =
      ((((p2N_zeros N K).map fun r ↦ (1 + t) ^ 2 - 4 * exAH_fold r * t).prod : ℝ) : ℂ) := by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
    rfl
  rw [h2, h3, h5, ← Complex.ofReal_pow] at h1
  exact Complex.ofReal_injective h1

/-- `1 - λ/cosh² h > 0` for the folded zeros. -/
theorem p2N_factor_pos {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    ∀ r ∈ p2N_zeros N K, 0 < 1 - exAH_fold r / Real.cosh h ^ 2 := by
  intro r hr
  obtain ⟨h0, h1⟩ := ((p2N_zeros_circle N K hK).2 r hr).2.2.2
  obtain ⟨h2, h3⟩ := p2E_sech_sq_mem h
  rw [div_eq_mul_one_div]
  nlinarith

/-- `V⁻¹ log Z_V = log(2 cosh h) + Σ K_i + (2V)⁻¹ Σ_r log(1 - λ_r/cosh² h)`. -/
theorem p2N_zero_log {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    p2N_psiT N K h = Real.log (2 * Real.cosh h) + ∑ i, K i +
      ((p2N_zeros N K).map fun r ↦ Real.log (1 - exAH_fold r / Real.cosh h ^ 2)).sum /
        (2 * ((∏ i, N i : ℕ) : ℝ)) := by
  have hV := p2N_vol_real N
  set V : ℝ := ((∏ i, N i : ℕ) : ℝ) with hVdef
  set t : ℝ := Real.exp (-2 * h) with ht
  have htpos : 0 < t := Real.exp_pos _
  have hQ := p2N_QT_pos N K t htpos.le
  have h1 : p2N_QT N t (p2N_y K) ^ 2 = ((1 + t) ^ 2) ^ (∏ i, N i) *
      ((p2N_zeros N K).map fun r ↦ 1 - exAH_fold r / Real.cosh h ^ 2).prod := by
    rw [p2N_QT_sq N K hK t, ← p2N_zeros_card N K, ← p2E_ms_prod_const_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ exAH_fold_factor h _)
  have h2 := exAH_log_multiset_prod
    ((p2N_zeros N K).map fun r ↦ 1 - exAH_fold r / Real.cosh h ^ 2) fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact p2N_factor_pos N K hK h r hr
  have h3 : 2 * Real.log (p2N_QT N t (p2N_y K)) = 2 * V * Real.log (1 + t) +
      ((p2N_zeros N K).map fun r ↦ Real.log (1 - exAH_fold r / Real.cosh h ^ 2)).sum := by
    have h4 := congrArg Real.log h1
    rw [Real.log_pow, Real.log_mul (by positivity) h2.1.ne', Real.log_pow, Real.log_pow, h2.2,
      Multiset.map_map] at h4
    simp only [Function.comp_def] at h4
    push_cast at h4 hVdef ⊢
    rw [hVdef]
    linear_combination h4
  rw [p2N_psiT, p2N_ZT_eq, Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp,
    ← exAH_log_two_cosh, ← hVdef, ← ht]
  generalize ((p2N_zeros N K).map fun r ↦
    Real.log (1 - exAH_fold r / Real.cosh h ^ 2)).sum = s at h3 ⊢
  field_simp
  linear_combination h3

/-- The derivative of the finite-volume pressure in the field is the magnetization per spin. -/
theorem p2N_hasDerivAt_psiT {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (h : ℝ) : HasDerivAt (p2N_psiT N K) (p2N_mag N K h) h := by
  have h1 := (magMF_hasDerivAt_log_sum (Finset.univ : Finset (Finset (p2A_TorusSite N)))
    ⟨∅, Finset.mem_univ _⟩ (fun S ↦ ∑ x : p2A_TorusSite N, spin S x)
    (fun S ↦ ∑ b : p2A_TorusSite N × Fin d,
      K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu N b.2))) h).div_const ((∏ i, N i : ℕ) : ℝ)
  have h2 : ∀ (h' : ℝ) (S : Finset (p2A_TorusSite N)),
      Real.exp (h' * (∑ x : p2A_TorusSite N, spin S x) + ∑ b : p2A_TorusSite N × Fin d,
        K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu N b.2))) = p2N_wT N K h' S := fun h' S ↦ by
    rw [p2N_wT, add_comm]
  simp only [h2] at h1
  exact h1

/-- `Z_V > 0`. -/
theorem p2N_ZT_pos {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) :
    0 < p2N_ZT N K h :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.mem_univ _⟩

/-- `|m_V| ≤ 1`. -/
theorem p2N_abs_mag_le {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) :
    |p2N_mag N K h| ≤ 1 := by
  have hV := p2N_vol_real N
  have hZ := p2N_ZT_pos N K h
  rw [p2N_mag, abs_div, abs_div, abs_of_pos hV, abs_of_pos hZ, div_le_one hV, div_le_iff₀ hZ,
    p2N_ZT, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  have hw : 0 < p2N_wT N K h S := Real.exp_pos _
  rw [abs_mul, abs_of_pos hw]
  refine mul_le_mul_of_nonneg_right ?_ hw.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ x : p2A_TorusSite N, |spin S x| = 1 := fun x ↦ by
    unfold spin
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const, Finset.card_univ, p2N_card_torus,
    nsmul_eq_mul, mul_one]

/-- The resolvent of the folded zeros as an integral. -/
theorem p2N_res_eq {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    ∫ l, (1 - 4 * p2N_eta h * l)⁻¹ ∂(p2N_nu N K) = 1 + ((p2N_zeros N K).map fun r ↦
      exAH_fold r / Real.cosh h ^ 2 / (1 - exAH_fold r / Real.cosh h ^ 2)).sum /
        ((∏ i, N i : ℕ) : ℝ) := by
  have hV := (p2N_vol_real N).ne'
  rw [p2N_integral_nu N K fun l ↦ (1 - 4 * p2N_eta h * l)⁻¹]
  have h1 : ((p2N_zeros N K).map fun r ↦ (1 - 4 * p2N_eta h * exAH_fold r)⁻¹) =
      (p2N_zeros N K).map fun r ↦ (1 - exAH_fold r / Real.cosh h ^ 2)⁻¹ :=
    Multiset.map_congr rfl fun r _ ↦ by rw [p2N_four_eta, one_div, inv_mul_eq_div]
  rw [h1, p2E_ms_inv_eq (p2N_zeros N K) (fun r ↦ exAH_fold r / Real.cosh h ^ 2)
    fun r hr ↦ (p2N_factor_pos N K hK h r hr).ne', p2N_zeros_card, add_div, div_self hV]

/-- `∂_h ψ_V = tanh h ∫ dν(λ)/(1 - wλ)`. -/
theorem p2N_hasDerivAt_res {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    HasDerivAt (p2N_psiT N K)
      (Real.tanh h * ∫ l, (1 - 4 * p2N_eta h * l)⁻¹ ∂(p2N_nu N K)) h := by
  have hV := (p2N_vol_real N).ne'
  rw [show p2N_psiT N K = _ from funext (p2N_zero_log N K hK)]
  have h1 : HasDerivAt (fun h' : ℝ ↦ Real.log (2 * Real.cosh h')) (Real.tanh h) h := by
    have h0 := ((Real.hasDerivAt_cosh h).const_mul 2).log (by positivity)
    refine h0.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_pos h
    field_simp
  have h2 := p2E_ms_hasDerivAt (p2N_zeros N K)
    (fun r (x : ℝ) ↦ Real.log (1 - exAH_fold r / Real.cosh x ^ 2))
    (fun r ↦ 2 * Real.tanh h * (exAH_fold r / Real.cosh h ^ 2) /
      (1 - exAH_fold r / Real.cosh h ^ 2)) h
    (fun r hr ↦ p2E_hasDerivAt_log_factor _ h (p2N_factor_pos N K hK h r hr))
  have h3 := (h1.add_const (∑ i, K i)).fun_add (h2.div_const (2 * ((∏ i, N i : ℕ) : ℝ)))
  refine h3.congr_deriv ?_
  have h4 : ((p2N_zeros N K).map fun r ↦ 2 * Real.tanh h * (exAH_fold r / Real.cosh h ^ 2) /
      (1 - exAH_fold r / Real.cosh h ^ 2)) =
      (p2N_zeros N K).map fun r ↦ 2 * Real.tanh h *
        (exAH_fold r / Real.cosh h ^ 2 / (1 - exAH_fold r / Real.cosh h ^ 2)) :=
    Multiset.map_congr rfl fun r _ ↦ mul_div_assoc _ _ _
  rw [h4, Multiset.sum_map_mul_left, p2N_res_eq N K hK h]
  field_simp

/-- (Appendix G l.151-155) "Differentiating the finite-volume pressure at `h > 0` gives the integral
representation of the magnetization in (eq:moment-resolvent)": with `w = 4η = 1/cosh² h`,
`m_V(h) = ∂_h ψ_V = tanh h ∫ dν(λ)/(1 - wλ)`, at every real `h`. "The magnetization per spin is
again bounded above by one"; hence `∫ dν(λ)/(1 - wλ) ≤ 1/√(1 - w)` for `h > 0`. -/
theorem p2N_magnetization {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    HasDerivAt (p2N_psiT N K) (p2N_mag N K h) h ∧
      p2N_mag N K h = Real.tanh h * ∫ l, (1 - 4 * p2N_eta h * l)⁻¹ ∂(p2N_nu N K) ∧
      |p2N_mag N K h| ≤ 1 ∧
      (0 < h → ∫ l, (1 - 4 * p2N_eta h * l)⁻¹ ∂(p2N_nu N K) ≤
        1 / Real.sqrt (1 - 4 * p2N_eta h)) := by
  have h1 := p2N_hasDerivAt_psiT N K h
  have h2 : p2N_mag N K h = Real.tanh h * ∫ l, (1 - 4 * p2N_eta h * l)⁻¹ ∂(p2N_nu N K) :=
    h1.unique (p2N_hasDerivAt_res N K hK h)
  have h3 := p2N_abs_mag_le N K h
  refine ⟨h1, h2, h3, fun hh ↦ ?_⟩
  have h4 := p2E_tanh_eq_sqrt h hh.le
  have hpos : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  rw [← p2N_four_eta] at h4
  rw [← h4, le_div_iff₀ hpos, mul_comm, ← h2]
  exact (abs_le.1 h3).2

/-- (Appendix G l.155-156), (eq:moment-bound) "uniformly in the couplings":
`0 ≤ m_{V,n} ≤ 1/√(n+1)` for all couplings `K_i ≥ 0`, all side lengths and all `n`. -/
theorem p2N_moment_bound {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (n : ℕ) :
    0 ≤ p2N_mom N K n ∧ p2N_mom N K n ≤ 1 / Real.sqrt (n + 1) := by
  have hV := p2N_vol_real N
  have h0 : 0 ≤ p2N_mom N K n := by
    refine div_nonneg (Multiset.sum_nonneg fun x hx ↦ ?_) hV.le
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact pow_nonneg ((p2N_zeros_circle N K hK).2 r hr).2.2.2.1 n
  refine ⟨h0, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2N_mom]
    simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, p2N_zeros_card,
      nsmul_eq_mul, mul_one]
    rw [div_self hV.ne']
    norm_num
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hw0 : 0 < (n : ℝ) / (n + 1) := by positivity
    have hw1 : (n : ℝ) / (n + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    obtain ⟨h, hh, hcosh⟩ := p2E_exists_field _ hw0 hw1.le
    have hh0 : 0 < h := by
      rcases hh.eq_or_lt with h1 | h1
      · rw [← h1, Real.cosh_zero, one_pow, div_one] at hcosh
        exact absurd hcosh.symm hw1.ne
      · exact h1
    have h1 := (p2N_magnetization N K hK h).2.2.2 hh0
    rw [p2N_integral_nu N K fun l ↦ (1 - 4 * p2N_eta h * l)⁻¹] at h1
    rw [p2N_four_eta, hcosh] at h1
    have h2 : p2N_mom N K n ≤ 1 / ((n : ℝ) + 1) *
        (((p2N_zeros N K).map fun r ↦ (1 - (n : ℝ) / (n + 1) * exAH_fold r)⁻¹).sum /
          ((∏ i, N i : ℕ) : ℝ)) := by
      rw [p2N_mom, ← mul_div_assoc, ← Multiset.sum_map_mul_left]
      refine div_le_div_of_nonneg_right (Multiset.sum_map_le_sum_map _ _ fun r hr ↦ ?_) hV.le
      obtain ⟨h3, h4⟩ := ((p2N_zeros_circle N K hK).2 r hr).2.2.2
      refine (p2F_pow_le_kernel n _ h3 h4.le).2.trans (le_of_eq ?_)
      rw [← div_div, div_eq_mul_inv (1 / ((n : ℝ) + 1))]
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
    rw [div_mul_div_comm, one_mul]
    exact p2F_uniform_value n

/-- The value of an integer polynomial through `ℚ[𝐲]`. -/
theorem p2N_aeval_toQ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A] (y : Fin d → A)
    (P : MvPolynomial (Fin d) ℤ) : MvPolynomial.aeval y (p2N_toQ d P) = p2N_ev y P := by
  rw [p2N_ev, MvPolynomial.aeval_def, MvPolynomial.aeval_def, p2N_toQ, MvPolynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- `m_{V,n} = 2 C_n^{(d)}(𝐲)/4^n` as soon as all sides are at least `2n`. -/
theorem p2N_mom_stable {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (n : ℕ) (hn : 1 ≤ n) (hN : ∀ i, 2 * n ≤ N i) :
    p2N_mom N K n = 2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n := by
  rw [p2N_mom_eq_CV N K hK n hn, ← (p2N_directional_C N n hn hN).2.1, p2N_aeval_toQ]

/-- (Appendix G l.157) "The bound passes to `m_n = 2 C_n^{(d)}/4^n`": `0 ≤ m_n ≤ 1/√(n+1)` for
`n ≥ 1` and all `K_i ≥ 0`. -/
theorem p2N_moment_limit_bound {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (n : ℕ)
    (hn : 1 ≤ n) :
    0 ≤ 2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n ∧
      2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n ≤ 1 / Real.sqrt (n + 1) := by
  rw [← p2N_mom_stable (fun _ : Fin d ↦ 2 * n + 1) K hK n hn fun _ ↦ by omega]
  exact p2N_moment_bound _ K hK n

end Ising3D
