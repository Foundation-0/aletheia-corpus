import Ising.PaperII.Arithmetic.IsotropicCoefficients.Glue
import Ising.PaperII.Arithmetic.FoldedAlgebra.Euler

set_option autoImplicit false

/-!
# Paper II, stage P2O: Euler operators on the isotropic torus in dimension `d`

Source: Appendix H of the paper, l.188-204 (`appendices/H-four-dimensional-model.tex`). The paper
has `d = 4`; the statements are proved for the torus of any dimension with any side lengths `N_i ≥
1`, the edges being the `d V` bonds `(x, i) = {x, x + e_i}` (for `N_i ≥ 3` these are the edges of
the graph, and every vertex has degree `2d`, `p2O_degree_eight`).

* `p2O_euler_edges`: `y ∂_y Q = (d Σ θ_i - Σ_{{i,j}} θ_i θ_j) Q = ½ Σ_{{i,j}} (θ_i - θ_j)² Q` and
  `θ_i² Q = θ_i Q` (H.19); `p2O_euler_four` is the displayed identity for `d = 4`.
* `p2O_thermal_terms`: at `y = 1` each term of `(y ∂_y)^r Q` marks at most `2r` vertices in
  `∏_i (1 + t_i)` (first step of H.20).

The variables are those of stage P2C: `none` is `y`, `some i` is `t_i`; the operators `θ_j` are
`p2C_theta j`.
-/

open Polynomial

namespace Ising3D

variable {d : ℕ}

/-! ### The exponent `λ(T) = d|T| - e(T)` -/

/-- `Σ_i p_i(T)` in the indicator variables: `d Σ_x [x ∈ T] - Σ_{bonds} [x ∈ T][x + e ∈ T]`. -/
theorem p2O_ptot_cast (N : Fin d → ℕ) [∀ i, NeZero (N i)] (T : Finset (p2A_TorusSite N)) :
    (d : ℤ) * ∑ x : p2A_TorusSite N, (if x ∈ T then (1 : ℤ) else 0) -
      ∑ b : p2A_TorusSite N × Fin d, (if b.1 ∈ T then (1 : ℤ) else 0) *
        (if b.1 + p2N_tu N b.2 ∈ T then 1 else 0) = (p2O_ptot N T : ℤ) := by
  have h1 : ∑ x : p2A_TorusSite N, (if x ∈ T then (1 : ℤ) else 0) = (T.card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∀ i : Fin d, ∑ x : p2A_TorusSite N, (if x ∈ T then (1 : ℤ) else 0) *
      (if x + p2N_tu N i ∈ T then 1 else 0) = (p2N_ei (p2N_tu N) T i : ℤ) := by
    intro i
    have h3 : (T.filter fun x ↦ x + p2N_tu N i ∈ T) =
        Finset.univ.filter fun x ↦ x ∈ T ∧ x + p2N_tu N i ∈ T := by
      ext x
      simp
    rw [p2N_ei, h3, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp_all
  rw [h1, Fintype.sum_prod_type_right, Finset.sum_congr rfl fun i _ ↦ h2 i, p2O_ptot,
    Nat.cast_sum]
  have h4 : ∀ i ∈ (Finset.univ : Finset (Fin d)), ((p2N_pi (p2N_tu N) T i : ℕ) : ℤ) =
      (T.card : ℤ) - (p2N_ei (p2N_tu N) T i : ℤ) := fun i _ ↦ by
    have h5 : p2N_ei (p2N_tu N) T i ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [p2N_pi, Nat.cast_sub h5]
  rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The number of bonds between `T` and its complement is `2 Σ_i p_i(T)`. -/
theorem p2O_cut_eq (N : Fin d → ℕ) [∀ i, NeZero (N i)] (T : Finset (p2A_TorusSite N)) :
    ∑ b : p2A_TorusSite N × Fin d, ((if b.1 ∈ T then (1 : ℤ) else 0) -
      (if b.1 + p2N_tu N b.2 ∈ T then 1 else 0)) ^ 2 = 2 * (p2O_ptot N T : ℤ) := by
  rw [Fintype.sum_prod_type_right, p2O_ptot, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := p2O_glue_boundary N T i
  have h1 : ∑ x : p2A_TorusSite N, ((if x ∈ T then (1 : ℤ) else 0) -
      (if x + p2N_tu N i ∈ T then 1 else 0)) ^ 2 = ((Finset.univ.filter
        fun x : p2A_TorusSite N ↦ ¬(x ∈ T ↔ x + p2N_tu N i ∈ T)).card : ℤ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : x ∈ T <;> by_cases h2 : x + p2N_tu N i ∈ T <;> simp [h1, h2]
  dsimp only
  rw [h1, h]
  push_cast
  ring

/-- `Σ_i p_i` is a polynomial of degree at most two in the indicator variables. -/
theorem p2O_ptot_mem (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (fun T ↦ (p2O_ptot N T : ℤ)) ∈ p2C_subPoly (p2A_TorusSite N) 2 := by
  have h : (fun T ↦ (p2O_ptot N T : ℤ)) = (d : ℤ) • ∑ x : p2A_TorusSite N, p2C_ind {x} -
      ∑ b : p2A_TorusSite N × Fin d, p2C_ind {b.1, b.1 + p2N_tu N b.2} := by
    funext T
    rw [← p2O_ptot_cast]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, p2C_ind,
      Finset.singleton_subset_iff, Finset.insert_subset_iff, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp_all
  rw [h]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ ↦ p2C_ind_mem _ 2 (by simp)))
    (Submodule.sum_mem _ fun b _ ↦ p2C_ind_mem _ 2 Finset.card_le_two)

/-! ### Eigenvalues of the operators on monomials -/

/-- A monomial whose exponents of the fugacities are the indicator of `T` is an eigenvector of
`d Σ θ_i - Σ θ_i θ_j` with eigenvalue `Σ_i p_i(T)`. -/
theorem p2O_Eig_opA (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : Option (p2A_TorusSite N) →₀ ℕ)
    (T : Finset (p2A_TorusSite N)) (hm : ∀ x, (m (some x) : ℤ) = if x ∈ T then 1 else 0)
    (a : ℤ) : p2C_Eig (p2O_opA N) (p2O_ptot N T) (MvPolynomial.monomial m a) := by
  have h1 := p2C_Eig_nsmul (p2C_Eig_sum Finset.univ
    (fun x : p2A_TorusSite N ↦ p2C_theta (some x)) (fun x ↦ (m (some x) : ℤ))
    (MvPolynomial.monomial m a) fun x _ ↦ p2C_Eig_theta (some x) m a) d
  have h2 := p2C_Eig_sum Finset.univ
    (fun b : p2A_TorusSite N × Fin d ↦
      p2C_theta (some b.1) * p2C_theta (some (b.1 + p2N_tu N b.2)))
    (fun b ↦ (m (some b.1) : ℤ) * (m (some (b.1 + p2N_tu N b.2)) : ℤ))
    (MvPolynomial.monomial m a)
    fun b _ ↦ p2C_Eig_mul (p2C_Eig_theta _ m a) (p2C_Eig_theta _ m a)
  have h3 := p2C_Eig_sub h1 h2
  simp only [hm] at h3
  rw [p2O_ptot_cast] at h3
  exact h3

/-- A monomial whose exponents of the fugacities are the indicator of `T` is an eigenvector of
`Σ_{bonds} (θ_i - θ_j)²` with eigenvalue `2 Σ_i p_i(T)`. -/
theorem p2O_Eig_cut (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : Option (p2A_TorusSite N) →₀ ℕ)
    (T : Finset (p2A_TorusSite N)) (hm : ∀ x, (m (some x) : ℤ) = if x ∈ T then 1 else 0)
    (a : ℤ) :
    p2C_Eig (∑ b : p2A_TorusSite N × Fin d,
        (p2C_theta (some b.1) - p2C_theta (some (b.1 + p2N_tu N b.2))) ^ 2)
      (2 * (p2O_ptot N T : ℤ)) (MvPolynomial.monomial m a) := by
  have h := p2C_Eig_sum Finset.univ
    (fun b : p2A_TorusSite N × Fin d ↦
      (p2C_theta (some b.1) - p2C_theta (some (b.1 + p2N_tu N b.2))) ^ 2)
    (fun b ↦ ((m (some b.1) : ℤ) - (m (some (b.1 + p2N_tu N b.2)) : ℤ)) ^ 2)
    (MvPolynomial.monomial m a)
    fun b _ ↦ p2C_Eig_pow (p2C_Eig_sub (p2C_Eig_theta _ m a) (p2C_Eig_theta _ m a)) 2
  simp only [hm] at h
  rw [p2O_cut_eq] at h
  exact h

/-- `Q_V(𝐭, y, …, y)` as a sum of monomials. -/
theorem p2O_Qmv_eq (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    p2O_Qmv N = ∑ S : Finset (p2A_TorusSite N),
      MvPolynomial.monomial (p2C_vec S (p2O_ptot N S)) (1 : ℤ) :=
  Finset.sum_congr rfl fun S _ ↦ p2C_term_eq S _

/-- Setting all vertex fugacities equal to `t` gives the isotropic torus polynomial
`Q_V^{(d)}(t, y, …, y)`. -/
theorem p2O_diag_Qmv (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    p2C_diag (p2A_TorusSite N) (p2O_Qmv N) = p2O_Qiso N := by
  rw [p2O_Qmv, p2O_Qiso, p2N_QT, p2N_Q, Finset.powerset_univ, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_pow, map_prod, p2C_diag_X_none, p2O_ptot, Finset.prod_pow_eq_pow_sum, mul_comm]
  simp only [p2C_diag_X_some, Finset.prod_const]

/-- The polynomial `Q_V(𝐭, y, …, y)` is multiaffine in the vertex fugacities. -/
theorem p2O_Qmv_multiaffine (N : Fin d → ℕ) [∀ i, NeZero (N i)] : p2C_Multiaffine (p2O_Qmv N) := by
  rw [p2O_Qmv_eq]
  exact p2C_multiaffine_sum _

/-! ### The Euler-edge identity (H.19) -/

/-- **The four-dimensional analogue of (eq:euler-edges)** (Appendix H l.189-199), in dimension `d`:
"since `θ_i² Q = θ_i Q`", `y ∂_y Q = (d Σ_i θ_i - Σ_{{i,j} ∈ E_G} θ_i θ_j) Q = ½ Σ_{{i,j} ∈ E_G}
(θ_i - θ_j)² Q` for `Q = Q_V^{(d)}(𝐭, y, …, y)`; "the first equality counts `d|S| - e_G(S)` on each
monomial". The second equality is stated after multiplication by two. -/
theorem p2O_euler_edges (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (∀ x : p2A_TorusSite N, (p2C_theta (some x) ^ 2) (p2O_Qmv N) =
      p2C_theta (some x) (p2O_Qmv N)) ∧
      p2C_theta none (p2O_Qmv N) = p2O_opA N (p2O_Qmv N) ∧
      2 • p2C_theta none (p2O_Qmv N) =
        (∑ b : p2A_TorusSite N × Fin d,
          (p2C_theta (some b.1) - p2C_theta (some (b.1 + p2N_tu N b.2))) ^ 2) (p2O_Qmv N) := by
  refine ⟨fun x ↦ p2C_theta_sq _ (p2O_Qmv_multiaffine N) x, ?_, ?_⟩
  · rw [p2O_Qmv_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h1 : p2C_theta none (MvPolynomial.monomial (p2C_vec S (p2O_ptot N S)) (1 : ℤ)) = _ :=
      p2C_Eig_theta none _ 1
    have h2 : p2O_opA N (MvPolynomial.monomial (p2C_vec S (p2O_ptot N S)) (1 : ℤ)) = _ :=
      p2O_Eig_opA N _ S (p2C_vec_indicator S _) 1
    rw [h1, h2, p2C_vec_none]
  · rw [p2O_Qmv_eq, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h1 : p2C_theta none (MvPolynomial.monomial (p2C_vec S (p2O_ptot N S)) (1 : ℤ)) = _ :=
      p2C_Eig_theta none _ 1
    have h2 : (∑ b : p2A_TorusSite N × Fin d,
        (p2C_theta (some b.1) - p2C_theta (some (b.1 + p2N_tu N b.2))) ^ 2)
        (MvPolynomial.monomial (p2C_vec S (p2O_ptot N S)) (1 : ℤ)) = _ :=
      p2O_Eig_cut N _ S (p2C_vec_indicator S _) 1
    rw [h1, h2, p2C_vec_none, two_nsmul, two_mul, add_smul]

/-- "Each vertex has degree eight" (Appendix H l.192): on a four-dimensional torus with sides at
least three. -/
theorem p2O_degree_eight (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 3 ≤ N i)
    (o : p2A_TorusSite N) : (p2G_stepGraph (p2N_tu N)).degree o = 8 :=
  p2G_step_degree (p2N_tu N) (p2G_torus_steps N hN).1 (p2G_torus_steps N hN).2 o

/-- **The displayed identity (Appendix H l.194-198)** for `d = 4`, written out: `y ∂_y Q = 4 Σ_i θ_i
Q - Σ_{{i,j}} θ_i θ_j Q` and `2 y ∂_y Q = Σ_{{i,j}} (θ_i - θ_j)² Q`, where `Q` is the isotropic
polynomial of the four-dimensional torus, whose value at `t_i = t` is `Q_V^{(4)}(t, y, y, y, y)`. -/
theorem p2O_euler_four (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    p2C_theta none (p2O_Qmv N) =
        4 • ∑ x : p2A_TorusSite N, p2C_theta (some x) (p2O_Qmv N) -
          ∑ b : p2A_TorusSite N × Fin 4,
            p2C_theta (some b.1) (p2C_theta (some (b.1 + p2N_tu N b.2)) (p2O_Qmv N)) ∧
      2 • p2C_theta none (p2O_Qmv N) =
        ∑ b : p2A_TorusSite N × Fin 4,
          ((p2C_theta (some b.1) - p2C_theta (some (b.1 + p2N_tu N b.2))) ^ 2) (p2O_Qmv N) ∧
      p2C_diag (p2A_TorusSite N) (p2O_Qmv N) =
        p2N_QT N (X : (ℤ[X])[X]) fun _ ↦ C X := by
  obtain ⟨-, h1, h2⟩ := p2O_euler_edges N
  refine ⟨?_, ?_, p2O_diag_Qmv N⟩
  · rw [h1, p2O_opA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    rfl
  · rw [h2, LinearMap.sum_apply]

/-! ### Derivatives at `y = 1` (first step of H.20) -/

/-- **(Appendix H l.199-201)** "At `y = 1`, each term in the `r`th Euler derivative marks at most
`2r` vertices in `∏_i (1 + t_i)`": `(y ∂_y)^r Q |_{y=1}` is an integer combination of the
polynomials `∏_{i ∈ S} t_i ∏_{i ∉ S} (1 + t_i)` with `|S| ≤ 2r`. At equal fugacities these are
`t^{|S|} (1 + t)^{V - |S|}`. -/
theorem p2O_thermal_terms (N : Fin d → ℕ) [∀ i, NeZero (N i)] (r : ℕ) :
    ∃ c : Finset (p2A_TorusSite N) → ℤ, (∀ S, 2 * r < S.card → c S = 0) ∧
      p2C_yOne (p2A_TorusSite N) ((p2C_theta none ^ r) (p2O_Qmv N)) =
        ∑ S : Finset (p2A_TorusSite N), c S •
          ((∏ i ∈ S, MvPolynomial.X (some i)) * ∏ i ∈ Sᶜ, (1 + MvPolynomial.X (some i))) := by
  obtain ⟨c, hc, hcg⟩ := p2C_subPoly_coeffs (p2C_subPoly_pow (p2O_ptot_mem N) r)
  refine ⟨c, hc, ?_⟩
  have h1 : p2C_yOne (p2A_TorusSite N) ((p2C_theta none ^ r) (p2O_Qmv N)) =
      ∑ T : Finset (p2A_TorusSite N), ((p2O_ptot N T : ℤ) ^ r) •
        ∏ i ∈ T, (MvPolynomial.X (some i) : MvPolynomial (Option (p2A_TorusSite N)) ℤ) := by
    rw [p2O_Qmv_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have h2 : (p2C_theta none ^ r) (MvPolynomial.monomial (p2C_vec T (p2O_ptot N T))
        (1 : ℤ)) = _ := p2C_Eig_pow (p2C_Eig_theta none _ 1) r
    rw [h2, map_zsmul, p2C_vec_none, p2C_yOne_monomial, ← p2C_term_eq, pow_zero, one_mul]
  rw [h1]
  have h2 : ∀ T : Finset (p2A_TorusSite N), (p2O_ptot N T : ℤ) ^ r =
      ∑ U, c U * (if U ⊆ T then 1 else 0) := fun T ↦ by
    have h := hcg T
    rwa [Pi.pow_apply] at h
  simp only [h2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← p2C_sum_superset, Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs <;> simp

end Ising3D
