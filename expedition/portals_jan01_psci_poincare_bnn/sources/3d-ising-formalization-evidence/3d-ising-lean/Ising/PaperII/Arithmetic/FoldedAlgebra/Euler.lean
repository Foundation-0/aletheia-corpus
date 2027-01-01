import Ising.PaperII.Arithmetic.FoldedAlgebra.Definitions
import Ising.PaperII.Moments.Tori.Partition

/-!
# Stage P2C: the Euler operators in the paper's proof of Theorem `thm:integrality`

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 432-472 (audit S4.44-S4.46). The
vertex fugacities are the variables `some i` of `MvPolynomial (Option (InfraSite L)) ℤ`, the
variable `none` is `y`; `θ_i = p2C_theta (some i)`, `y ∂_y = p2C_theta none`.

* `p2C_diag_Qmv`: setting all the fugacities equal to `t` in `Q_V(𝐭, y)` gives the library's
  torus polynomial `exAH_Q L`.
* `p2C_euler_edges` (audit S4.44, eq:euler-edges):
  `y ∂_y Q_V = ½ Σ_{bonds} (θ_i - θ_j)² Q_V = (3 Σ_i θ_i - Σ_{bonds} θ_i θ_j) Q_V`.
* `p2C_thermal_iteration` (audit S4.45, eq:thermal-iteration): `A` commutes with `y ∂_y`,
  `Q_V(𝐭, 1) = ∏_i (1 + t_i)`, and `(y ∂_y)^r Q_V |_{y=1} = A^r ∏_i (1 + t_i)`.
* Audit S4.46: `p2C_theta_sq` (`θ_i² = θ_i` on multiaffine polynomials), `p2C_opA_pow_terms`
  (on multiaffine polynomials `A^r` is an integer combination of the `∏_{i ∈ S} θ_i` with
  `|S| ≤ 2r`), `p2C_thetaProd_independent` (`(∏_{i ∈ S} θ_i) ∏_i (1 + t_i)` at `t_i = t` is
  `t^{|S|} (1 + t)^{V - |S|}`, that is `p^{|S|} (1 + t)^V`), `p2C_thermal_degree` (the
  derivative of eq:thermal-iteration divided by `(1 + t)^V` is a polynomial in `p = t/(1 + t)`
  of degree at most `2r`), `p2C_euler_identity` (`y^r ∂_y^r = ∏_{j<r} (y ∂_y - j)`),
  `p2C_taylor_degree` (the coefficient of `(y - 1)^r` in `Q_V(t, y)/(1 + t)^V` is a polynomial
  in `p` of degree at most `2r`).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Eigenvectors of commuting operators -/

/-- `x` is an eigenvector of the endomorphism `T` with the integer eigenvalue `v`. -/
def p2C_Eig {M : Type*} [AddCommGroup M] (T : Module.End ℤ M) (v : ℤ) (x : M) : Prop :=
  T x = v • x

/-- A product of two operators with a common eigenvector. -/
theorem p2C_Eig_mul {M : Type*} [AddCommGroup M] {T T' : Module.End ℤ M} {v v' : ℤ} {x : M}
    (h : p2C_Eig T v x) (h' : p2C_Eig T' v' x) : p2C_Eig (T * T') (v * v') x := by
  change T (T' x) = (v * v') • x
  rw [h', map_zsmul, h, smul_smul, mul_comm]

/-- A difference of two operators with a common eigenvector. -/
theorem p2C_Eig_sub {M : Type*} [AddCommGroup M] {T T' : Module.End ℤ M} {v v' : ℤ} {x : M}
    (h : p2C_Eig T v x) (h' : p2C_Eig T' v' x) : p2C_Eig (T - T') (v - v') x := by
  change T x - T' x = (v - v') • x
  rw [h, h', sub_smul]

/-- A finite sum of operators with a common eigenvector. -/
theorem p2C_Eig_sum {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (T : ι → Module.End ℤ M) (v : ι → ℤ) (x : M) (h : ∀ i ∈ s, p2C_Eig (T i) (v i) x) :
    p2C_Eig (∑ i ∈ s, T i) (∑ i ∈ s, v i) x := by
  change (∑ i ∈ s, T i) x = (∑ i ∈ s, v i) • x
  rw [LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi

/-- A natural multiple of an operator with an eigenvector. -/
theorem p2C_Eig_nsmul {M : Type*} [AddCommGroup M] {T : Module.End ℤ M} {v : ℤ} {x : M}
    (h : p2C_Eig T v x) (n : ℕ) : p2C_Eig (n • T) (n * v) x := by
  change n • T x = ((n : ℤ) * v) • x
  rw [h, mul_smul, natCast_zsmul]

/-- A power of an operator with an eigenvector. -/
theorem p2C_Eig_pow {M : Type*} [AddCommGroup M] {T : Module.End ℤ M} {v : ℤ} {x : M}
    (h : p2C_Eig T v x) (r : ℕ) : p2C_Eig (T ^ r) (v ^ r) x := by
  induction r with
  | zero =>
    change x = (v ^ 0) • x
    rw [pow_zero, one_smul]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact p2C_Eig_mul ih h

/-- A monomial is an eigenvector of the Euler operator `θ_j`. -/
theorem p2C_Eig_theta {σ : Type*} (j : σ) (s : σ →₀ ℕ) (a : ℤ) :
    p2C_Eig (p2C_theta j) (s j) (MvPolynomial.monomial s a) :=
  p2C_theta_monomial j s a

/-- A monomial is an eigenvector of `∏_{j ∈ S} θ_j`, with eigenvalue the product of its
exponents of the variables of `S`. -/
theorem p2C_Eig_thetaProd {σ : Type*} (S : Finset σ) (s : σ →₀ ℕ) (a : ℤ) :
    p2C_Eig (p2C_thetaProd S) (∏ j ∈ S, (s j : ℤ)) (MvPolynomial.monomial s a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : p2C_thetaProd (∅ : Finset σ) = 1 := Finset.noncommProd_empty _ _
    rw [h, Finset.prod_empty]
    change MvPolynomial.monomial s a = (1 : ℤ) • MvPolynomial.monomial s a
    rw [one_smul]
  | insert j S hj ih =>
    have h : p2C_thetaProd (insert j S) = p2C_theta j * p2C_thetaProd S :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hj
    rw [h, Finset.prod_insert hj]
    exact p2C_Eig_mul (p2C_Eig_theta j s a) ih

/-- Two endomorphisms that agree on the monomials of the support of `F` agree on `F`. -/
theorem p2C_ext_on_support {σ : Type*} (A B : Module.End ℤ (MvPolynomial σ ℤ))
    (F : MvPolynomial σ ℤ)
    (h : ∀ m ∈ F.support, ∀ a : ℤ, A (MvPolynomial.monomial m a) =
      B (MvPolynomial.monomial m a)) : A F = B F := by
  have hF := F.support_sum_monomial_coeff
  calc A F = A (∑ v ∈ F.support, MvPolynomial.monomial v (F.coeff v)) := by
        rw [hF]
    _ = ∑ v ∈ F.support, A (MvPolynomial.monomial v (F.coeff v)) := map_sum _ _ _
    _ = ∑ v ∈ F.support, B (MvPolynomial.monomial v (F.coeff v)) :=
        Finset.sum_congr rfl fun m hm ↦ h m hm _
    _ = B (∑ v ∈ F.support, MvPolynomial.monomial v (F.coeff v)) :=
        (map_sum _ _ _).symm
    _ = B F := by rw [hF]

/-! ### The monomials `y^e ∏_{i ∈ S} t_i` -/

/-- The exponent vector of the monomial `y^e ∏_{i ∈ S} t_i`. -/
def p2C_vec {α : Type*} (S : Finset α) (e : ℕ) : Option α →₀ ℕ :=
  Finsupp.single none e + ∑ i ∈ S, Finsupp.single (some i) 1

/-- The exponent of `y` in `y^e ∏_{i ∈ S} t_i`. -/
theorem p2C_vec_none {α : Type*} (S : Finset α) (e : ℕ) : p2C_vec S e none = e := by
  classical
  simp [p2C_vec]

/-- The exponent of `t_i` in `y^e ∏_{i ∈ S} t_i`. -/
theorem p2C_vec_some {α : Type*} [DecidableEq α] (S : Finset α) (e : ℕ) (i : α) :
    p2C_vec S e (some i) = if i ∈ S then 1 else 0 := by
  simp [p2C_vec, Finsupp.single_apply]

/-- The monomial `y^e ∏_{i ∈ S} t_i` in terms of its exponent vector. -/
theorem p2C_term_eq {α : Type*} (S : Finset α) (e : ℕ) :
    (MvPolynomial.X none ^ e * ∏ i ∈ S, MvPolynomial.X (some i) : MvPolynomial (Option α) ℤ) =
      MvPolynomial.monomial (p2C_vec S e) 1 := by
  rw [p2C_vec, MvPolynomial.X_pow_eq_monomial, ← mul_one (1 : ℤ),
    ← MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_sum_one]
  rfl

/-! ### Functions of a subset that are polynomials of bounded degree in the indicators -/

/-- The indicator of the subsets that contain `U`: the monomial `∏_{i ∈ U} x_i` in the indicator
variables `x_i = [i ∈ T]`. -/
def p2C_ind {α : Type*} [DecidableEq α] (U : Finset α) : Finset α → ℤ :=
  fun T ↦ if U ⊆ T then 1 else 0

/-- The functions `T ↦ g(T)` of a subset that are integer combinations of the monomials
`∏_{i ∈ U} [i ∈ T]` with `|U| ≤ d`. -/
def p2C_subPoly (α : Type*) [DecidableEq α] (d : ℕ) : Submodule ℤ (Finset α → ℤ) :=
  Submodule.span ℤ {g | ∃ U : Finset α, U.card ≤ d ∧ g = p2C_ind U}

/-- The product of two indicator monomials. -/
theorem p2C_ind_mul {α : Type*} [DecidableEq α] (U U' : Finset α) :
    p2C_ind U * p2C_ind U' = p2C_ind (U ∪ U') := by
  funext T
  simp only [Pi.mul_apply, p2C_ind, Finset.union_subset_iff]
  split_ifs <;> simp_all

/-- An indicator monomial of a set with at most `d` elements. -/
theorem p2C_ind_mem {α : Type*} [DecidableEq α] (U : Finset α) (d : ℕ) (h : U.card ≤ d) :
    p2C_ind U ∈ p2C_subPoly α d :=
  Submodule.subset_span ⟨U, h, rfl⟩

/-- The degree bound can be relaxed. -/
theorem p2C_subPoly_mono {α : Type*} [DecidableEq α] {d e : ℕ} (h : d ≤ e) :
    p2C_subPoly α d ≤ p2C_subPoly α e :=
  Submodule.span_mono fun _ ⟨U, hU, hg⟩ ↦ ⟨U, hU.trans h, hg⟩

/-- Products add the degrees. -/
theorem p2C_subPoly_mul {α : Type*} [DecidableEq α] {d e : ℕ} {g h : Finset α → ℤ}
    (hg : g ∈ p2C_subPoly α d) (hh : h ∈ p2C_subPoly α e) : g * h ∈ p2C_subPoly α (d + e) := by
  have h1 := Submodule.mul_mem_mul hg hh
  rw [p2C_subPoly, p2C_subPoly, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨U, hU, rfl⟩, h, ⟨U', hU', rfl⟩, rfl⟩
  exact ⟨U ∪ U', (Finset.card_union_le U U').trans (add_le_add hU hU'), p2C_ind_mul U U'⟩

/-- The constant functions have degree zero. -/
theorem p2C_subPoly_const {α : Type*} [DecidableEq α] (n : ℤ) :
    (fun _ ↦ n : Finset α → ℤ) ∈ p2C_subPoly α 0 := by
  have h : (fun _ ↦ n : Finset α → ℤ) = n • p2C_ind (∅ : Finset α) := by
    funext T
    simp [p2C_ind]
  rw [h]
  exact Submodule.smul_mem _ _ (p2C_ind_mem ∅ 0 (by simp))

/-- Powers multiply the degree. -/
theorem p2C_subPoly_pow {α : Type*} [DecidableEq α] {d : ℕ} {g : Finset α → ℤ}
    (hg : g ∈ p2C_subPoly α d) (r : ℕ) : g ^ r ∈ p2C_subPoly α (d * r) := by
  induction r with
  | zero =>
    rw [pow_zero, mul_zero]
    exact p2C_subPoly_const 1
  | succ r ih =>
    rw [pow_succ, mul_add, mul_one]
    exact p2C_subPoly_mul ih hg

/-- The coefficients of a function of bounded degree: `g(T) = Σ_U c_U [U ⊆ T]` with `c_U = 0`
for `|U| > d`. -/
theorem p2C_subPoly_coeffs {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {g : Finset α → ℤ}
    (hg : g ∈ p2C_subPoly α d) :
    ∃ c : Finset α → ℤ, (∀ U, d < U.card → c U = 0) ∧
      ∀ T, g T = ∑ U, c U * (if U ⊆ T then 1 else 0) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨U, hU, rfl⟩ := hg
    refine ⟨fun U' ↦ if U' = U then 1 else 0, fun U' hU' ↦ ?_, fun T ↦ ?_⟩
    · have hne : U' ≠ U := by
        rintro rfl
        omega
      exact ite_eq_right hne
    · change (if U ⊆ T then (1 : ℤ) else 0) =
        ∑ U', (if U' = U then (1 : ℤ) else 0) * (if U' ⊆ T then 1 else 0)
      rw [Finset.sum_eq_single U (fun U' _ hne ↦ by rw [ite_eq_right hne, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ U) h), ite_eq_left rfl, one_mul]
  | zero => exact ⟨0, fun _ _ ↦ rfl, fun T ↦ by simp⟩
  | add g h _ _ ihg ihh =>
    obtain ⟨c, hc, hcg⟩ := ihg
    obtain ⟨c', hc', hch⟩ := ihh
    refine ⟨c + c', fun U hU ↦ ?_, fun T ↦ ?_⟩
    · rw [Pi.add_apply, hc U hU, hc' U hU, add_zero]
    · rw [Pi.add_apply, hcg T, hch T, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun U _ ↦ by rw [Pi.add_apply, add_mul]
  | smul a g _ ih =>
    obtain ⟨c, hc, hcg⟩ := ih
    refine ⟨a • c, fun U hU ↦ ?_, fun T ↦ ?_⟩
    · rw [Pi.smul_apply, hc U hU, smul_zero]
    · rw [Pi.smul_apply, hcg T, Finset.smul_sum]
      exact Finset.sum_congr rfl fun U _ ↦ by rw [Pi.smul_apply, smul_mul_assoc]

/-! ### Sums over the supersets of a set -/

/-- `Σ_{T ⊇ U} ∏_{i ∈ T} x_i = ∏_{i ∈ U} x_i ∏_{i ∉ U} (1 + x_i)`. -/
theorem p2C_sum_superset {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (x : α → R) (U : Finset α) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ U ⊆ T), ∏ i ∈ T, x i =
      (∏ i ∈ U, x i) * ∏ i ∈ Uᶜ, (1 + x i) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_nbij' (fun T ↦ T \ U) (fun W ↦ U ∪ W) ?_ ?_ ?_ ?_ ?_
  · intro T _
    rw [Finset.mem_powerset]
    intro i hi
    rw [Finset.mem_compl]
    exact (Finset.mem_sdiff.1 hi).2
  · intro W _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.subset_union_left⟩
  · intro T hT
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hT).2
  · intro W hW
    refine Finset.union_sdiff_cancel_left ?_
    rw [Finset.disjoint_left]
    intro i hi hiW
    exact Finset.mem_compl.1 (Finset.mem_powerset.1 hW hiW) hi
  · intro T hT
    rw [mul_comm, Finset.prod_sdiff (Finset.mem_filter.1 hT).2]

/-- The generating function of a function of a subset given in the indicator basis:
`Σ_T g(T) x^{|T|} = Σ_k (Σ_{|U| = k} c_U) x^k (1 + x)^{N - k}`, `N` the number of points. -/
theorem p2C_gen_subPoly {α A : Type*} [Fintype α] [DecidableEq α] [CommRing A]
    (c g : Finset α → ℤ) (hg : ∀ T, g T = ∑ U, c U * (if U ⊆ T then 1 else 0)) (x : A) :
    ∑ T : Finset α, (g T : A) * x ^ T.card =
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        ((∑ U : Finset α, if U.card = k then c U else 0 : ℤ) : A) * x ^ k *
          (1 + x) ^ (Fintype.card α - k) := by
  have hB : ∀ U : Finset α, ∑ T : Finset α, (if U ⊆ T then x ^ T.card else 0) =
      x ^ U.card * (1 + x) ^ (Fintype.card α - U.card) := by
    intro U
    have h := p2C_sum_superset (fun _ : α ↦ x) U
    simp only [Finset.prod_const, Finset.card_compl] at h
    rw [← h, Finset.sum_filter]
  calc ∑ T : Finset α, (g T : A) * x ^ T.card
      = ∑ T : Finset α, ∑ U : Finset α, (c U : A) * (if U ⊆ T then x ^ T.card else 0) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [hg T]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ U : Finset α, (c U : A) * (x ^ U.card * (1 + x) ^ (Fintype.card α - U.card)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [← Finset.mul_sum, hB]
    _ = _ := by
        have h2 : ∀ k ∈ Finset.range (Fintype.card α + 1),
            ((∑ U : Finset α, if U.card = k then c U else 0 : ℤ) : A) * x ^ k *
              (1 + x) ^ (Fintype.card α - k) =
            ∑ U : Finset α, if U.card = k then
              (c U : A) * (x ^ U.card * (1 + x) ^ (Fintype.card α - U.card)) else 0 := by
          intro k _
          push_cast
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          split_ifs with h
          · rw [h]
            ring
          · simp
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ U)))]

/-! ### The torus: the number `3|T| - e(T)` and the eigenvalues of `A` -/

/-- The integer `λ(T) = 3|T| - e(T)`: half the number of bonds of the torus between `T` and its
complement. -/
def p2C_lam (L : ℕ) (T : Finset (InfraSite L)) : ℤ :=
  3 * (T.card : ℤ) - ((exAH_torusBonds L T).card : ℤ)

/-- The exponent of `y` in the term of `T` is `λ(T)`. -/
theorem p2C_lam_cast (L : ℕ) (T : Finset (InfraSite L)) :
    ((3 * T.card - (exAH_torusBonds L T).card : ℕ) : ℤ) = p2C_lam L T := by
  rw [p2C_lam, Nat.cast_sub (exAH_torusBonds_card_le L T)]
  push_cast
  rfl

/-- `λ(T)` in the indicator variables: `3 Σ_x [x ∈ T] - Σ_{bonds} [x ∈ T][x + e ∈ T]`. -/
theorem p2C_lam_eq (L : ℕ) [NeZero L] (T : Finset (InfraSite L)) :
    3 * ∑ x : InfraSite L, (if x ∈ T then (1 : ℤ) else 0) -
      ∑ b : InfraSite L × Fin 3, (if b.1 ∈ T then (1 : ℤ) else 0) *
        (if b.1 + infraUnit L b.2 ∈ T then 1 else 0) = p2C_lam L T := by
  have h1 : ∑ x : InfraSite L, (if x ∈ T then (1 : ℤ) else 0) = (T.card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ b : InfraSite L × Fin 3, (if b.1 ∈ T then (1 : ℤ) else 0) *
      (if b.1 + infraUnit L b.2 ∈ T then 1 else 0) = ((exAH_torusBonds L T).card : ℤ) := by
    rw [exAH_pt_torusBonds_eq, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp_all
  rw [h1, h2, p2C_lam]

/-- The number of bonds between `T` and its complement is `2 λ(T)`:
`Σ_{bonds} ([x ∈ T] - [x + e ∈ T])² = 2 (3|T| - e(T))`. -/
theorem p2C_cut_eq (L : ℕ) [NeZero L] (T : Finset (InfraSite L)) :
    ∑ b : InfraSite L × Fin 3, ((if b.1 ∈ T then (1 : ℤ) else 0) -
      (if b.1 + infraUnit L b.2 ∈ T then 1 else 0)) ^ 2 = 2 * p2C_lam L T := by
  have h := exAH_cut_card L T
  have h1 : ∑ b : InfraSite L × Fin 3, ((if b.1 ∈ T then (1 : ℤ) else 0) -
      (if b.1 + infraUnit L b.2 ∈ T then 1 else 0)) ^ 2 =
      (((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ T ↔ b.1 + infraUnit L b.2 ∈ T)).card : ℤ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : b.1 ∈ T <;> by_cases h2 : b.1 + infraUnit L b.2 ∈ T <;> simp [h1, h2]
  have h' : ((((Finset.univ : Finset (InfraSite L × Fin 3)).filter
      fun b ↦ ¬(b.1 ∈ T ↔ b.1 + infraUnit L b.2 ∈ T)).card : ℕ) : ℤ) +
      2 * ((exAH_torusBonds L T).card : ℤ) = 6 * (T.card : ℤ) := by exact_mod_cast h
  rw [h1, p2C_lam]
  linarith

/-- `λ` is a polynomial of degree at most two in the indicator variables. -/
theorem p2C_lam_mem (L : ℕ) [NeZero L] :
    (fun T ↦ p2C_lam L T) ∈ p2C_subPoly (InfraSite L) 2 := by
  have h : (fun T ↦ p2C_lam L T) = (3 : ℤ) • ∑ x : InfraSite L, p2C_ind {x} -
      ∑ b : InfraSite L × Fin 3, p2C_ind {b.1, b.1 + infraUnit L b.2} := by
    funext T
    rw [← p2C_lam_eq]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, p2C_ind,
      Finset.singleton_subset_iff, Finset.insert_subset_iff, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp_all
  rw [h]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ ↦ p2C_ind_mem _ 2 (by simp)))
    (Submodule.sum_mem _ fun b _ ↦ p2C_ind_mem _ 2 Finset.card_le_two)

/-- A monomial is an eigenvector of `A`, with eigenvalue
`3 Σ_x m_x - Σ_{bonds} m_x m_{x+e}` in terms of its exponents `m_x` of the fugacities. -/
theorem p2C_Eig_opA_gen (L : ℕ) [NeZero L] (m : Option (InfraSite L) →₀ ℕ) (a : ℤ) :
    p2C_Eig (p2C_opA L)
      (3 * ∑ x : InfraSite L, (m (some x) : ℤ) -
        ∑ b : InfraSite L × Fin 3,
          (m (some b.1) : ℤ) * (m (some (b.1 + infraUnit L b.2)) : ℤ))
      (MvPolynomial.monomial m a) := by
  have h1 := p2C_Eig_nsmul (p2C_Eig_sum Finset.univ
    (fun x : InfraSite L ↦ p2C_theta (some x)) (fun x ↦ (m (some x) : ℤ))
    (MvPolynomial.monomial m a) fun x _ ↦ p2C_Eig_theta (some x) m a) 3
  have h2 := p2C_Eig_sum Finset.univ
    (fun b : InfraSite L × Fin 3 ↦
      p2C_theta (some b.1) * p2C_theta (some (b.1 + infraUnit L b.2)))
    (fun b ↦ (m (some b.1) : ℤ) * (m (some (b.1 + infraUnit L b.2)) : ℤ))
    (MvPolynomial.monomial m a)
    fun b _ ↦ p2C_Eig_mul (p2C_Eig_theta _ m a) (p2C_Eig_theta _ m a)
  exact p2C_Eig_sub h1 h2

/-- A monomial whose exponents of the fugacities are the indicator of `T` is an eigenvector of
`A` with eigenvalue `λ(T) = 3|T| - e(T)`. -/
theorem p2C_Eig_opA (L : ℕ) [NeZero L] (m : Option (InfraSite L) →₀ ℕ)
    (T : Finset (InfraSite L)) (hm : ∀ x, (m (some x) : ℤ) = if x ∈ T then 1 else 0) (a : ℤ) :
    p2C_Eig (p2C_opA L) (p2C_lam L T) (MvPolynomial.monomial m a) := by
  have h := p2C_Eig_opA_gen L m a
  have he : (3 * ∑ x : InfraSite L, (m (some x) : ℤ) -
      ∑ b : InfraSite L × Fin 3,
        (m (some b.1) : ℤ) * (m (some (b.1 + infraUnit L b.2)) : ℤ)) = p2C_lam L T := by
    rw [← p2C_lam_eq]
    simp only [hm]
  rwa [he] at h

/-- A monomial whose exponents of the fugacities are the indicator of `T` is an eigenvector of
`Σ_{bonds} (θ_i - θ_j)²` with eigenvalue `2 λ(T)`, the number of bonds leaving `T`. -/
theorem p2C_Eig_cut (L : ℕ) [NeZero L] (m : Option (InfraSite L) →₀ ℕ)
    (T : Finset (InfraSite L)) (hm : ∀ x, (m (some x) : ℤ) = if x ∈ T then 1 else 0) (a : ℤ) :
    p2C_Eig (∑ b : InfraSite L × Fin 3,
        (p2C_theta (some b.1) - p2C_theta (some (b.1 + infraUnit L b.2))) ^ 2)
      (2 * p2C_lam L T) (MvPolynomial.monomial m a) := by
  have h := p2C_Eig_sum Finset.univ
    (fun b : InfraSite L × Fin 3 ↦
      (p2C_theta (some b.1) - p2C_theta (some (b.1 + infraUnit L b.2))) ^ 2)
    (fun b ↦ ((m (some b.1) : ℤ) - (m (some (b.1 + infraUnit L b.2)) : ℤ)) ^ 2)
    (MvPolynomial.monomial m a)
    fun b _ ↦ p2C_Eig_pow (p2C_Eig_sub (p2C_Eig_theta _ m a) (p2C_Eig_theta _ m a)) 2
  have he : ∑ b : InfraSite L × Fin 3,
      ((m (some b.1) : ℤ) - (m (some (b.1 + infraUnit L b.2)) : ℤ)) ^ 2 = 2 * p2C_lam L T := by
    rw [← p2C_cut_eq]
    simp only [hm]
  rwa [he] at h

/-- The exponents of the fugacities in `y^e ∏_{i ∈ S} t_i` are the indicator of `S`. -/
theorem p2C_vec_indicator {α : Type*} [DecidableEq α] (S : Finset α) (e : ℕ) (x : α) :
    (p2C_vec S e (some x) : ℤ) = if x ∈ S then 1 else 0 := by
  rw [p2C_vec_some]
  split_ifs <;> simp

/-- `Q_V(𝐭, y)` as a sum of monomials. -/
theorem p2C_Qmv_eq (L : ℕ) [NeZero L] :
    p2C_Qmv L = ∑ S : Finset (InfraSite L),
      MvPolynomial.monomial (p2C_vec S (3 * S.card - (exAH_torusBonds L S).card)) (1 : ℤ) :=
  Finset.sum_congr rfl fun S _ ↦ p2C_term_eq S _

/-- `∏_i (1 + t_i)` as a sum of monomials. -/
theorem p2C_prod_one_add_eq (α : Type*) [Fintype α] [DecidableEq α] :
    (∏ i : α, (1 + MvPolynomial.X (some i)) : MvPolynomial (Option α) ℤ) =
      ∑ S : Finset α, MvPolynomial.monomial (p2C_vec S 0) (1 : ℤ) := by
  rw [Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← p2C_term_eq, pow_zero, one_mul]

/-- The substitution `t_i = t` on the variables. -/
theorem p2C_diag_X_none (σ : Type*) : p2C_diag σ (MvPolynomial.X none) = C X := by
  rw [p2C_diag, MvPolynomial.aeval_X]
  rfl

/-- The substitution `t_i = t` on the variables. -/
theorem p2C_diag_X_some (σ : Type*) (i : σ) : p2C_diag σ (MvPolynomial.X (some i)) = X := by
  rw [p2C_diag, MvPolynomial.aeval_X]
  rfl

/-- The substitution `y = 1` on the variables. -/
theorem p2C_yOne_X_none (σ : Type*) : p2C_yOne σ (MvPolynomial.X none) = 1 := by
  rw [p2C_yOne, MvPolynomial.aeval_X]
  rfl

/-- The substitution `y = 1` on the variables. -/
theorem p2C_yOne_X_some (σ : Type*) (i : σ) :
    p2C_yOne σ (MvPolynomial.X (some i)) = MvPolynomial.X (some i) := by
  rw [p2C_yOne, MvPolynomial.aeval_X]
  rfl

/-- The substitution `y = 1` in the monomial `y^e ∏_{i ∈ S} t_i`. -/
theorem p2C_yOne_monomial {α : Type*} (S : Finset α) (e : ℕ) :
    p2C_yOne α (MvPolynomial.monomial (p2C_vec S e) (1 : ℤ)) =
      MvPolynomial.monomial (p2C_vec S 0) (1 : ℤ) := by
  rw [← p2C_term_eq, ← p2C_term_eq, map_mul, map_pow, map_prod, p2C_yOne_X_none, one_pow,
    pow_zero]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ p2C_yOne_X_some α i

/-- The substitution `t_i = t` in the monomial `∏_{i ∈ S} t_i`. -/
theorem p2C_diag_monomial {α : Type*} (S : Finset α) :
    p2C_diag α (MvPolynomial.monomial (p2C_vec S 0) (1 : ℤ)) = X ^ S.card := by
  rw [← p2C_term_eq, pow_zero, one_mul, map_prod]
  simp only [p2C_diag_X_some, Finset.prod_const]

/-- A sum of monomials `y^{e(S)} ∏_{i ∈ S} t_i` is multiaffine. -/
theorem p2C_multiaffine_sum {α : Type*} [Fintype α] [DecidableEq α] (e : Finset α → ℕ) :
    p2C_Multiaffine (∑ S : Finset α, MvPolynomial.monomial (p2C_vec S (e S)) (1 : ℤ)) := by
  intro m hm i
  obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hS), p2C_vec_some]
  split_ifs <;> simp

/-- The Taylor coefficient of order `r` at `1` of `y^a` is `binom(a, r)`. -/
theorem p2C_taylor_X_pow_coeff (a r : ℕ) :
    (taylor (1 : ℤ) (X ^ a)).coeff r = (a.choose r : ℤ) := by
  rw [taylor_coeff, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial, eval_monomial]
  simp

/-- The coefficients of `p2C_taylorY r Q` are the Taylor coefficients of order `r` of the
coefficients of `Q`. -/
theorem p2C_taylorY_coeff (r : ℕ) (Q : (ℤ[X])[X]) (k : ℕ) :
    (p2C_taylorY r Q).coeff k = (taylor 1 (Q.coeff k)).coeff r := by
  rw [p2C_taylorY, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    have hk : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hk, map_zero, coeff_zero]

/-- `∂ʳ (X P') = X ∂^{r+1} P + r ∂ʳ P`. -/
theorem p2C_iterate_derivative_X_mul {R : Type*} [CommRing R] (r : ℕ) (P : R[X]) :
    derivative^[r] (X * derivative P) =
      X * derivative^[r + 1] P + C (r : R) * derivative^[r] P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' (f := derivative)
      (n := r + 1), Function.iterate_succ_apply' (f := derivative) (n := r)]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_C, Nat.cast_succ, C_add,
      C_1]
    ring

/-- Setting all the vertex fugacities equal to `t` in `Q_V(𝐭, y)` gives the torus polynomial
`Q_V(t, y)` of the library. -/
theorem p2C_diag_Qmv (L : ℕ) [NeZero L] : p2C_diag (InfraSite L) (p2C_Qmv L) = exAH_Q L := by
  rw [p2C_Qmv, exAH_Q, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_pow, map_prod, p2C_diag_X_none]
  simp only [p2C_diag_X_some, Finset.prod_const]
  rw [← C_pow, C_mul_X_pow_eq_monomial]

/-- The polynomial `Q_V(𝐭, y)` is multiaffine in the vertex fugacities. -/
theorem p2C_Qmv_multiaffine (L : ℕ) [NeZero L] : p2C_Multiaffine (p2C_Qmv L) := by
  rw [p2C_Qmv_eq]
  exact p2C_multiaffine_sum _

/-! ### Audit S4.44: (eq:euler-edges) -/

/-- **Audit S4.44, (eq:euler-edges).** On the torus, with `θ_i = t_i ∂_{t_i}`:
`y ∂_y Q_V(𝐭, y) = ½ Σ_{{i,j} ∈ E_G} (θ_i - θ_j)² Q_V(𝐭, y)
= (3 Σ_i θ_i - Σ_{{i,j} ∈ E_G} θ_i θ_j) Q_V(𝐭, y)`. The bonds are the `3V` pairs `(x, d)`
joining `x` and `x + e_d`; the first equality is stated after multiplication by two. -/
theorem p2C_euler_edges (L : ℕ) [NeZero L] :
    2 • p2C_theta none (p2C_Qmv L) =
        (∑ b : InfraSite L × Fin 3,
          (p2C_theta (some b.1) - p2C_theta (some (b.1 + infraUnit L b.2))) ^ 2) (p2C_Qmv L) ∧
      p2C_theta none (p2C_Qmv L) = p2C_opA L (p2C_Qmv L) := by
  rw [p2C_Qmv_eq]
  constructor
  · rw [map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h1 : p2C_theta none (MvPolynomial.monomial
        (p2C_vec S (3 * S.card - (exAH_torusBonds L S).card)) (1 : ℤ)) = _ :=
      p2C_Eig_theta none _ 1
    have h2 : (∑ b : InfraSite L × Fin 3,
        (p2C_theta (some b.1) - p2C_theta (some (b.1 + infraUnit L b.2))) ^ 2)
        (MvPolynomial.monomial (p2C_vec S (3 * S.card - (exAH_torusBonds L S).card))
          (1 : ℤ)) = _ :=
      p2C_Eig_cut L _ S (p2C_vec_indicator S _) 1
    rw [h1, h2, p2C_vec_none, p2C_lam_cast, two_nsmul, two_mul, add_smul]
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h1 : p2C_theta none (MvPolynomial.monomial
        (p2C_vec S (3 * S.card - (exAH_torusBonds L S).card)) (1 : ℤ)) = _ :=
      p2C_Eig_theta none _ 1
    have h2 : p2C_opA L (MvPolynomial.monomial
        (p2C_vec S (3 * S.card - (exAH_torusBonds L S).card)) (1 : ℤ)) = _ :=
      p2C_Eig_opA L _ S (p2C_vec_indicator S _) 1
    rw [h1, h2, p2C_vec_none, p2C_lam_cast]

/-! ### Audit S4.45: (eq:thermal-iteration) -/

/-- **Audit S4.45, (eq:thermal-iteration).** The operator `A` commutes with `y ∂_y`; the spins
are independent at `y = 1`, `Q_V(𝐭, 1) = ∏_i (1 + t_i)`; and for every `r ≥ 0`:
`(y ∂_y)^r Q_V(𝐭, y) |_{y=1} = A^r ∏_i (1 + t_i)`. -/
theorem p2C_thermal_iteration (L : ℕ) [NeZero L] :
    Commute (p2C_opA L) (p2C_theta none) ∧
      p2C_yOne (InfraSite L) (p2C_Qmv L) = ∏ i : InfraSite L, (1 + MvPolynomial.X (some i)) ∧
      ∀ r : ℕ, p2C_yOne (InfraSite L) ((p2C_theta none ^ r) (p2C_Qmv L)) =
        (p2C_opA L ^ r) (∏ i : InfraSite L, (1 + MvPolynomial.X (some i))) := by
  refine ⟨?_, ?_, fun r ↦ ?_⟩
  · refine MvPolynomial.linearMap_ext fun s ↦ LinearMap.ext fun a ↦ ?_
    have h1 : p2C_theta none (MvPolynomial.monomial s a) = _ := p2C_Eig_theta none s a
    have h2 : p2C_opA L (MvPolynomial.monomial s a) = _ := p2C_Eig_opA_gen L s a
    change p2C_opA L (p2C_theta none (MvPolynomial.monomial s a)) =
      p2C_theta none (p2C_opA L (MvPolynomial.monomial s a))
    rw [h1, h2, map_zsmul, map_zsmul, h1, h2, smul_comm]
  · rw [p2C_Qmv, map_sum, Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, map_pow, map_prod, p2C_yOne_X_none, one_pow, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ p2C_yOne_X_some _ i
  · rw [p2C_prod_one_add_eq, p2C_Qmv_eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h1 : (p2C_theta none ^ r) (MvPolynomial.monomial
        (p2C_vec S (3 * S.card - (exAH_torusBonds L S).card)) (1 : ℤ)) = _ :=
      p2C_Eig_pow (p2C_Eig_theta none _ 1) r
    have h2 : (p2C_opA L ^ r) (MvPolynomial.monomial (p2C_vec S 0) (1 : ℤ)) = _ :=
      p2C_Eig_pow (p2C_Eig_opA L _ S (p2C_vec_indicator S 0) 1) r
    rw [h1, h2, map_zsmul, p2C_vec_none, p2C_lam_cast, p2C_yOne_monomial]

/-! ### Audit S4.46: the terms of `A^r` and the degree in `p` -/

/-- **Audit S4.46 (a).** On multiaffine polynomials `θ_i² = θ_i`. -/
theorem p2C_theta_sq {σ : Type*} (F : MvPolynomial (Option σ) ℤ) (hF : p2C_Multiaffine F)
    (i : σ) : (p2C_theta (some i) ^ 2) F = p2C_theta (some i) F := by
  refine p2C_ext_on_support _ _ F fun m hm a ↦ ?_
  have h1 : (p2C_theta (some i) ^ 2) (MvPolynomial.monomial m a) = _ :=
    p2C_Eig_pow (p2C_Eig_theta (some i) m a) 2
  have h2 : p2C_theta (some i) (MvPolynomial.monomial m a) = _ := p2C_Eig_theta (some i) m a
  have h3 : ((m (some i) : ℤ)) ^ 2 = m (some i) := by
    have h4 := hF m hm i
    interval_cases m (some i) <;> simp
  rw [h1, h2, h3]

/-- **Audit S4.46 (b).** Each term of `A` involves at most two vertices, so, on multiaffine
polynomials, `A^r` is an integer combination of the operators `∏_{i ∈ S} θ_i` with
`|S| ≤ 2r`. -/
theorem p2C_opA_pow_terms (L : ℕ) [NeZero L] (r : ℕ) :
    ∃ c : Finset (InfraSite L) → ℤ, (∀ S, 2 * r < S.card → c S = 0) ∧
      ∀ F : MvPolynomial (Option (InfraSite L)) ℤ, p2C_Multiaffine F →
        (p2C_opA L ^ r) F =
          ∑ S : Finset (InfraSite L), c S • p2C_thetaProd (S.map Function.Embedding.some) F := by
  obtain ⟨c, hc, hcg⟩ := p2C_subPoly_coeffs (p2C_subPoly_pow (p2C_lam_mem L) r)
  refine ⟨c, fun S hS ↦ hc S hS, fun F hF ↦ ?_⟩
  have key := p2C_ext_on_support (p2C_opA L ^ r)
    (∑ S : Finset (InfraSite L), c S • p2C_thetaProd (S.map Function.Embedding.some)) F
    fun m hm a ↦ ?_
  · rw [key, LinearMap.sum_apply]
    rfl
  · set T : Finset (InfraSite L) := Finset.univ.filter fun x ↦ m (some x) = 1 with hT
    have hmT : ∀ x, (m (some x) : ℤ) = if x ∈ T then 1 else 0 := by
      intro x
      have h1 := hF m hm x
      by_cases h2 : m (some x) = 1
      · simp [hT, h2]
      · have h0 : m (some x) = 0 := by omega
        simp [hT, h0]
    have h1 : (p2C_opA L ^ r) (MvPolynomial.monomial m a) = _ :=
      p2C_Eig_pow (p2C_Eig_opA L m T hmT a) r
    have h2 : (∑ S : Finset (InfraSite L),
        c S • p2C_thetaProd (S.map Function.Embedding.some)) (MvPolynomial.monomial m a) =
        (∑ S : Finset (InfraSite L), c S * (if S ⊆ T then 1 else 0)) •
          MvPolynomial.monomial m a := by
      rw [LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have h3 : p2C_thetaProd (S.map Function.Embedding.some) (MvPolynomial.monomial m a) = _ :=
        p2C_Eig_thetaProd _ m a
      rw [LinearMap.smul_apply, h3, smul_smul, Finset.prod_map]
      congr 2
      simp only [Function.Embedding.some_apply, hmT]
      rw [Finset.prod_boole]
      rfl
    have h4 := hcg T
    rw [Pi.pow_apply] at h4
    rw [h1, h2, h4]

/-- **Audit S4.46 (c).** `(∏_{i ∈ S} θ_i) ∏_i (1 + t_i) = ∏_{i ∈ S} t_i ∏_{i ∉ S} (1 + t_i)`;
setting all fugacities equal to `t` gives `t^{|S|} (1 + t)^{V - |S|}`, that is
`p^{|S|} (1 + t)^V` with `p = t/(1 + t)`. -/
theorem p2C_thetaProd_independent (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    p2C_thetaProd (S.map Function.Embedding.some)
        (∏ i : InfraSite L, (1 + MvPolynomial.X (some i))) =
        (∏ i ∈ S, MvPolynomial.X (some i)) * ∏ i ∈ Sᶜ, (1 + MvPolynomial.X (some i)) ∧
      p2C_diag (InfraSite L) (p2C_thetaProd (S.map Function.Embedding.some)
        (∏ i : InfraSite L, (1 + MvPolynomial.X (some i)))) =
        X ^ S.card * (1 + X) ^ (L ^ 3 - S.card) := by
  have h1 : p2C_thetaProd (S.map Function.Embedding.some)
      (∏ i : InfraSite L, (1 + MvPolynomial.X (some i))) =
      (∏ i ∈ S, MvPolynomial.X (some i)) * ∏ i ∈ Sᶜ, (1 + MvPolynomial.X (some i)) := by
    rw [p2C_prod_one_add_eq, map_sum,
      ← p2C_sum_superset (fun i : InfraSite L ↦
        (MvPolynomial.X (some i) : MvPolynomial (Option (InfraSite L)) ℤ)) S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have h3 : p2C_thetaProd (S.map Function.Embedding.some)
        (MvPolynomial.monomial (p2C_vec T 0) (1 : ℤ)) = _ := p2C_Eig_thetaProd _ _ 1
    rw [h3, Finset.prod_map]
    simp only [Function.Embedding.some_apply, p2C_vec_indicator]
    rw [Finset.prod_boole]
    by_cases hST : S ⊆ T
    · rw [ite_eq_left hST, ite_eq_left (fun i hi ↦ hST hi), one_smul, ← p2C_term_eq, pow_zero,
        one_mul]
    · rw [ite_eq_right hST, ite_eq_right (fun h ↦ hST fun i hi ↦ h i hi), zero_smul]
  refine ⟨h1, ?_⟩
  rw [h1, map_mul, map_prod, map_prod]
  simp only [map_add, map_one, p2C_diag_X_some, Finset.prod_const, Finset.card_compl,
    exAH_pt_card_site]

/-- **Audit S4.46 (d).** After division by `(1 + t)^V`, the derivative in (eq:thermal-iteration)
at equal fugacities is a polynomial in `p = t/(1 + t)` of degree at most `2r`:
`(y ∂_y)^r Q_V |_{y=1, t_i=t} = Σ_{k ≤ min(2r, V)} c_k t^k (1 + t)^{V-k}` with integers `c_k`. -/
theorem p2C_thermal_degree (L : ℕ) [NeZero L] (r : ℕ) :
    ∃ c : ℕ → ℤ, (∀ k, 2 * r < k → c k = 0) ∧
      p2C_diag (InfraSite L) (p2C_yOne (InfraSite L) ((p2C_theta none ^ r) (p2C_Qmv L))) =
        ∑ k ∈ Finset.range (L ^ 3 + 1), C (C (c k)) * X ^ k * (1 + X) ^ (L ^ 3 - k) := by
  obtain ⟨c, hc, hcg⟩ := p2C_subPoly_coeffs (p2C_subPoly_pow (p2C_lam_mem L) r)
  refine ⟨fun k ↦ ∑ U : Finset (InfraSite L), if U.card = k then c U else 0, fun k hk ↦ ?_, ?_⟩
  · refine Finset.sum_eq_zero fun U _ ↦ ?_
    split_ifs with h
    · exact hc U (by omega)
    · rfl
  · have h1 : p2C_diag (InfraSite L) (p2C_yOne (InfraSite L)
        ((p2C_theta none ^ r) (p2C_Qmv L))) =
        ∑ T : Finset (InfraSite L), ((p2C_lam L T ^ r : ℤ) : (ℤ[X])[X]) * X ^ T.card := by
      rw [p2C_Qmv_eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have h2 : (p2C_theta none ^ r) (MvPolynomial.monomial
          (p2C_vec T (3 * T.card - (exAH_torusBonds L T).card)) (1 : ℤ)) = _ :=
        p2C_Eig_pow (p2C_Eig_theta none _ 1) r
      rw [h2, map_zsmul, map_zsmul, p2C_vec_none, p2C_lam_cast, p2C_yOne_monomial,
        p2C_diag_monomial, zsmul_eq_mul]
    have hG := p2C_gen_subPoly c (fun T ↦ p2C_lam L T ^ r)
      (fun T ↦ by
        have h := hcg T
        rwa [Pi.pow_apply] at h) (X : (ℤ[X])[X])
    rw [exAH_pt_card_site] at hG
    have hcast : ∀ n : ℤ, ((n : ℤ) : (ℤ[X])[X]) = C (C n) := fun n ↦ by simp
    rw [h1, hG]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcast]

/-- **Audit S4.46 (e).** The operator identity `y^r ∂_y^r = ∏_{j=0}^{r-1} (y ∂_y - j)` on
polynomials in `y`. -/
theorem p2C_euler_identity {R : Type*} [CommRing R] (r : ℕ) (P : R[X]) :
    X ^ r * derivative^[r] P =
      ((List.range r).map fun j : ℕ ↦
        (LinearMap.mulLeft R (X : R[X]) ∘ₗ (derivative : R[X] →ₗ[R] R[X])) -
          (j : R) • (1 : Module.End R R[X])).prod P := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    change X ^ (r + 1) * derivative^[r + 1] P = (((List.range r).map fun j : ℕ ↦
        (LinearMap.mulLeft R (X : R[X]) ∘ₗ (derivative : R[X] →ₗ[R] R[X])) -
          (j : R) • (1 : Module.End R R[X])).prod) (X * derivative P - (r : R) • P)
    rw [← ih, smul_eq_C_mul, iterate_derivative_sub, iterate_derivative_C_mul,
      p2C_iterate_derivative_X_mul]
    ring

/-- **Audit S4.46 (f).** The coefficient of `(y - 1)^r` in `Q_V(t, y)/(1 + t)^V` is a polynomial
in `p = t/(1 + t)` of degree at most `2r`:
`[(y - 1)^r] Q_V(t, y) = Σ_{k ≤ min(2r, V)} c_k t^k (1 + t)^{V-k}` with rational `c_k`. -/
theorem p2C_taylor_degree (L : ℕ) [NeZero L] (r : ℕ) :
    ∃ c : ℕ → ℚ, (∀ k, 2 * r < k → c k = 0) ∧
      (p2C_taylorY r (exAH_Q L)).map (Int.castRingHom ℚ) =
        ∑ k ∈ Finset.range (L ^ 3 + 1), C (c k) * X ^ k * (1 + X) ^ (L ^ 3 - k) := by
  have hdesc : ∀ r : ℕ, (fun T : Finset (InfraSite L) ↦
      (((3 * T.card - (exAH_torusBonds L T).card).descFactorial r : ℕ) : ℤ)) ∈
      p2C_subPoly (InfraSite L) (2 * r) := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.descFactorial_zero, Nat.cast_one, mul_zero]
      exact p2C_subPoly_const 1
    | succ r ih =>
      have h : (fun T : Finset (InfraSite L) ↦
          (((3 * T.card - (exAH_torusBonds L T).card).descFactorial (r + 1) : ℕ) : ℤ)) =
          (fun T : Finset (InfraSite L) ↦
            (((3 * T.card - (exAH_torusBonds L T).card).descFactorial r : ℕ) : ℤ)) *
          ((fun T ↦ p2C_lam L T) - (fun _ ↦ (r : ℤ))) := by
        funext T
        rw [Pi.mul_apply, Pi.sub_apply, ← p2C_lam_cast, Nat.descFactorial_succ]
        by_cases h : r ≤ 3 * T.card - (exAH_torusBonds L T).card
        · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
        · have h0 : (3 * T.card - (exAH_torusBonds L T).card).descFactorial r = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
          rw [h0, mul_zero, Nat.cast_zero, zero_mul]
      rw [h, mul_add, mul_one]
      exact p2C_subPoly_mul ih (Submodule.sub_mem _ (p2C_lam_mem L)
        (p2C_subPoly_mono (Nat.zero_le 2) (p2C_subPoly_const _)))
  obtain ⟨c, hc, hcg⟩ := p2C_subPoly_coeffs (hdesc r)
  have hfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  refine ⟨fun k ↦ (r.factorial : ℚ)⁻¹ *
    ((∑ U : Finset (InfraSite L), if U.card = k then c U else 0 : ℤ) : ℚ), fun k hk ↦ ?_, ?_⟩
  · have h0 : (∑ U : Finset (InfraSite L), if U.card = k then c U else 0) = 0 := by
      refine Finset.sum_eq_zero fun U _ ↦ ?_
      split_ifs with h
      · exact hc U (by omega)
      · rfl
    change (r.factorial : ℚ)⁻¹ *
      ((∑ U : Finset (InfraSite L), if U.card = k then c U else 0 : ℤ) : ℚ) = 0
    rw [h0, Int.cast_zero, mul_zero]
  · have h1 : p2C_taylorY r (exAH_Q L) = ∑ T : Finset (InfraSite L),
        monomial T.card (((3 * T.card - (exAH_torusBonds L T).card).choose r : ℕ) : ℤ) := by
      ext k
      rw [p2C_taylorY_coeff, exAH_Q, finsetSum_coeff, finsetSum_coeff, map_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [coeff_monomial, coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · exact p2C_taylor_X_pow_coeff _ r
      · rw [map_zero, coeff_zero]
    have hG := p2C_gen_subPoly c _ hcg (X : ℚ[X])
    rw [exAH_pt_card_site] at hG
    have h2 : (p2C_taylorY r (exAH_Q L)).map (Int.castRingHom ℚ) =
        C ((r.factorial : ℚ)⁻¹) * ∑ T : Finset (InfraSite L),
          (((((3 * T.card - (exAH_torusBonds L T).card).descFactorial r : ℕ) : ℤ) : ℚ[X])) *
            X ^ T.card := by
      rw [h1, Polynomial.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Polynomial.map_monomial, Nat.descFactorial_eq_factorial_mul_choose,
        ← C_mul_X_pow_eq_monomial, ← mul_assoc]
      congr 1
      have h3 : (((r.factorial * (3 * T.card - (exAH_torusBonds L T).card).choose r : ℕ) : ℤ) :
          ℚ[X]) = C (r.factorial : ℚ) *
            C (((3 * T.card - (exAH_torusBonds L T).card).choose r : ℕ) : ℚ) := by
        simp
      rw [h3, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hfac, C_1, one_mul]
      simp
    rw [h2, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [C_mul]
    simp only [mul_assoc]
    congr 2

end

end Ising3D
