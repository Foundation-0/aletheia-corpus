import Ising.PaperII.Pressure.LeeYang.Definitions
import Ising.PaperII.Moments.Tori.Partition

/-!
# Paper II, stage P2K: the expansion over edge subsets at the independent-spin point

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`, l.58-85, audit B.08, B.09, B.10).

Every vertex `i` carries an independent variable `ε_i ∈ {0, 1}` with formal weights `1 - p`, `p`;
the configuration is given by the set `S = {i : ε_i = 1}`. For an edge `e = {i, j}`,
`D_e = 1` if `ε_i ≠ ε_j` and `0` otherwise.

* `p2K_expect p F = Σ_S p^{|S|} (1 - p)^{V - |S|} F(S)`: the expectation `𝔼_p`, over any commutative
  ring; `p2K_weight_prod`: the weight is the product of the one-vertex weights;
* `p2K_dis src tgt e S`: the number `D_e(S)`, for the edges `e` of a finite multigraph given by the
  endpoint maps `src`, `tgt`;
* `p2K_PJ src tgt J = 𝔼_p ∏_{e ∈ J} D_e ∈ ℤ[p]`;
* `p2K_dis_sum` (B.08): on the periodic cube `Σ_e D_e = 6|S| - 2 e_G(S)`;
* `p2K_edge_expansion_graph`, `p2K_edgeexpand` (B.09): (eq:edgeexpand);
* `p2K_PJ_natDegree`, `p2K_PJ_reflect`, `p2K_PJ_s` (B.10): (eq:PJ).

The periodic cube is the library's torus `InfraSite L` with the `3 L³` bonds `(x, i)` joining `x`
and `x + e_i`; for `L ≥ 3` these are its edges. Everything in the first part holds for an arbitrary
finite multigraph.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

section graph

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-! ### Independent variables -/

/-- The expectation `𝔼_p F = Σ_{S ⊆ V} p^{|S|} (1 - p)^{|V| - |S|} F(S)` for independent variables
`ε_i ∈ {0, 1}` with the formal weights `1 - p`, `p`; `S = {i : ε_i = 1}` (App. B l.64-67). -/
def p2K_expect {R : Type*} [CommRing R] (p : R) (F : Finset V → R) : R :=
  ∑ S : Finset V, p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) * F S

/-- The weight of `S` is the product over the vertices of `p` (for `ε_i = 1`) and `1 - p` (for
`ε_i = 0`): the variables are independent. -/
theorem p2K_weight_prod {R : Type*} [CommRing R] (p : R) (S : Finset V) :
    p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) = ∏ i : V, if i ∈ S then p else 1 - p := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1
    ext i
    simp
  · rw [← Finset.card_compl]
    congr 1
    ext i
    simp

/-- `𝔼_p` as a sum over the subsets of a finite set `Λ` of vertices. -/
def p2K_expectOn {R : Type*} [CommRing R] (p : R) (Λ : Finset V) (F : Finset V → R) : R :=
  ∑ S ∈ Λ.powerset, p ^ S.card * (1 - p) ^ (Λ.card - S.card) * F S

omit [Fintype V] in
/-- If `F` does not depend on the variable of a vertex `v ∉ Λ`, then this vertex can be
integrated out. -/
theorem p2K_expectOn_insert {R : Type*} [CommRing R] (p : R) (Λ : Finset V) (F : Finset V → R)
    (v : V) (hv : v ∉ Λ) (hF : ∀ S ⊆ Λ, F (insert v S) = F S) :
    p2K_expectOn p (insert v Λ) F = p2K_expectOn p Λ F := by
  rw [p2K_expectOn, p2K_expectOn, Finset.sum_powerset_insert hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  have hvS : v ∉ S := fun h ↦ hv (hS h)
  have hle := Finset.card_le_card hS
  rw [hF S hS, Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvS,
    show Λ.card + 1 - S.card = (Λ.card - S.card) + 1 by omega,
    show Λ.card + 1 - (S.card + 1) = Λ.card - S.card by omega, pow_succ, pow_succ]
  ring

/-- If `F` depends only on the variables of the vertices of `A`, then `𝔼_p F` is a sum over the
subsets of `A`. -/
theorem p2K_expect_eq_on {R : Type*} [CommRing R] (p : R) (A : Finset V) (F : Finset V → R)
    (hF : ∀ S : Finset V, F (S ∩ A) = F S) : p2K_expect p F = p2K_expectOn p A F := by
  have key : ∀ B : Finset V, Disjoint A B → p2K_expectOn p (A ∪ B) F = p2K_expectOn p A F := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; rw [Finset.union_empty]
    | insert v B hv ih =>
      intro hd
      rw [Finset.disjoint_insert_right] at hd
      rw [Finset.union_insert, p2K_expectOn_insert p _ F v ?_ ?_, ih hd.2]
      · rw [Finset.mem_union]
        exact fun h ↦ h.elim hd.1 hv
      · intro S _
        rw [← hF (insert v S), Finset.insert_inter_of_notMem hd.1, hF]
  have h := key Aᶜ disjoint_compl_right
  rw [Finset.union_compl] at h
  rw [← h, p2K_expect, p2K_expectOn, Finset.powerset_univ, Finset.card_univ]

/-! ### The disagreement variables and the polynomials `P_J` -/

omit [Fintype V] in
/-- The variable `D_e(S)`: `1` if exactly one endpoint of the edge `e` lies in `S` (the two
variables `ε` at its ends differ), and `0` otherwise. -/
def p2K_dis (src tgt : ι → V) (e : ι) (S : Finset V) : ℕ :=
  if (src e ∈ S ↔ tgt e ∈ S) then 0 else 1

/-- `P_J(p) = 𝔼_p ∏_{e ∈ J} D_e` of (eq:edgeexpand), a polynomial in `p` with integer
coefficients. -/
def p2K_PJ (src tgt : ι → V) (J : Finset ι) : ℤ[X] :=
  p2K_expect (X : ℤ[X]) fun S ↦ ∏ e ∈ J, (p2K_dis src tgt e S : ℤ[X])

/-- The value of `P_J` at a point `p` of a commutative ring is the expectation `𝔼_p ∏ D_e`
there. -/
theorem p2K_PJ_aeval {R : Type*} [CommRing R] (src tgt : ι → V) (J : Finset ι) (p : R) :
    aeval p (p2K_PJ src tgt J) =
      p2K_expect p fun S ↦ ∏ e ∈ J, (p2K_dis src tgt e S : R) := by
  simp [p2K_PJ, p2K_expect, map_sum, map_prod]

/-- **The expansion (eq:edgeexpand) on an arbitrary finite multigraph** (App. B l.69-77): from
`v^{D_e} = 1 + (v - 1) D_e`,
`𝔼_p ∏_{e ∈ E} v^{D_e} = Σ_{J ⊆ E} (v - 1)^{|J|} P_J(p)`, in every commutative ring. -/
theorem p2K_edge_expansion_graph {R : Type*} [CommRing R] (src tgt : ι → V)
    (E : Finset ι) (p v : R) :
    p2K_expect p (fun S ↦ ∏ e ∈ E, v ^ p2K_dis src tgt e S) =
      ∑ J ∈ E.powerset, (v - 1) ^ J.card * aeval p (p2K_PJ src tgt J) := by
  classical
  have h1 : ∀ (e : ι) (S : Finset V),
      v ^ p2K_dis src tgt e S = (v - 1) * (p2K_dis src tgt e S : R) + 1 := by
    intro e S
    unfold p2K_dis
    split_ifs <;> simp
  simp only [p2K_PJ_aeval, p2K_expect, h1, Finset.prod_add_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- **`deg_p P_J ≤ 2 |J|`** (App. B l.80-81): "at most `2r` vertices enter `P_J`. Each contributes
one linear weight." -/
theorem p2K_PJ_natDegree (src tgt : ι → V) (J : Finset ι) :
    (p2K_PJ src tgt J).natDegree ≤ 2 * J.card := by
  classical
  set A : Finset V := J.image src ∪ J.image tgt with hA
  have hAc : A.card ≤ 2 * J.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (J.image src).card ≤ J.card := Finset.card_image_le
    have h2 : (J.image tgt).card ≤ J.card := Finset.card_image_le
    omega
  have hdep : ∀ S : Finset V, (∏ e ∈ J, (p2K_dis src tgt e (S ∩ A) : ℤ[X])) =
      ∏ e ∈ J, (p2K_dis src tgt e S : ℤ[X]) := by
    intro S
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have h1 : src e ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem src he)
    have h2 : tgt e ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem tgt he)
    simp only [p2K_dis, Finset.mem_inter, h1, h2, and_true]
  rw [p2K_PJ, p2K_expect_eq_on (X : ℤ[X]) A _ hdep, p2K_expectOn]
  refine natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
  have hSA := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have h3 : (1 - X : ℤ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have h4 : ∏ e ∈ J, (p2K_dis src tgt e S : ℤ[X]) =
      C (∏ e ∈ J, (p2K_dis src tgt e S : ℤ)) := by
    simp [map_prod]
  rw [h4]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  have h5 := natDegree_pow_le_of_le (A.card - S.card) h3
  omega

/-- **`P_J(1 - p) = P_J(p)`** (App. B l.81-83): "complementing all the variables interchanges `p`
and `1 - p` and preserves `D_e`." -/
theorem p2K_PJ_reflect (src tgt : ι → V) (J : Finset ι) :
    (p2K_PJ src tgt J).comp (1 - X) = p2K_PJ src tgt J := by
  have h1 : (p2K_PJ src tgt J).comp (1 - X) =
      p2K_expect (1 - X : ℤ[X]) fun S ↦ ∏ e ∈ J, (p2K_dis src tgt e S : ℤ[X]) := by
    rw [← p2K_PJ_aeval]
    rfl
  rw [h1, p2K_PJ, p2K_expect, p2K_expect]
  refine Finset.sum_nbij' (fun S ↦ Sᶜ) (fun S ↦ Sᶜ) (fun S _ ↦ Finset.mem_univ _)
    (fun S _ ↦ Finset.mem_univ _) (fun S _ ↦ compl_compl S) (fun S _ ↦ compl_compl S) ?_
  intro S _
  have h2 : ∀ e, p2K_dis src tgt e Sᶜ = p2K_dis src tgt e S := by
    intro e
    simp only [p2K_dis, Finset.mem_compl, not_iff_not]
  have h3 := Finset.card_le_univ S
  simp only [h2, Finset.card_compl, sub_sub_cancel]
  rw [Nat.sub_sub_self h3]
  ring

end graph

/-! ### Polynomials invariant under `p ↦ 1 - p` -/

/-- A polynomial over `ℤ` of degree at most `2r` with `P(1 - p) = P(p)` is a polynomial of degree at
most `r` in `s = p(1 - p)`, with integer coefficients. -/
theorem p2K_symm_poly (r : ℕ) : ∀ P : ℤ[X], P.natDegree ≤ 2 * r → P.comp (1 - X) = P →
    ∃ R : ℤ[X], R.natDegree ≤ r ∧ P = R.comp (X * (1 - X)) := by
  induction r with
  | zero =>
    intro P hP _
    have h := eq_C_of_natDegree_le_zero (by omega : P.natDegree ≤ 0)
    exact ⟨C (P.coeff 0), by rw [natDegree_C], by rw [C_comp]; exact h⟩
  | succ r ih =>
    intro P hP hsymm
    set Q : ℤ[X] := P - C (P.eval 0) with hQ
    have hQ0 : Q.eval 0 = 0 := by rw [hQ, eval_sub, eval_C, sub_self]
    have hQs : Q.comp (1 - X) = Q := by rw [hQ, sub_comp, hsymm, C_comp]
    have hQ1 : Q.eval 1 = 0 := by
      have h := congrArg (eval 1) hQs
      rw [eval_comp] at h
      simp only [eval_sub, eval_one, eval_X, sub_self] at h
      rw [← h, hQ0]
    obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr (show IsRoot Q 0 from hQ0)
    have hQ₁1 : Q₁.eval 1 = 0 := by
      rw [hQ₁, eval_mul] at hQ1
      simpa using hQ1
    obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr (show IsRoot Q₁ 1 from hQ₁1)
    have hfac : Q = X * (1 - X) * (-Q₂) := by
      rw [hQ₁, hQ₂, C_0, C_1]
      ring
    have hne : (X * (1 - X) : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (eval 2) h
      norm_num at this
    have hs2 : (-Q₂).comp (1 - X) = -Q₂ := by
      have h := hQs
      rw [hfac, mul_comp, mul_comp, X_comp, sub_comp, one_comp, X_comp, sub_sub_cancel,
        mul_comm (1 - X : ℤ[X]) X] at h
      exact mul_left_cancel₀ hne h
    have hdeg : (-Q₂).natDegree ≤ 2 * r := by
      rcases eq_or_ne (-Q₂) 0 with h0 | h0
      · rw [h0, natDegree_zero]
        omega
      · have h1 : Q.natDegree = 2 + (-Q₂).natDegree := by
          rw [hfac, natDegree_mul hne h0]
          congr 1
          have h2 : (X * (1 - X) : ℤ[X]) = -(X ^ 2 - X) := by ring
          rw [h2, natDegree_neg]
          compute_degree!
        have h3 : Q.natDegree ≤ 2 * (r + 1) := by
          rw [hQ]
          exact (natDegree_sub_le _ _).trans (by rw [natDegree_C]; omega)
        omega
    obtain ⟨R, hR1, hR2⟩ := ih (-Q₂) hdeg hs2
    refine ⟨C (P.eval 0) + X * R, ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · rw [add_comp, C_comp, mul_comp, X_comp, ← hR2, ← hfac, hQ]
      ring

section graph

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- **(eq:PJ)** (App. B l.80-86, audit B.10). For `|J| = r`: `deg_p P_J ≤ 2r`; `P_J` is even in
`p - 1/2`, i.e. `P_J(1/2 + x) = P_J(1/2 - x)`, equivalently `P_J(1 - p) = P_J(p)`; and therefore
`P_J` is a polynomial of degree at most `r` in `s = p(1 - p)`. The paper has `P_J ∈ ℚ[s]`; the
coefficients are in fact integers. -/
theorem p2K_PJ_s (src tgt : ι → V) (J : Finset ι) :
    (p2K_PJ src tgt J).natDegree ≤ 2 * J.card ∧
      (p2K_PJ src tgt J).comp (1 - X) = p2K_PJ src tgt J ∧
      (∀ x : ℚ, aeval (1 / 2 + x) (p2K_PJ src tgt J) = aeval (1 / 2 - x) (p2K_PJ src tgt J)) ∧
      ∃ R : ℤ[X], R.natDegree ≤ J.card ∧ p2K_PJ src tgt J = R.comp (X * (1 - X)) := by
  refine ⟨p2K_PJ_natDegree src tgt J, p2K_PJ_reflect src tgt J, fun x ↦ ?_,
    p2K_symm_poly _ _ (p2K_PJ_natDegree src tgt J) (p2K_PJ_reflect src tgt J)⟩
  conv_rhs => rw [← p2K_PJ_reflect src tgt J, aeval_comp]
  congr 2
  simp
  ring

end graph

/-! ### The periodic cube -/

/-- The variables `p = t/(1 + t)`, `s = p(1 - p) = t/(1 + t)²` (App. B l.59-63) in a field, and the
weight `t^{|S|}/(1 + t)^V = p^{|S|} (1 - p)^{V - |S|}` of the set `S = {i : ε_i = 1}` (l.67). -/
theorem p2K_bernoulli_weight {F : Type*} [Field F] (t : F) (ht : 1 + t ≠ 0) :
    t / (1 + t) * (1 - t / (1 + t)) = t / (1 + t) ^ 2 ∧
      ∀ n N : ℕ, n ≤ N →
        (t / (1 + t)) ^ n * (1 - t / (1 + t)) ^ (N - n) = t ^ n / (1 + t) ^ N := by
  have h1 : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  refine ⟨by rw [h1]; field_simp, fun n N hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [h1, Nat.add_sub_cancel_left, div_pow, div_pow, one_pow, pow_add]
  field_simp

/-- **The counting identity of App. B l.68-69 (audit B.08)**: "the periodic boundary condition gives
`Σ_e D_e = 6|S| - 2 e_G(S)`"; the edges are the bonds `(x, i)` joining `x` and `x + e_i`, and
`e_G(S)` counts those with both ends in `S`. It holds for every side `L ≥ 1` with this convention.
-/
theorem p2K_dis_sum (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ((∑ b : InfraSite L × Fin 3,
        p2K_dis (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) b S : ℕ) : ℤ) =
      6 * (S.card : ℤ) - 2 * ((exAH_torusBonds L S).card : ℤ) := by
  have h := exAH_cut_card L S
  have h1 : ∑ b : InfraSite L × Fin 3,
      p2K_dis (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) b S =
      ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [p2K_dis, ite_not]
  rw [h1]
  have h2 : ((((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card +
      2 * (exAH_torusBonds L S).card : ℕ) : ℤ) = ((6 * S.card : ℕ) : ℤ) := by rw [h]
  push_cast at h2
  linarith

/-- The exponent of `y` in `Q_V`: `2 (3|S| - e_G(S)) = Σ_e D_e`. -/
theorem p2K_dis_sum_nat (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ∑ b : InfraSite L × Fin 3, p2K_dis (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) b S =
      2 * (3 * S.card - (exAH_torusBonds L S).card) := by
  have h := p2K_dis_sum L S
  have h2 := exAH_torusBonds_card_le L S
  omega

/-- **(eq:edgeexpand)** (App. B l.59-78, audit B.08, B.09). On the periodic cube of side `L`,
`V = L³`, in any field, for `1 + t ≠ 0`, `p = t/(1 + t)` and every `v` (the paper's `v² = y`):
`U_V(p, v) := Q_V(t, v²)/(1 + t)^V = 𝔼_p ∏_{e ∈ E_G} v^{D_e} = Σ_{J ⊆ E_G} (v - 1)^{|J|} P_J(p)`,
`P_J(p) = 𝔼_p ∏_{e ∈ J} D_e`. -/
theorem p2K_edgeexpand (L : ℕ) [NeZero L] {F : Type*} [Field F] (t v : F) (ht : 1 + t ≠ 0) :
    (p2E_QF L (v ^ 2)).eval t / (1 + t) ^ (L ^ 3) =
        p2K_expect (t / (1 + t)) (fun S ↦ ∏ b : InfraSite L × Fin 3,
          v ^ p2K_dis (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) b S) ∧
      p2K_expect (t / (1 + t)) (fun S ↦ ∏ b : InfraSite L × Fin 3,
          v ^ p2K_dis (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) b S) =
        ∑ J : Finset (InfraSite L × Fin 3), (v - 1) ^ J.card *
          aeval (t / (1 + t)) (p2K_PJ (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) J) := by
  constructor
  · have hcard : Fintype.card (InfraSite L) = L ^ 3 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [p2E_QF, exAH_Q, Polynomial.map_sum, eval_finsetSum, Finset.sum_div, p2K_expect]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hle : S.card ≤ L ^ 3 := hcard ▸ Finset.card_le_univ S
    rw [map_monomial, coe_eval₂RingHom, eval₂_X_pow, eval_monomial, hcard,
      (p2K_bernoulli_weight t ht).2 _ _ hle, Finset.prod_pow_eq_pow_sum, p2K_dis_sum_nat, pow_mul]
    ring
  · rw [p2K_edge_expansion_graph _ _ Finset.univ, Finset.powerset_univ]

end

end Ising3D
