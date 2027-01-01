import Ising.PaperII.Arithmetic.TraceFormula.Trace

set_option autoImplicit false

/-!
# Stage P2A: the local factors, the constraint and the constant term of `Φ_G`

The combinatorial statements of §3.1 of Paper II, over an arbitrary commutative ring, for a
graph given by a family of bonds `b : B` with ends `src b`, `dst b` (multiple bonds and loops
allowed):

* the local sums (eq:local-factors) (`p2A_local_vertex`, `p2A_local_edge`);
* the constraint (eq:constraint), abstractly (`p2A_constraint`, and `p2A_constraint_six` for
  the six incident edges of tex 30–34) and for the exponents of `Φ_G`
  (`p2A_expo_eq_zero_iff`, `p2A_expo_eq_zero_iff_all`);
* the expansion of `Φ_G` over the spin sets `S` and the endpoint variables `η`
  (`p2A_PhiL_expand`), the bound `|r_v| ≤ d_v` on its exponents (`p2A_PhiL_inBox`), and the
  constant term `CT_z Φ_G = Q_G` (`p2A_CT_PhiL`);
* the two forms of `Q_G` in (eq:Qdef) (`p2A_QG_eq_sum_spins`, `p2A_ev_QZ`), the bound
  `e_G(S) ≤ 3|S|` for degrees at most six, and `Q_G(0, y) = 1`.
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ### The local factors (eq:local-factors) -/

/-- (eq:local-factors), first line: `Σ_{s=0}^{1} c^s z^{-d s} = 1 + c z^{-d}` (the paper has
`c = t y³`, `z = z_v`, `d = d_v`). -/
theorem p2A_local_vertex {K : Type*} [Field K] (c z : K) (d : ℕ) :
    ∑ s ∈ Finset.range 2, c ^ s * (z ^ (d * s))⁻¹ = 1 + c * (z ^ d)⁻¹ := by
  simp [Finset.sum_range_succ]

/-- (eq:local-factors), second line:
`Σ_{i,j=0}^{1} y^{-ij} z_v^i z_w^j = 1 + z_v + z_w + y⁻¹ z_v z_w`. -/
theorem p2A_local_edge {K : Type*} [Field K] (y zv zw : K) :
    ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, (y⁻¹) ^ (i * j) * zv ^ i * zw ^ j =
      1 + zv + zw + y⁻¹ * zv * zw := by
  simp [Finset.sum_range_succ]
  ring

/-! ### The constraint (eq:constraint) -/

/-- (eq:constraint) For binary variables `η_i`, `i ∈ ι` (the incidences at a vertex of degree
`d = |ι|`) and a binary variable `s`, the exponent `r = Σ_i η_i - d s` vanishes iff `η_i = s`
for all `i`: "`d s` is either the minimum or the maximum sum of `d` binary variables" (stated in
`p2Y_extreme_sums`). -/
theorem p2A_constraint {ι : Type*} [Fintype ι] (η : ι → Bool) (s : Bool) :
    (∑ i, (if η i then (1 : ℤ) else 0)) - Fintype.card ι * (if s then 1 else 0) = 0 ↔
      ∀ i, η i = s := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
    constructor
    · intro h i
      have h1 := h i (Finset.mem_univ i)
      cases hη : η i
      · rfl
      · simp [hη] at h1
    · intro h i _
      simp [h i]
  · simp only [↓reduceIte, mul_one]
    have h1 : (Fintype.card ι : ℤ) = ∑ _i : ι, (1 : ℤ) := by simp
    rw [sub_eq_zero, eq_comm, ← sub_eq_zero, h1, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
    constructor
    · intro h i
      have h2 := h i (Finset.mem_univ i)
      cases hη : η i
      · simp [hη] at h2
      · rfl
    · intro h i _
      simp [h i]

/-- (tex 30–34) At a vertex of the simple cubic lattice: if `k` of the six incident edge values
are one, all six agree with `s_v` precisely when `k - 6 s_v = 0`. -/
theorem p2A_constraint_six (η : Fin 6 → Bool) (s : Bool) :
    (∑ i, (if η i then (1 : ℤ) else 0)) - 6 * (if s then 1 else 0) = 0 ↔ ∀ i, η i = s := by
  have h := p2A_constraint η s
  simpa using h

variable {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B]

/-- (eq:constraint) The total exponent `r_v = Σ_{e ∋ v} η_{e,v} - d_v s_v` of `z_v` in the term
of `Φ_G` selected by the set `S = {v : s_v = 1}` and by the endpoint variables
`η_b = (η_{b,src b}, η_{b,dst b})`. -/
def p2A_expo (src dst : B → Λ) (S : Finset Λ) (η : B → Bool × Bool) (v : Λ) : ℤ :=
  (∑ b, ((if src b = v ∧ (η b).1 = true then (1 : ℤ) else 0) +
      (if dst b = v ∧ (η b).2 = true then (1 : ℤ) else 0))) -
    (if v ∈ S then (p2A_deg src dst v : ℤ) else 0)

/-- The Boltzmann weight `∏_v a_v^{s_v} ∏_b w_b^{η_{b,src} η_{b,dst}}` of the term of `Φ_G`
selected by `S` and `η`. -/
def p2A_wt {R : Type*} [CommRing R] (a : Λ → R) (w : B → R) (S : Finset Λ)
    (η : B → Bool × Bool) : R :=
  (∏ v ∈ S, a v) * ∏ b, (if (η b).1 = true ∧ (η b).2 = true then w b else 1)

/-- The endpoint variables in which every incidence carries the spin value of its vertex:
`η_{b,v} = s_v`. -/
def p2A_etaOf (src dst : B → Λ) (S : Finset Λ) : B → Bool × Bool :=
  fun b => (decide (src b ∈ S), decide (dst b ∈ S))

omit [Fintype Λ] in
/-- The degree as a sum over the bonds of the incidence numbers. -/
theorem p2A_deg_eq_sum (src dst : B → Λ) (v : Λ) :
    (p2A_deg src dst v : ℤ) =
      ∑ b, ((if src b = v then (1 : ℤ) else 0) + (if dst b = v then (1 : ℤ) else 0)) := by
  rw [p2A_deg, Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  push_cast
  rfl

/-- The expansion of the product of the vertex factors over the subsets of `Λ`. -/
theorem p2A_vertex_expand {R : Type*} [CommRing R] (d : Λ → ℤ) (a : Λ → R) :
    ∏ v, (1 + AddMonoidAlgebra.single (d v • Pi.single v (1 : ℤ)) (a v)) =
      ∑ S : Finset Λ, (AddMonoidAlgebra.single (∑ v ∈ S, d v • Pi.single v (1 : ℤ))
        (∏ v ∈ S, a v) : AddMonoidAlgebra R (Λ → ℤ)) := by
  rw [Finset.prod_one_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro S _
  rw [AddMonoidAlgebra.prod_single]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The edge factor as a sum over the two endpoint variables. -/
theorem p2A_edge_expand {R : Type*} [CommRing R] (x y : Λ → ℤ) (c : R) :
    (1 + AddMonoidAlgebra.single x (1 : R) + AddMonoidAlgebra.single y 1 +
        AddMonoidAlgebra.single (x + y) c : AddMonoidAlgebra R (Λ → ℤ)) =
      ∑ ε : Bool × Bool, AddMonoidAlgebra.single
        ((if ε.1 = true then x else 0) + (if ε.2 = true then y else 0))
        (if ε.1 = true ∧ ε.2 = true then c else 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, and_false, and_true,
    add_zero, zero_add, AddMonoidAlgebra.one_def]
  abel

/-- The expansion of `Φ_G` over the spin sets and the endpoint variables: the product of the
local sums (eq:local-factors) is the sum over `(S, η)` of the monomials `wt(S, η) z^{r(S, η)}`.
-/
theorem p2A_PhiL_expand [DecidableEq B] {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R)
    (w : B → R) :
    p2A_PhiL src dst a w = ∑ S : Finset Λ, ∑ η : B → Bool × Bool,
      AddMonoidAlgebra.single (p2A_expo src dst S η) (p2A_wt a w S η) := by
  unfold p2A_PhiL
  rw [p2A_vertex_expand]
  simp only [p2A_edge_expand]
  rw [Fintype.prod_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro η _
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]
  congr 1
  funext v
  simp only [p2A_expo, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_apply, Pi.zero_apply]
  have h1 : ∀ b, ((if (η b).1 = true then (if v = src b then (1 : ℤ) else 0) else 0) +
      (if (η b).2 = true then (if v = dst b then (1 : ℤ) else 0) else 0)) =
      ((if src b = v ∧ (η b).1 = true then (1 : ℤ) else 0) +
        (if dst b = v ∧ (η b).2 = true then (1 : ℤ) else 0)) := by
    intro b
    have e1 : (v = src b) = (src b = v) := propext eq_comm
    have e2 : (v = dst b) = (dst b = v) := propext eq_comm
    simp only [e1, e2]
    by_cases h1 : src b = v <;> by_cases h2 : dst b = v <;> by_cases h3 : (η b).1 = true <;>
      by_cases h4 : (η b).2 = true <;> simp [h1, h2, h3, h4]
  rw [Finset.sum_congr rfl fun b _ => h1 b]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    ring
  · simp only [hv, ↓reduceIte]
    ring

/-- The contribution of one bond to the exponent at `v` is at most its incidence number. -/
theorem p2A_expo_term_le (p e₁ p' e₂ : Prop) [Decidable p] [Decidable e₁] [Decidable p']
    [Decidable e₂] :
    (0 : ℤ) ≤ (if p ∧ e₁ then (1 : ℤ) else 0) + (if p' ∧ e₂ then (1 : ℤ) else 0) ∧
      (if p ∧ e₁ then (1 : ℤ) else 0) + (if p' ∧ e₂ then (1 : ℤ) else 0) ≤
        (if p then (1 : ℤ) else 0) + (if p' then (1 : ℤ) else 0) := by
  by_cases h1 : p <;> by_cases h2 : e₁ <;> by_cases h3 : p' <;> by_cases h4 : e₂ <;>
    simp [h1, h2, h3, h4]

omit [Fintype Λ] in
/-- (tex 288–291) "The vertex factor contributes either `0` or `-d_v` to `r_v` and the incident
edge factors contribute between `0` and `d_v` in total. Thus `|r_v| ≤ d_v`." The first sentence is
stated in `p2Y_extreme_sums`. -/
theorem p2A_expo_abs_le (src dst : B → Λ) (S : Finset Λ) (η : B → Bool × Bool) (v : Λ) :
    |p2A_expo src dst S η v| ≤ (p2A_deg src dst v : ℤ) := by
  have h0 : (0 : ℤ) ≤ ∑ b, ((if src b = v ∧ (η b).1 = true then (1 : ℤ) else 0) +
      (if dst b = v ∧ (η b).2 = true then (1 : ℤ) else 0)) :=
    Finset.sum_nonneg fun b _ => (p2A_expo_term_le _ _ _ _).1
  have h1 : ∑ b, ((if src b = v ∧ (η b).1 = true then (1 : ℤ) else 0) +
      (if dst b = v ∧ (η b).2 = true then (1 : ℤ) else 0)) ≤ (p2A_deg src dst v : ℤ) := by
    rw [p2A_deg_eq_sum]
    exact Finset.sum_le_sum fun b _ => (p2A_expo_term_le _ _ _ _).2
  have h2 : (0 : ℤ) ≤ (p2A_deg src dst v : ℤ) := Int.natCast_nonneg _
  unfold p2A_expo
  rw [abs_le]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    constructor <;> linarith
  · simp only [hv, ↓reduceIte]
    constructor <;> linarith

omit [Fintype Λ] in
/-- (eq:constraint) at the vertex `v`: `r_v = 0` iff `η_{e,v} = s_v` for every incidence of a
bond at `v`. -/
theorem p2A_expo_eq_zero_iff (src dst : B → Λ) (S : Finset Λ) (η : B → Bool × Bool) (v : Λ) :
    p2A_expo src dst S η v = 0 ↔
      ∀ b, (src b = v → ((η b).1 = true ↔ v ∈ S)) ∧ (dst b = v → ((η b).2 = true ↔ v ∈ S)) := by
  unfold p2A_expo
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte, iff_true]
    rw [p2A_deg_eq_sum, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib,
      Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        have h := (p2A_expo_term_le (src b = v) ((η b).1 = true) (dst b = v)
          ((η b).2 = true)).2
        linarith)]
    apply forall_congr'
    intro b
    by_cases h1 : src b = v <;> by_cases h2 : dst b = v <;> by_cases h3 : (η b).1 = true <;>
      by_cases h4 : (η b).2 = true <;> simp [h1, h2, h3, h4]
  · simp only [hv, ↓reduceIte, iff_false, sub_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => (p2A_expo_term_le _ _ _ _).1)]
    apply forall_congr'
    intro b
    by_cases h1 : src b = v <;> by_cases h2 : dst b = v <;> by_cases h3 : (η b).1 = true <;>
      by_cases h4 : (η b).2 = true <;> simp [h1, h2, h3, h4]

omit [Fintype Λ] in
/-- (tex 298–300) "The unique assignment contributing to the constant term is `η_{e,v} = s_v`
at every incidence": all exponents vanish iff `η` is the assignment of `S`. -/
theorem p2A_expo_eq_zero_iff_all (src dst : B → Λ) (S : Finset Λ) (η : B → Bool × Bool) :
    p2A_expo src dst S η = 0 ↔ η = p2A_etaOf src dst S := by
  constructor
  · intro h
    funext b
    have h1 := ((p2A_expo_eq_zero_iff src dst S η (src b)).mp (congrFun h (src b)) b).1 rfl
    have h2 := ((p2A_expo_eq_zero_iff src dst S η (dst b)).mp (congrFun h (dst b)) b).2 rfl
    apply Prod.ext
    · rw [Bool.eq_iff_iff]
      simpa [p2A_etaOf] using h1
    · rw [Bool.eq_iff_iff]
      simpa [p2A_etaOf] using h2
  · rintro rfl
    funext v
    rw [Pi.zero_apply, p2A_expo_eq_zero_iff]
    intro b
    constructor
    · intro h
      subst h
      simp [p2A_etaOf]
    · intro h
      subst h
      simp [p2A_etaOf]

omit [Fintype Λ] in
/-- (tex 300–304) The weight of the contributing assignment is
`∏_{v ∈ S} a_v ∏_{b ⊆ S} w_b` (the paper: `t^{|S|} y^{3|S| - e_G(S)}`). -/
theorem p2A_wt_etaOf {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R) (w : B → R)
    (S : Finset Λ) :
    p2A_wt a w S (p2A_etaOf src dst S) = (∏ v ∈ S, a v) * ∏ b ∈ p2A_inner src dst S, w b := by
  unfold p2A_wt p2A_etaOf p2A_inner
  rw [Finset.prod_filter]
  simp only [decide_eq_true_eq]

/-- (tex 288–291) The exponents of `Φ_G` lie in the box `|r_v| ≤ d_v`. -/
theorem p2A_PhiL_inBox {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R) (w : B → R) :
    p2A_InBox (p2A_deg src dst) (p2A_PhiL src dst a w) := by
  classical
  intro r hr v
  rw [p2A_PhiL_expand] at hr
  have h : ∃ S η, p2A_expo src dst S η = r := by
    by_contra hcon
    push Not at hcon
    apply hr
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun η _ => by simp [hcon S η]
  obtain ⟨S, η, rfl⟩ := h
  exact p2A_expo_abs_le src dst S η v

/-- (tex 298–308) The constant term of `Φ_G` in all the auxiliary variables is the normalized
partition function: `CT_z Φ_G = Q_G`. Isolated vertices, multiple bonds and loops are
included. -/
theorem p2A_CT_PhiL {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R) (w : B → R) :
    p2A_CT (p2A_PhiL src dst a w) = p2A_QG src dst a w := by
  classical
  rw [p2A_CT, p2A_PhiL_expand, p2A_QG]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single (p2A_etaOf src dst S)]
  · have h := (p2A_expo_eq_zero_iff_all src dst S (p2A_etaOf src dst S)).mpr rfl
    simp only [h, ↓reduceIte]
    exact p2A_wt_etaOf src dst a w S
  · intro η _ hne
    have h : ¬ p2A_expo src dst S η = 0 := fun h =>
      hne ((p2A_expo_eq_zero_iff_all src dst S η).mp h)
    simp only [h, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `z^{n e_v} = z_v^n`. -/
theorem p2A_zmon_smul_single (k : Type*) [Field k] (v : Λ) (n : ℤ) :
    p2A_zmon k (n • Pi.single v (1 : ℤ)) = p2A_z k v ^ n := by
  rw [p2A_zmon, Finset.prod_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- `z^{e_v} = z_v`. -/
theorem p2A_zmon_single (k : Type*) [Field k] (v : Λ) :
    p2A_zmon k (Pi.single v (1 : ℤ)) = p2A_z k v := by
  have h := p2A_zmon_smul_single k v 1
  rwa [one_smul, zpow_one] at h

/-- The Laurent polynomial `Φ_G` goes to the product (eq:incidence-product) in `L_G`. -/
theorem p2A_laurent_PhiL {k : Type*} [Field k] (src dst : B → Λ) (a : Λ → k) (w : B → k) :
    p2A_laurent k Λ (p2A_PhiL src dst a w) = p2A_Phi src dst a w := by
  unfold p2A_PhiL p2A_Phi
  rw [map_mul, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [map_add, map_one, p2A_laurent_single, p2A_zmon_smul_single, zpow_neg, zpow_natCast]
  · apply Finset.prod_congr rfl
    intro b _
    rw [map_add, map_add, map_add, map_one, p2A_laurent_single, p2A_laurent_single,
      p2A_laurent_single, p2A_zmon_add, p2A_zmon_single, p2A_zmon_single, map_one, one_mul,
      one_mul, mul_assoc]

/-! ### The two forms of `Q_G` (eq:Qdef) -/

/-- (eq:Qdef), second form: `Q_G` is the sum over the spin variables `(s_v) ∈ {0,1}^Λ` of the
products of the vertex factors `a_v^{s_v}` and the edge factors `w_b^{s_v s_w}` (the paper:
`a_v = t y³`, `w_b = y⁻¹`). -/
theorem p2A_QG_eq_sum_spins {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R)
    (w : B → R) :
    p2A_QG src dst a w = ∑ s : Λ → Fin 2,
      (∏ v, a v ^ (s v : ℕ)) * ∏ b, w b ^ ((s (src b) : ℕ) * (s (dst b) : ℕ)) := by
  unfold p2A_QG
  refine Finset.sum_bij' (fun S _ => fun v => if v ∈ S then (1 : Fin 2) else 0)
    (fun s _ => Finset.univ.filter fun v => s v = 1) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_univ _
  · intro s _
    exact Finset.mem_univ _
  · intro S _
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  · intro s _
    funext v
    have h : ∀ x : Fin 2, (if x = 1 then (1 : Fin 2) else 0) = x := by
      rw [Fin.forall_fin_two]
      simp
    simpa using h (s v)
  · intro S _
    congr 1
    · rw [← Fintype.prod_ite_mem]
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v ∈ S <;> simp [hv]
    · rw [p2A_inner, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro b _
      by_cases h1 : src b ∈ S <;> by_cases h2 : dst b ∈ S <;> simp [h1, h2]

omit [Fintype Λ] in
/-- (tex 334) `0 ≤ e_G(S) ≤ 3|S|` when every degree is at most six. -/
theorem p2A_inner_card_le (src dst : B → Λ) (hdeg : ∀ v, p2A_deg src dst v ≤ 6)
    (S : Finset Λ) : (p2A_inner src dst S).card ≤ 3 * S.card := by
  have h1 : ∀ f : B → Λ, (Finset.univ.filter fun b => f b ∈ S).card =
      ∑ v ∈ S, (Finset.univ.filter fun b => f b = v).card := by
    intro f
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S) (fun b hb => by simpa using hb)]
    apply Finset.sum_congr rfl
    intro v hv
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨h ▸ hv, h⟩
  have h2 : (p2A_inner src dst S).card ≤ (Finset.univ.filter fun b => src b ∈ S).card :=
    Finset.card_le_card (by
      intro b hb
      simp only [p2A_inner, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb.1)
  have h3 : (p2A_inner src dst S).card ≤ (Finset.univ.filter fun b => dst b ∈ S).card :=
    Finset.card_le_card (by
      intro b hb
      simp only [p2A_inner, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb.2)
  have h4 : ∑ v ∈ S, p2A_deg src dst v ≤ ∑ _v ∈ S, 6 := Finset.sum_le_sum fun v _ => hdeg v
  have h5 : ∑ v ∈ S, p2A_deg src dst v =
      (Finset.univ.filter fun b => src b ∈ S).card +
        (Finset.univ.filter fun b => dst b ∈ S).card := by
    rw [h1 src, h1 dst, ← Finset.sum_add_distrib]
    rfl
  rw [Finset.sum_const, smul_eq_mul] at h4
  omega

/-- (eq:Qdef), equality of the two forms: with the vertex factor `t y³` and the edge factor
`y⁻¹`, `Q_G = Σ_S t^{|S|} y^{3|S| - e_G(S)}`, the value at `(t, y)` of the integer polynomial
`p2A_QZ` (so `Q_G ∈ ℤ[t, y]`, tex 337), whenever `e_G(S) ≤ 3|S|` for all `S`. -/
theorem p2A_ev_QZ {k : Type*} [Field k] (src dst : B → Λ)
    (h : ∀ S : Finset Λ, (p2A_inner src dst S).card ≤ 3 * S.card) (t y : k) (hy : y ≠ 0) :
    p2A_QG src dst (fun _ => t * y ^ 3) (fun _ => y⁻¹) = p2A_ev t y (p2A_QZ src dst) := by
  unfold p2A_QG p2A_QZ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  have h1 : p2A_ev t y (Polynomial.monomial S.card
      ((Polynomial.X : ℤ[X]) ^ (3 * S.card - (p2A_inner src dst S).card))) =
      y ^ (3 * S.card - (p2A_inner src dst S).card) * t ^ S.card := by
    simp [p2A_ev, Polynomial.eval₂_monomial]
  rw [h1, Finset.prod_const, Finset.prod_const, mul_pow, ← pow_mul]
  have h2 : y ^ (3 * S.card) =
      y ^ (3 * S.card - (p2A_inner src dst S).card) * y ^ (p2A_inner src dst S).card := by
    rw [← pow_add, Nat.sub_add_cancel (h S)]
  rw [h2, inv_pow]
  have h3 : y ^ (p2A_inner src dst S).card ≠ 0 := pow_ne_zero _ hy
  field_simp

/-- (tex 337) `Q_G(0, y) = 1`. -/
theorem p2A_QZ_eval_zero (src dst : B → Λ) : (p2A_QZ src dst).eval 0 = 1 := by
  unfold p2A_QZ
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (∅ : Finset Λ)]
  · simp
  · intro S _ hS
    rw [Polynomial.eval_monomial, zero_pow (Finset.card_ne_zero.mpr
      (Finset.nonempty_of_ne_empty hS)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- (tex 337) `Q_G = 1` at vanishing vertex activities, for arbitrary bond weights. -/
theorem p2A_QG_zero {R : Type*} [CommRing R] (src dst : B → Λ) (w : B → R) :
    p2A_QG src dst (fun _ => 0) w = 1 := by
  unfold p2A_QG
  rw [Finset.sum_eq_single (∅ : Finset Λ)]
  · simp [p2A_inner]
  · intro S _ hS
    obtain ⟨v, hv⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hv rfl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end Ising3D
