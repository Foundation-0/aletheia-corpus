import Ising.PaperII.Cubic.BoundaryRecursion.Recursion

/-!
# The functional form of the boundary recursion (stage AD)

`manuscript/cubic_ising_ams.tex`, tex 595-632: the algebra
`A_B = ℤ[t₁, t₂, t₃][x_v : v ∈ B]/(x_v² - 1 : v ∈ B)`.

* `cubAD_basis B`: `A_B` is a free `ℤ[t]`-module with basis `x^S`, `S ⊆ B`
  (`cubAD_basis_apply`), and `x^S x^T = x^{S △ T}` (`cubAD_mon_mul`);
* `cubAD_subst B U g`: the substitution `x_v ↦ x_{g(v)}`, `A_B → A_U`; with `g(v) = Lε + v` it
  sends `H_L` to `H_L((x_{Lε+v})_{v ∈ B_L})`;
* `cubAD_proj B U`: the `ℤ[t]`-linear map `π_B : A_U → A_B`, `x^S ↦ x^S` if `S ⊆ B` and `0`
  otherwise (tex 608-616);
* `cubAD_repr_H`: the coordinates of `H_L` are the boundary-source polynomials `N_L(S)`;
* `cubAD_boundary_functional`: eq. `bulk:boundary-functional`,
  `H_{2L} = π_B(∏_ε H_L((x_{Lε+v})_v) ∏_{{u,v} ∈ J_L} (1 + t_{uv} x_u x_v))`.

Proof structure: linear independence of the monomials uses the `ℤ[t]`-linear map
`cubAD_al_psi`, `c x^m ↦ c e_{odd support of m}`, which vanishes on the ideal `(x_v² - 1)`.
The functional form expands both products (`cubAD_al_prod_subst_H`, `cubAD_al_prod_cut`),
applies `π_B` termwise and matches the terms with those of the boundary recursion through the
bijection `S ↦ (S_ε(F, S))_ε` with inverse `p ↦ T_p △ ∂F` (`cubAD_al_sum_F`), where
`T_p = ⋃_ε (Lε + p_ε)` (`cubAD_al_T`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### The basis of `A_B` -/

/-- In a commutative monoid, if `f i * f i = 1` for all `i`, then
`(∏_{i ∈ S} f i) (∏_{i ∈ T} f i) = ∏_{i ∈ S △ T} f i`. -/
theorem cubAD_al_prod_mul_prod {ι M : Type*} [DecidableEq ι] [CommMonoid M] (f : ι → M)
    (hf : ∀ i, f i * f i = 1) (S T : Finset ι) :
    (∏ i ∈ S, f i) * ∏ i ∈ T, f i = ∏ i ∈ symmDiff S T, f i := by
  rw [← Finset.prod_union_inter, ← symmDiff_sup_inf S T,
    Finset.prod_union (disjoint_symmDiff_inf S T)]
  have h1 : (∏ i ∈ S ∩ T, f i) * ∏ i ∈ S ∩ T, f i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hf i
  change (∏ i ∈ symmDiff S T, f i) * (∏ i ∈ S ∩ T, f i) * ∏ i ∈ S ∩ T, f i = _
  rw [mul_assoc, h1, mul_one]

/-- The class of `x_v` in `A_B` squares to `1`. -/
theorem cubAD_al_mk_X_mul_self {B : Type*} (v : B) :
    Ideal.Quotient.mk (cubAD_sqIdeal B) (MvPolynomial.X v) *
      Ideal.Quotient.mk (cubAD_sqIdeal B) (MvPolynomial.X v) = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (cubAD_sqIdeal B)), Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨v, ?_⟩
  simp only [sq]

/-- `x^S` is the product of the classes of the variables `x_v`, `v ∈ S`. -/
theorem cubAD_al_mon_eq_prod {B : Type*} (S : Finset B) :
    cubAD_mon S = ∏ v ∈ S, Ideal.Quotient.mk (cubAD_sqIdeal B) (MvPolynomial.X v) := by
  rw [cubAD_mon, map_prod]

/-- The multiplication rule `x^S x^T = x^{S △ T}` of `A_B`. -/
theorem cubAD_al_mon_mul {B : Type*} [DecidableEq B] (S T : Finset B) :
    cubAD_mon S * cubAD_mon T = cubAD_mon (symmDiff S T) := by
  simp only [cubAD_al_mon_eq_prod]
  exact cubAD_al_prod_mul_prod _ cubAD_al_mk_X_mul_self S T

/-- The odd support `{v : m_v odd}` of an exponent vector `m`. -/
def cubAD_al_oddSupp {B : Type*} (m : B →₀ ℕ) : Finset B :=
  m.support.filter fun v ↦ Odd (m v)

/-- `v` lies in the odd support of `m` iff `m_v` is odd. -/
theorem cubAD_al_mem_oddSupp {B : Type*} (m : B →₀ ℕ) (v : B) :
    v ∈ cubAD_al_oddSupp m ↔ Odd (m v) := by
  rw [cubAD_al_oddSupp, Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ by simp [h0] at h, h⟩⟩

/-- The `ℤ[t]`-linear map `ψ : ℤ[t][x_v] → ⊕_{S} ℤ[t]`, `c x^m ↦ c e_{S(m)}`, where `S(m)` is the
odd support of the exponent vector `m`. -/
def cubAD_al_psi (B : Type*) : MvPolynomial B cubAD_R →ₗ[cubAD_R] (Finset B →₀ cubAD_R) :=
  Finsupp.lmapDomain cubAD_R cubAD_R cubAD_al_oddSupp ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv cubAD_R).toLinearMap

/-- `ψ(c x^m) = c e_{S(m)}`. -/
theorem cubAD_al_psi_monomial {B : Type*} (m : B →₀ ℕ) (c : cubAD_R) :
    cubAD_al_psi B (MvPolynomial.monomial m c) = Finsupp.single (cubAD_al_oddSupp m) c := by
  simp [cubAD_al_psi, ← MvPolynomial.single_eq_monomial]

/-- `ψ(p x_v²) = ψ(p)`: multiplying by `x_v²` does not change odd supports. -/
theorem cubAD_al_psi_mul_X_sq {B : Type*} [DecidableEq B] (v : B)
    (p : MvPolynomial B cubAD_R) :
    cubAD_al_psi B (p * MvPolynomial.X v ^ 2) = cubAD_al_psi B p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      cubAD_al_psi_monomial, cubAD_al_psi_monomial]
    congr 1
    ext w
    rw [cubAD_al_mem_oddSupp, cubAD_al_mem_oddSupp, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs
    · rw [Nat.odd_add]; simp
    · rw [add_zero]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq]

/-- `ψ` vanishes on the ideal `(x_v² - 1 : v ∈ B)`. -/
theorem cubAD_al_psi_ideal {B : Type*} [DecidableEq B] :
    ∀ a ∈ cubAD_sqIdeal B, cubAD_al_psi B a = 0 := by
  intro a ha
  suffices h : ∀ p, cubAD_al_psi B (p * a) = 0 by simpa using h 1
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    intro p
    rw [mul_sub, mul_one, map_sub, cubAD_al_psi_mul_X_sq, sub_self]
  | zero => intro p; rw [mul_zero, map_zero]
  | add x y _ _ hx hy => intro p; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro p; rw [smul_eq_mul, ← mul_assoc]; exact hx _

/-- `∏_{v ∈ S} x_v` is the monomial whose exponent vector is the indicator of `S`. -/
theorem cubAD_al_prod_X {B : Type*} [DecidableEq B] (S : Finset B) :
    (∏ v ∈ S, MvPolynomial.X v : MvPolynomial B cubAD_R) =
      MvPolynomial.monomial (∑ v ∈ S, Finsupp.single v 1) 1 := by
  rw [MvPolynomial.monomial_sum_one]
  rfl

/-- The odd support of the indicator of `S` is `S`. -/
theorem cubAD_al_oddSupp_indicator {B : Type*} [DecidableEq B] (S : Finset B) :
    cubAD_al_oddSupp (∑ v ∈ S, Finsupp.single v 1) = S := by
  ext w
  rw [cubAD_al_mem_oddSupp, Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h <;> simp [h]

section Generic

variable (B : Type*) [DecidableEq B]

/-- The monomials `x^S`, `S ⊆ B`, are linearly independent over `ℤ[t]` in `A_B`. -/
theorem cubAD_mon_linearIndependent :
    LinearIndependent cubAD_R (fun S : Finset B ↦ cubAD_mon S) := by
  rw [linearIndependent_iff']
  intro s g hg
  set q : MvPolynomial B cubAD_R := ∑ S ∈ s, g S • ∏ v ∈ S, MvPolynomial.X v with hq
  have hmk : Ideal.Quotient.mk (cubAD_sqIdeal B) q = 0 := by
    rw [← hg, hq, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [cubAD_mon, ← Ideal.Quotient.mkₐ_eq_mk cubAD_R, map_smul]
  have hψ : cubAD_al_psi B q = ∑ S ∈ s, g S • Finsupp.single S 1 := by
    rw [hq, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, cubAD_al_prod_X, cubAD_al_psi_monomial, cubAD_al_oddSupp_indicator]
  rw [cubAD_al_psi_ideal q (Ideal.Quotient.eq_zero_iff_mem.1 hmk)] at hψ
  intro S hS
  have := congrArg (fun f ↦ f S) hψ
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_apply', Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hS,
    ↓reduceIte] at this
  exact this.symm

/-- The monomials `x^S`, `S ⊆ B`, span `A_B` over `ℤ[t]`. -/
theorem cubAD_mon_span :
    ⊤ ≤ Submodule.span cubAD_R (Set.range fun S : Finset B ↦ cubAD_mon S) := by
  set W := Submodule.span cubAD_R (Set.range fun S : Finset B ↦ cubAD_mon S)
  have hX : ∀ n : B, ∀ x ∈ W,
      x * Ideal.Quotient.mk (cubAD_sqIdeal B) (MvPolynomial.X n) ∈ W := by
    intro n x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, rfl⟩ := hx
      have : Ideal.Quotient.mk (cubAD_sqIdeal B) (MvPolynomial.X n) = cubAD_mon {n} := by
        rw [cubAD_mon, Finset.prod_singleton]
      rw [this, cubAD_al_mon_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [zero_mul]; exact W.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact W.add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact W.smul_mem r hx
  rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk (cubAD_sqIdeal B) (MvPolynomial.C a) = a • cubAD_mon ∅ := by
      rw [cubAD_mon, Finset.prod_empty, map_one, ← MvPolynomial.algebraMap_eq,
        ← Ideal.Quotient.mkₐ_eq_mk cubAD_R, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact W.smul_mem a (Submodule.subset_span ⟨_, rfl⟩)
  | add p q hp hq => rw [map_add]; exact W.add_mem hp hq
  | mul_X p n hp => rw [map_mul]; exact hX n _ hp

/-- The basis `(x^S)_{S ⊆ B}` of the free `ℤ[t]`-module `A_B` (tex 602-604). -/
def cubAD_basis : Module.Basis (Finset B) cubAD_R (cubAD_Alg B) :=
  Module.Basis.mk (cubAD_mon_linearIndependent B) (cubAD_mon_span B)

/-- The basis vector indexed by `S` is the monomial `x^S`. -/
theorem cubAD_basis_apply (S : Finset B) : cubAD_basis B S = cubAD_mon S :=
  Module.Basis.mk_apply _ _ S

variable {B}

/-- The multiplication rule `x^S x^T = x^{S △ T}` of `A_B` (tex 604). -/
theorem cubAD_mon_mul (S T : Finset B) :
    cubAD_mon S * cubAD_mon T = cubAD_mon (symmDiff S T) :=
  cubAD_al_mon_mul S T

end Generic

/-! ### Variables indexed by sites -/

/-- `x_v² = 1` in `A_U`. -/
theorem cubAD_var_sq (U : Finset Site) (v : Site) : cubAD_var U v ^ 2 = 1 := by
  unfold cubAD_var
  split_ifs with h
  · rw [sq, cubAD_al_mk_X_mul_self]
  · exact one_pow 2

/-- For `T ⊆ U`, the monomial `∏_{v ∈ T} x_v` is the basis monomial `x^T` of `A_U`. -/
theorem cubAD_monS_eq_mon {U T : Finset Site} (hT : T ⊆ U) :
    cubAD_monS U T = cubAD_mon (T.subtype (· ∈ U)) := by
  rw [cubAD_al_mon_eq_prod, cubAD_monS]
  have h : ∀ v ∈ T.subtype (· ∈ U),
      Ideal.Quotient.mk (cubAD_sqIdeal U) (MvPolynomial.X v) = cubAD_var U v := by
    intro v _
    simp only [cubAD_var, v.2, ↓reduceDIte]
  rw [Finset.prod_congr rfl h, Finset.prod_subtype_eq_prod_filter,
    Finset.filter_true_of_mem hT]

/-- The multiplication rule for monomials indexed by sets of sites:
`x^S x^T = x^{S △ T}`. -/
theorem cubAD_monS_mul (U S T : Finset Site) :
    cubAD_monS U S * cubAD_monS U T = cubAD_monS U (symmDiff S T) :=
  cubAD_al_prod_mul_prod _ (fun v ↦ by rw [← sq, cubAD_var_sq]) S T

/-- The substitution `x_v ↦ x_{g(v)}` respects the relations `x_v² = 1`. -/
theorem cubAD_subst_aux (B U : Finset Site) (g : Site → Site) :
    ∀ a ∈ cubAD_sqIdeal B, MvPolynomial.aeval (fun v : B ↦ cubAD_var U (g v)) a = 0 := by
  have h : cubAD_sqIdeal B ≤
      RingHom.ker (MvPolynomial.aeval (fun v : B ↦ cubAD_var U (g v))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    simp [RingHom.mem_ker, cubAD_var_sq]
  exact fun a ha ↦ h ha

/-- The substitution homomorphism `A_B → A_U`, `x_v ↦ x_{g(v)}`; for `g(v) = Lε + v` it maps
`H_L` to `H_L((x_{Lε+v})_{v ∈ B_L})` (tex 625). -/
def cubAD_subst (B U : Finset Site) (g : Site → Site) : cubAD_Alg B →ₐ[cubAD_R] cubAD_Alg U :=
  Ideal.Quotient.liftₐ (cubAD_sqIdeal B) (MvPolynomial.aeval fun v : B ↦ cubAD_var U (g v))
    (cubAD_subst_aux B U g)

/-- The `ℤ[t]`-linear map `π_B : A_U → A_B` defined on basis monomials by `π_B(x^S) = x^S` if
`S ⊆ B` and `π_B(x^S) = 0` otherwise (tex 608-616). -/
def cubAD_proj (B U : Finset Site) : cubAD_Alg U →ₗ[cubAD_R] cubAD_Alg B :=
  (cubAD_basis U).constr cubAD_R fun S ↦
    if S.map (Function.Embedding.subtype _) ⊆ B then
      cubAD_monS B (S.map (Function.Embedding.subtype _))
    else 0

/-- `π_B` on monomials indexed by sets of sites `T ⊆ U`. -/
theorem cubAD_proj_monS {B U T : Finset Site} (hT : T ⊆ U) :
    cubAD_proj B U (cubAD_monS U T) = if T ⊆ B then cubAD_monS B T else 0 := by
  rw [cubAD_monS_eq_mon hT, ← cubAD_basis_apply, cubAD_proj, Module.Basis.constr_basis,
    Finset.subtype_map_of_mem fun x hx ↦ hT hx]

/-- The substitution on monomials: for `S ⊆ B` and `g` injective on `S`,
`x^S ↦ x^{g(S)}`. -/
theorem cubAD_subst_monS {B U S : Finset Site} (g : Site → Site) (hS : S ⊆ B)
    (hg : Set.InjOn g ↑S) :
    cubAD_subst B U g (cubAD_monS B S) = cubAD_monS U (S.image g) := by
  rw [cubAD_monS, map_prod, cubAD_monS, Finset.prod_image hg]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvB : v ∈ B := hS hv
  have h : cubAD_var B v = Ideal.Quotient.mk _ (MvPolynomial.X ⟨v, hvB⟩) := by
    simp only [cubAD_var, hvB, ↓reduceDIte]
  rw [h]
  change MvPolynomial.aeval (fun v : B ↦ cubAD_var U (g v)) (MvPolynomial.X ⟨v, hvB⟩) = _
  rw [MvPolynomial.aeval_X]

/-- The coordinates of `H_L` in the basis `(x^S)_{S ⊆ B_L}` are the boundary-source polynomials
`N_L(S)` (tex 605-606). -/
theorem cubAD_repr_H (L : ℕ) (S : Finset (cubAD_bdryCube L)) :
    (cubAD_basis (cubAD_bdryCube L)).repr (cubAD_H L) S =
      cubAD_N L (S.map (Function.Embedding.subtype _)) := by
  have hH : cubAD_H L = ∑ T ∈ (cubAD_bdryCube L).powerset,
      cubAD_N L T • cubAD_basis (cubAD_bdryCube L) (T.subtype (· ∈ cubAD_bdryCube L)) := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [cubAD_basis_apply, cubAD_monS_eq_mon (Finset.mem_powerset.1 hT)]
  have hS : (S.map (Function.Embedding.subtype _)).subtype (· ∈ cubAD_bdryCube L) = S := by
    ext x
    simp
  have hr : (cubAD_basis (cubAD_bdryCube L)).repr (cubAD_H L) =
      ∑ T ∈ (cubAD_bdryCube L).powerset,
        cubAD_N L T • Finsupp.single (T.subtype (· ∈ cubAD_bdryCube L)) 1 := by
    rw [hH]
    refine (map_sum (cubAD_basis (cubAD_bdryCube L)).repr _ _).trans
      (Finset.sum_congr rfl fun T _ ↦ ?_)
    rw [LinearEquiv.map_smul, Module.Basis.repr_self]
  rw [hr, Finset.sum_apply']
  simp only [Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (S.map (Function.Embedding.subtype _))]
  · rw [hS]; simp only [↓reduceIte]
  · intro T hT hne
    have : T.subtype (· ∈ cubAD_bdryCube L) ≠ S := by
      intro h
      apply hne
      rw [← h, Finset.subtype_map_of_mem fun x hx ↦ Finset.mem_powerset.1 hT hx]
    simp only [this, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_powerset.2 fun x hx ↦ Finset.property_of_mem_map_subtype S hx) h

/-! ### The functional form of the boundary recursion -/

/-- The edge monomial of a non-loop `e` is the monomial of its two endpoints. -/
theorem cubAD_al_edgeMon_eq (U : Finset Site) {e : Sym2 Site} (he : ¬ e.IsDiag) :
    cubAD_edgeMon U e = cubAD_monS U e.toFinset := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := fun h ↦ he (Sym2.mk_isDiag_iff.2 h)
    have : (s(x, y) : Sym2 Site).toFinset = {x, y} := by
      ext v
      simp [Sym2.mem_toFinset]
    rw [this, cubAD_monS, Finset.prod_pair hxy]
    rfl

/-- Adding an edge `e ∉ F` toggles the parity at its endpoints:
`∂(F ∪ {e}) = e △ ∂F`. -/
theorem cubAD_al_bdry_insert {V : Type*} [DecidableEq V] {e : Sym2 V} {F : Finset (Sym2 V)}
    (he : e ∉ F) : cubAA_bdry (insert e F) = symmDiff e.toFinset (cubAA_bdry F) := by
  ext v
  rw [cubAA_mem_bdry, Finset.mem_symmDiff, cubAA_mem_bdry, Sym2.mem_toFinset]
  have hdeg : cubAA_deg (insert e F) v = cubAA_deg F v + if v ∈ e then 1 else 0 := by
    unfold cubAA_deg
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun h' ↦ he (Finset.mem_filter.1 h').1)]
    · rw [add_zero]
  rw [hdeg]
  split_ifs with h
  · rw [Nat.odd_add_one]; tauto
  · rw [add_zero]; tauto

/-- For a loopless edge set `F`, `∏_{e ∈ F} x_u x_v = x^{∂F}`. -/
theorem cubAD_al_prod_edgeMon (U : Finset Site) (F : Finset (Sym2 Site))
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∏ e ∈ F, cubAD_edgeMon U e = cubAD_monS U (cubAA_bdry F) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty, cubAA_bdry_empty, cubAD_monS, Finset.prod_empty]
  | insert e F he ih =>
    rw [Finset.prod_insert he, ih (fun e' he' ↦ hF e' (Finset.mem_insert_of_mem he')),
      cubAD_al_edgeMon_eq U (hF e (Finset.mem_insert_self e F)), cubAD_monS_mul,
      cubAD_al_bdry_insert he]

/-- Expansion of the cut factor:
`∏_{e ∈ J} (1 + t_e x_u x_v) = Σ_{F ⊆ J} t^F x^{∂F}` for a loopless edge set `J`. -/
theorem cubAD_al_prod_cut (U : Finset Site) (J : Finset (Sym2 Site))
    (hJ : ∀ e ∈ J, ¬ e.IsDiag) :
    ∏ e ∈ J, (1 + (MvPolynomial.X (cubAA_dir e) : cubAD_R) • cubAD_edgeMon U e) =
      ∑ F ∈ J.powerset, cubAD_tPow F • cubAD_monS U (cubAA_bdry F) := by
  rw [Finset.prod_one_add (R := cubAD_Alg U)]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.prod_smul, cubAD_tPow,
    cubAD_al_prod_edgeMon U F (fun e he ↦ hJ e (Finset.mem_powerset.1 hF he))]

/-- The union `T_p = ⋃_ε (Lε + p_ε)` of the translates of a family `p` of subsets of `C_L`. -/
def cubAD_al_T (L : ℕ) (p : (Fin 3 → Fin 2) → Finset Site) : Finset Site :=
  Finset.univ.biUnion fun ε ↦ (p ε).image (· + cubAD_shift L ε)

/-- The child source is the translate of the piece of `S △ ∂F` in the subcube `C_{L,ε}`. -/
theorem cubAD_al_childSource_eq (L : ℕ) (ε : Fin 3 → Fin 2) (F : Finset (Sym2 Site))
    (S : Finset Site) :
    cubAD_childSource L ε F S =
      (symmDiff S (cubAA_bdry F) ∩ cubAD_subcube L ε).image (· - cubAD_shift L ε) := by
  rw [cubAD_childSource]
  congr 1
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_inter]
  tauto

/-- Reassembling the pieces: for `X ⊆ C_{2L}`, `⋃_ε (Lε + ((X ∩ C_{L,ε}) - Lε)) = X`. -/
theorem cubAD_al_T_pieces {L : ℕ} {X : Finset Site} (hX : X ⊆ cubAD_cube (2 * L)) :
    cubAD_al_T L (fun ε ↦ (X ∩ cubAD_subcube L ε).image (· - cubAD_shift L ε)) = X := by
  ext v
  simp only [cubAD_al_T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.image_image]
  have h : ∀ ε : Fin 3 → Fin 2, (X ∩ cubAD_subcube L ε).image
      ((· + cubAD_shift L ε) ∘ (· - cubAD_shift L ε)) = X ∩ cubAD_subcube L ε := by
    intro ε
    simp [Function.comp_def]
  simp only [h, Finset.mem_inter]
  constructor
  · rintro ⟨ε, hv, _⟩
    exact hv
  · intro hv
    have hv2 := hX hv
    rw [← cubAD_biUnion_subcube L 2, Finset.mem_biUnion] at hv2
    obtain ⟨ε, _, hε⟩ := hv2
    exact ⟨ε, hv, hε⟩

/-- The piece of `T_p` in the subcube `C_{L,ε}`, translated back, is `p_ε` (for `p_ε ⊆ C_L`). -/
theorem cubAD_al_piece_T {L : ℕ} (p : (Fin 3 → Fin 2) → Finset Site)
    (hp : ∀ ε, p ε ⊆ cubAD_cube L) (ε : Fin 3 → Fin 2) :
    (cubAD_al_T L p ∩ cubAD_subcube L ε).image (· - cubAD_shift L ε) = p ε := by
  have h1 : cubAD_al_T L p ∩ cubAD_subcube L ε = (p ε).image (· + cubAD_shift L ε) := by
    ext v
    simp only [Finset.mem_inter, cubAD_al_T, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ε', hv⟩, hvε⟩
      by_cases h : ε' = ε
      · subst h
        exact hv
      · exfalso
        have hv' : v ∈ cubAD_subcube L ε' := Finset.image_subset_image (hp ε') hv
        exact Finset.disjoint_left.1 (cubAD_subcube_disjoint h) hv' hvε
    · intro hv
      exact ⟨⟨ε, hv⟩, Finset.image_subset_image (hp ε) hv⟩
  rw [h1, Finset.image_image]
  simp [Function.comp_def]

/-- `T_p ⊆ U` when every `p_ε ⊆ B_L`. -/
theorem cubAD_al_T_subset_U {L : ℕ} {p : (Fin 3 → Fin 2) → Finset Site}
    (hp : ∀ ε, p ε ⊆ cubAD_bdryCube L) : cubAD_al_T L p ⊆ cubAD_U L := by
  intro v hv
  simp only [cubAD_al_T, cubAD_U, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hv ⊢
  obtain ⟨ε, w, hw, rfl⟩ := hv
  exact ⟨ε, w, hp ε hw, rfl⟩

/-- Expansion of the product of the substituted `H_L`:
`∏_ε H_L((x_{Lε+v})_v) = Σ_p (∏_ε N_L(p_ε)) x^{T_p}`. -/
theorem cubAD_al_prod_subst_H (L : ℕ) :
    ∏ ε : Fin 3 → Fin 2,
        cubAD_subst (cubAD_bdryCube L) (cubAD_U L) (· + cubAD_shift L ε) (cubAD_H L) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 → Fin 2 ↦ (cubAD_bdryCube L).powerset),
        (∏ ε, cubAD_N L (p ε)) • cubAD_monS (cubAD_U L) (cubAD_al_T L p) := by
  have h1 : ∀ ε : Fin 3 → Fin 2,
      cubAD_subst (cubAD_bdryCube L) (cubAD_U L) (· + cubAD_shift L ε) (cubAD_H L) =
        ∑ S ∈ (cubAD_bdryCube L).powerset,
          cubAD_N L S • cubAD_monS (cubAD_U L) (S.image (· + cubAD_shift L ε)) := by
    intro ε
    rw [cubAD_H, map_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [map_smul, cubAD_subst_monS _ (Finset.mem_powerset.1 hS)
      (fun x _ y _ h ↦ add_right_cancel h)]
  rw [Finset.prod_congr rfl fun ε _ ↦ h1 ε, Finset.prod_univ_sum (R := cubAD_Alg (cubAD_U L))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.prod_smul]
  congr 1
  have hp' : ∀ ε, p ε ⊆ cubAD_cube L := fun ε ↦
    (Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hp ε)).trans (cubAD_bdryCube_subset L)
  rw [cubAD_monS, cubAD_al_T, Finset.prod_biUnion]
  · rfl
  · intro ε _ ε' _ hne
    exact Disjoint.mono (Finset.image_subset_image (hp' ε)) (Finset.image_subset_image (hp' ε'))
      (cubAD_subcube_disjoint hne)

/-- For `S ⊆ B_{2L}` and `F ⊆ J_L`, reassembling the child sources gives
`T_{(S_ε(F, S))_ε} = S △ ∂F`. -/
theorem cubAD_al_T_childSource {L : ℕ} {F : Finset (Sym2 Site)} (hF : F ⊆ cubAD_cut L)
    {S : Finset Site} (hS : S ⊆ cubAD_bdryCube (2 * L)) :
    cubAD_al_T L (fun ε ↦ cubAD_childSource L ε F S) = symmDiff S (cubAA_bdry F) := by
  have hFC : cubAA_bdry F ⊆ cubAD_cube (2 * L) :=
    (cubAA_bdry_subset_verts F).trans ((cubAA_verts_mono (hF.trans
      (Finset.filter_subset _ _))).trans (cubAD_verts_latticeEdges_subset _))
  have hSC : S ⊆ cubAD_cube (2 * L) := hS.trans (cubAD_bdryCube_subset _)
  simp only [cubAD_al_childSource_eq]
  exact cubAD_al_T_pieces (symmDiff_le_sup.trans (Finset.union_subset hSC hFC))

/-- For `p_ε ⊆ C_L`, the child sources of `T_p △ ∂F` are the `p_ε`. -/
theorem cubAD_al_childSource_T {L : ℕ} (F : Finset (Sym2 Site))
    {p : (Fin 3 → Fin 2) → Finset Site} (hp : ∀ ε, p ε ⊆ cubAD_cube L) (ε : Fin 3 → Fin 2) :
    cubAD_childSource L ε F (symmDiff (cubAD_al_T L p) (cubAA_bdry F)) = p ε := by
  rw [cubAD_al_childSource_eq, symmDiff_symmDiff_cancel_right, cubAD_al_piece_T p hp ε]

/-- The bijection step of the functional form, for one `F ⊆ J_L`:
`Σ_{S ⊆ B_{2L}} t^F ∏_ε N_L(S_ε(F, S)) x^S = Σ_p (∏_ε N_L(p_ε)) t^F π_B(x^{T_p △ ∂F})`. -/
theorem cubAD_al_sum_F {L : ℕ} (hL : 1 ≤ L) {F : Finset (Sym2 Site)} (hF : F ⊆ cubAD_cut L) :
    ∑ S ∈ (cubAD_bdryCube (2 * L)).powerset,
        (cubAD_tPow F * ∏ ε : Fin 3 → Fin 2, cubAD_N L (cubAD_childSource L ε F S)) •
          cubAD_monS (cubAD_bdryCube (2 * L)) S =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 → Fin 2 ↦ (cubAD_bdryCube L).powerset),
        ((∏ ε, cubAD_N L (p ε)) * cubAD_tPow F) •
          (if symmDiff (cubAD_al_T L p) (cubAA_bdry F) ⊆ cubAD_bdryCube (2 * L) then
            cubAD_monS (cubAD_bdryCube (2 * L)) (symmDiff (cubAD_al_T L p) (cubAA_bdry F))
          else 0) := by
  have hpC : ∀ p ∈ Fintype.piFinset (fun _ : Fin 3 → Fin 2 ↦ (cubAD_bdryCube L).powerset),
      ∀ ε, p ε ⊆ cubAD_cube L := fun p hp ε ↦
    (Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hp ε)).trans (cubAD_bdryCube_subset L)
  simp only [smul_ite_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S ε ↦ cubAD_childSource L ε F S)
    (fun p ↦ symmDiff (cubAD_al_T L p) (cubAA_bdry F)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_powerset.1 hS
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun ε ↦
      Finset.mem_powerset.2 (cubAD_childSource_subset hL ε hF hS'), ?_⟩
    rw [cubAD_al_T_childSource hF hS', symmDiff_symmDiff_cancel_right]
    exact hS'
  · intro p hp
    exact Finset.mem_powerset.2 (Finset.mem_filter.1 hp).2
  · intro S hS
    rw [cubAD_al_T_childSource hF (Finset.mem_powerset.1 hS), symmDiff_symmDiff_cancel_right]
  · intro p hp
    funext ε
    exact cubAD_al_childSource_T F (hpC p (Finset.mem_filter.1 hp).1) ε
  · intro S hS
    rw [cubAD_al_T_childSource hF (Finset.mem_powerset.1 hS), symmDiff_symmDiff_cancel_right,
      mul_comm (cubAD_tPow F)]

/-- The functional form of the boundary recursion (eq. `bulk:boundary-functional`,
tex 617-632): with `U = ⋃_ε (Lε + B_L)` and `B = B_{2L}`,
`H_{2L} = π_B(∏_{ε ∈ {0,1}³} H_L((x_{Lε+v})_{v ∈ B_L}) ∏_{{u,v} ∈ J_L} (1 + t_{uv} x_u x_v))`. -/
theorem cubAD_boundary_functional (L : ℕ) (hL : 1 ≤ L) :
    cubAD_H (2 * L) = cubAD_proj (cubAD_bdryCube (2 * L)) (cubAD_U L)
      ((∏ ε : Fin 3 → Fin 2,
          cubAD_subst (cubAD_bdryCube L) (cubAD_U L) (· + cubAD_shift L ε) (cubAD_H L)) *
        ∏ e ∈ cubAD_cut L,
          (1 + (MvPolynomial.X (cubAA_dir e) : cubAD_R) • cubAD_edgeMon (cubAD_U L) e)) := by
  have hJ : ∀ e ∈ cubAD_cut L, ¬ e.IsDiag := fun e he ↦
    (latticeEdges_valid _ e (Finset.filter_subset _ _ he)).1
  rw [cubAD_al_prod_subst_H, cubAD_al_prod_cut _ _ hJ,
    Finset.sum_mul_sum (R := cubAD_Alg (cubAD_U L))]
  simp only [smul_mul_smul_comm, cubAD_monS_mul]
  rw [map_sum (cubAD_proj (cubAD_bdryCube (2 * L)) (cubAD_U L))]
  have hU : ∀ p ∈ Fintype.piFinset (fun _ : Fin 3 → Fin 2 ↦ (cubAD_bdryCube L).powerset),
      ∀ F ∈ (cubAD_cut L).powerset, symmDiff (cubAD_al_T L p) (cubAA_bdry F) ⊆ cubAD_U L := by
    intro p hp F hF
    refine symmDiff_le_sup.trans (Finset.union_subset ?_ ?_)
    · exact cubAD_al_T_subset_U fun ε ↦ Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hp ε)
    · exact (cubAA_bdry_subset_verts F).trans
        ((cubAA_verts_mono (Finset.mem_powerset.1 hF)).trans (cubAD_verts_cut_subset_U hL))
  have hH : cubAD_H (2 * L) = ∑ S ∈ (cubAD_bdryCube (2 * L)).powerset,
      ∑ F ∈ (cubAD_cut L).powerset,
        (cubAD_tPow F * ∏ ε : Fin 3 → Fin 2, cubAD_N L (cubAD_childSource L ε F S)) •
          cubAD_monS (cubAD_bdryCube (2 * L)) S := by
    rw [cubAD_H]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [cubAD_boundary_recursion L hL S (Finset.mem_powerset.1 hS), Finset.sum_smul]
  rw [hH, Finset.sum_comm,
    Finset.sum_congr rfl fun F hF ↦ cubAD_al_sum_F hL (Finset.mem_powerset.1 hF),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [map_sum (cubAD_proj (cubAD_bdryCube (2 * L)) (cubAD_U L))]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [LinearMap.map_smul, cubAD_proj_monS (hU p hp F hF)]

end

end Ising3D
