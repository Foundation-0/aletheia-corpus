import Ising.Shared.Theta.Growth.CoordinateY

/-!
# Stage C3, part 1: norm valuations and Artin–Schreier steps

Generic tools for the place `y = ∞` of the fields `L_N` of Lemma 6.2 of the article on the cubic
Ising model. For an intermediate field `K` of `F₂((y))/F₂(y)` put `V_K(x) = -deg N_{K/F₂(y)}(x)`
(`artTowerC3_V`); it is multiplicative on `K^×`. We record when it is an additive valuation
(`artTowerC3_Ultra`: the ultrametric inequality) and how this propagates through a quadratic
Artin–Schreier step `K' = K ⊕ K W`, `W² + W = a ∈ K`:

* `artTowerC3_norm_quad`: `N_{K'/F₂(y)}(α + β W) = N_{K/F₂(y)}(α² + αβ + β² a)` (transitivity of
  the norm, `Algebra.norm_norm`, and the `2 × 2` determinant in the basis `1, W`).
* `artTowerC3_step_V`: if `V_K` is ultrametric and `V_K(a)` is odd and negative, then
  `V_{K'}(α + β W) = min(2 V_K(α), 2 V_K(β) + V_K(a))` (the two values have different parity
  and the cross term `V(αβ)` lies strictly above their mean), hence `V_{K'}` is ultrametric
  (`artTowerC3_step_ultra`), its residue field is still `F₂` and it takes every integer value.
* Artin–Schreier reduction (`artTowerC3_reduce`): with residue field `F₂` and value group `ℤ`, any
  `a ∈ K` can be changed by an element `c² + c` without lowering `V_K(a)` until `V_K(a) ≥ 0` or
  `V_K(a)` is odd; values `V_K(g² + g)` are even or nonnegative (`artTowerC3_wp_val`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The norm-degree function -/

open Classical in
/-- `V_K(x) = -deg N_{K/F₂(y)}(x)` for `x ∈ K`, and `0` for `x ∉ K`. -/
noncomputable def artTowerC3_V (K : IntermediateField 𝔽 Ω) (x : Ω) : ℤ :=
  if h : x ∈ K then -(Algebra.norm 𝔽 (⟨x, h⟩ : K)).intDegree else 0

/-- `V_K` on elements of `K`. -/
theorem artTowerC3_V_def (K : IntermediateField 𝔽 Ω) {x : Ω} (hx : x ∈ K) :
    artTowerC3_V K x = -(Algebra.norm 𝔽 (⟨x, hx⟩ : K)).intDegree := by
  simp only [artTowerC3_V, hx, ↓reduceDIte]

/-- Characteristic two in `F₂((y))`. -/
theorem artTowerC3_two : (2 : Ω) = 0 := by
  have := modTwo_laurent_charP
  exact CharTwo.two_eq_zero

/-- In characteristic two, `x + y = 0` forces `y = x`. -/
theorem artTowerC3_eq_of_add_eq_zero {x y : Ω} (h : x + y = 0) : y = x := by
  linear_combination h - x * artTowerC3_two

variable {K K' : IntermediateField 𝔽 Ω}

/-- `V_K` is multiplicative on nonzero elements. -/
theorem artTowerC3_V_mul [FiniteDimensional 𝔽 K] {x y : Ω} (hx : x ∈ K) (hy : y ∈ K)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    artTowerC3_V K (x * y) = artTowerC3_V K x + artTowerC3_V K y := by
  rw [artTowerC3_V_def K hx, artTowerC3_V_def K hy, artTowerC3_V_def K (mul_mem hx hy)]
  have h1 : (⟨x * y, mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  have hx1 : Algebra.norm 𝔽 (⟨x, hx⟩ : K) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr fun h ↦ hx0 (congrArg Subtype.val h)
  have hy1 : Algebra.norm 𝔽 (⟨y, hy⟩ : K) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr fun h ↦ hy0 (congrArg Subtype.val h)
  rw [h1, map_mul, RatFunc.intDegree_mul hx1 hy1]
  ring

/-- `V_K(1) = 0`. -/
theorem artTowerC3_V_one : artTowerC3_V K 1 = 0 := by
  rw [artTowerC3_V_def K (one_mem K)]
  have h1 : (⟨1, one_mem K⟩ : K) = 1 := rfl
  rw [h1, map_one, RatFunc.intDegree_one, neg_zero]

/-- `V_K(xⁿ) = n V_K(x)`. -/
theorem artTowerC3_V_pow [FiniteDimensional 𝔽 K] {x : Ω} (hx : x ∈ K) (hx0 : x ≠ 0) (n : ℕ) :
    artTowerC3_V K (x ^ n) = n * artTowerC3_V K x := by
  induction n with
  | zero => rw [pow_zero, artTowerC3_V_one]; simp
  | succ n ih =>
    rw [pow_succ, artTowerC3_V_mul (pow_mem hx n) hx (pow_ne_zero n hx0) hx0, ih]
    push_cast
    ring

/-- `V_K(x⁻¹) = -V_K(x)`. -/
theorem artTowerC3_V_inv [FiniteDimensional 𝔽 K] {x : Ω} (hx : x ∈ K) (hx0 : x ≠ 0) :
    artTowerC3_V K x⁻¹ = -artTowerC3_V K x := by
  have h := artTowerC3_V_mul (inv_mem hx) hx (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0, artTowerC3_V_one] at h
  linarith

/-- `V_K(x / y) = V_K(x) - V_K(y)`. -/
theorem artTowerC3_V_div [FiniteDimensional 𝔽 K] {x y : Ω} (hx : x ∈ K) (hy : y ∈ K)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    artTowerC3_V K (x / y) = artTowerC3_V K x - artTowerC3_V K y := by
  rw [div_eq_mul_inv, artTowerC3_V_mul hx (inv_mem hy) hx0 (inv_ne_zero hy0),
    artTowerC3_V_inv hy hy0]
  ring

/-- `deg (rⁿ) = n deg r` for rational functions. -/
theorem artTowerC3_intDegree_pow (r : 𝔽) (n : ℕ) : (r ^ n).intDegree = n * r.intDegree := by
  rcases eq_or_ne r 0 with rfl | hr
  · rcases n with _ | n
    · simp
    · rw [zero_pow (Nat.succ_ne_zero n), RatFunc.intDegree_zero]
      simp
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hr) hr, ih]
      push_cast
      ring

/-- On rational functions, `V_K(r) = [K : F₂(y)] · (-deg r)`. -/
theorem artTowerC3_V_algebraMap (r : 𝔽) :
    artTowerC3_V K (algebraMap 𝔽 Ω r) = Module.finrank 𝔽 K * -r.intDegree := by
  rw [artTowerC3_V_def K (IntermediateField.algebraMap_mem K r)]
  have h1 : (⟨algebraMap 𝔽 Ω r, IntermediateField.algebraMap_mem K r⟩ : K) = algebraMap 𝔽 K r :=
    rfl
  rw [h1, Algebra.norm_algebraMap, artTowerC3_intDegree_pow]
  ring

/-! ## Ultrametric functions and lower bounds -/

/-- The ultrametric inequality for `V_K` on `K`. -/
def artTowerC3_Ultra (K : IntermediateField 𝔽 Ω) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
    min (artTowerC3_V K x) (artTowerC3_V K y) ≤ artTowerC3_V K (x + y)

/-- The lower bound `x = 0 ∨ e ≤ V_K(x)`, stable under sums when `V_K` is ultrametric. -/
def artTowerC3_Ge (K : IntermediateField 𝔽 Ω) (x : Ω) (e : ℤ) : Prop :=
  x = 0 ∨ e ≤ artTowerC3_V K x

/-- `0` satisfies every lower bound. -/
theorem artTowerC3_Ge_zero (e : ℤ) : artTowerC3_Ge K 0 e := Or.inl rfl

/-- A nonzero element satisfies the lower bound given by its own value. -/
theorem artTowerC3_Ge_self (x : Ω) : artTowerC3_Ge K x (artTowerC3_V K x) := Or.inr le_rfl

/-- Lower bounds can be weakened. -/
theorem artTowerC3_Ge_mono {x : Ω} {e e' : ℤ} (h : artTowerC3_Ge K x e) (he : e' ≤ e) :
    artTowerC3_Ge K x e' := h.imp id fun h ↦ he.trans h

/-- Lower bounds are stable under sums (ultrametric inequality). -/
theorem artTowerC3_Ge_add (hU : artTowerC3_Ultra K) {x y : Ω} (hx : x ∈ K) (hy : y ∈ K) {e : ℤ}
    (h1 : artTowerC3_Ge K x e) (h2 : artTowerC3_Ge K y e) : artTowerC3_Ge K (x + y) e := by
  rcases h1 with rfl | h1
  · rwa [zero_add]
  rcases h2 with rfl | h2
  · rw [add_zero]; exact Or.inr h1
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add]; exact Or.inr h2
  by_cases hy0 : y = 0
  · subst hy0; rw [add_zero]; exact Or.inr h1
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  exact Or.inr ((le_min h1 h2).trans (hU x hx y hy hx0 hy0 hxy))

/-- Lower bounds are stable under finite sums. -/
theorem artTowerC3_Ge_sum (hU : artTowerC3_Ultra K) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, f i ∈ K) {e : ℤ} (h : ∀ i ∈ s, artTowerC3_Ge K (f i) e) :
    artTowerC3_Ge K (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact artTowerC3_Ge_zero e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine artTowerC3_Ge_add hU (hf i (Finset.mem_insert_self i s))
      (sum_mem fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Lower bounds multiply. -/
theorem artTowerC3_Ge_mul [FiniteDimensional 𝔽 K] {x y : Ω} (hx : x ∈ K) (hy : y ∈ K) {e e' : ℤ}
    (h1 : artTowerC3_Ge K x e) (h2 : artTowerC3_Ge K y e') : artTowerC3_Ge K (x * y) (e + e') := by
  rcases h1 with rfl | h1
  · rw [zero_mul]; exact artTowerC3_Ge_zero _
  rcases h2 with rfl | h2
  · rw [mul_zero]; exact artTowerC3_Ge_zero _
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_mul]; exact artTowerC3_Ge_zero _
  by_cases hy0 : y = 0
  · subst hy0; rw [mul_zero]; exact artTowerC3_Ge_zero _
  refine Or.inr ?_
  rw [artTowerC3_V_mul hx hy hx0 hy0]
  omega

/-- **Strict ultrametric inequality**: if `V(x) < V(y)` then `x + y ≠ 0` and
`V(x + y) = V(x)`. -/
theorem artTowerC3_strict (hU : artTowerC3_Ultra K) {x y : Ω} (hx : x ∈ K) (hy : y ∈ K)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hlt : artTowerC3_V K x < artTowerC3_V K y) :
    x + y ≠ 0 ∧ artTowerC3_V K (x + y) = artTowerC3_V K x := by
  have hxy : x + y ≠ 0 := by
    intro h
    rw [artTowerC3_eq_of_add_eq_zero h] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · have h1 : x = (x + y) + y := by linear_combination -(y * artTowerC3_two)
    have h2 := hU (x + y) (add_mem hx hy) y hy hxy hy0 (by rw [← h1]; exact hx0)
    rw [← h1] at h2
    by_contra hc
    push Not at hc
    have : min (artTowerC3_V K (x + y)) (artTowerC3_V K y) > artTowerC3_V K x :=
      lt_min hc hlt
    omega
  · have h2 := hU x hx y hy hx0 hy0 hxy
    rw [min_eq_left hlt.le] at h2
    exact h2

/-! ## The norm in a quadratic step -/

/-- **The norm in a quadratic step.** If `K ≤ K'`, `W ∈ K' \ K`, `W² + W = a ∈ K` and every element
of `K'` is `α + β W` with `α, β ∈ K`, then `N_{K'/F₂(y)}(α + βW) = N_{K/F₂(y)}(α² + αβ + β²a)`. -/
theorem artTowerC3_norm_quad (hKK' : K ≤ K') {W a : Ω} (hW : W ∈ K') (hWK : W ∉ K)
    (hrep : ∀ x ∈ K', ∃ α ∈ K, ∃ β ∈ K, x = α + β * W) (ha : a ∈ K) (hWa : W ^ 2 + W = a)
    {α β : Ω} (hα : α ∈ K) (hβ : β ∈ K) :
    Algebra.norm 𝔽 (⟨α + β * W, add_mem (hKK' hα) (mul_mem (hKK' hβ) hW)⟩ : K') =
      Algebra.norm 𝔽 (⟨α ^ 2 + α * β + β ^ 2 * a,
        add_mem (add_mem (pow_mem hα 2) (mul_mem hα hβ)) (mul_mem (pow_mem hβ 2) ha)⟩ : K) := by
  let _ : Algebra K K' := (IntermediateField.inclusion hKK').toRingHom.toAlgebra
  let _ : Module K K' := Algebra.toModule
  have _ : IsScalarTower 𝔽 K K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsmul : ∀ (c : K) (x : K'), ((c • x : K') : Ω) = (c : Ω) * (x : Ω) := fun _ _ ↦ rfl
  set W' : K' := ⟨W, hW⟩ with hW'
  have hli : LinearIndependent K ![(1 : K'), W'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : (s : Ω) + (t : Ω) * W = 0 := by
      have := congrArg Subtype.val hst
      rw [IntermediateField.coe_add, hsmul, hsmul] at this
      simpa using this
    by_cases ht : t = 0
    · subst ht
      refine ⟨Subtype.ext ?_, rfl⟩
      simpa using h0
    · exfalso
      have ht' : (t : Ω) ≠ 0 := fun h ↦ ht (Subtype.ext h)
      have hWe : W = -(s : Ω) / t := by
        field_simp
        linear_combination h0
      exact hWK (hWe ▸ div_mem (neg_mem s.2) t.2)
  have hsp : ⊤ ≤ Submodule.span K (Set.range ![(1 : K'), W']) := by
    intro x _
    obtain ⟨α', hα', β', hβ', hx⟩ := hrep x x.2
    have hx' : x = (⟨α', hα'⟩ : K) • (1 : K') + (⟨β', hβ'⟩ : K) • W' := by
      apply Subtype.ext
      rw [IntermediateField.coe_add, hsmul, hsmul, hx]
      simp [hW']
    rw [hx']
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b := Module.Basis.mk hli hsp
  have hb0 : b 0 = 1 := Module.Basis.mk_apply hli hsp 0
  have hb1 : b 1 = W' := Module.Basis.mk_apply hli hsp 1
  rw [← Algebra.norm_norm (R := 𝔽) (S := K)]
  congr 1
  set x : K' := ⟨α + β * W, add_mem (hKK' hα) (mul_mem (hKK' hβ) hW)⟩ with hx
  set A : K := ⟨α, hα⟩
  set B : K := ⟨β, hβ⟩
  set C : K := ⟨a, ha⟩
  have e0 : x * b 0 = A • b 0 + B • b 1 := by
    apply Subtype.ext
    rw [hb0, hb1, IntermediateField.coe_add, hsmul, hsmul]
    simp [hx, hW', A, B]
  have e1 : x * b 1 = (B * C) • b 0 + (A + B) • b 1 := by
    apply Subtype.ext
    rw [hb0, hb1, IntermediateField.coe_add, hsmul, hsmul]
    simp only [hx, hW', IntermediateField.coe_mul, IntermediateField.coe_add,
      IntermediateField.coe_one, A, B, C]
    rw [← hWa]
    linear_combination (-(β * W)) * artTowerC3_two
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, e0, e1]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply]
  apply Subtype.ext
  simp only [Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, zero_ne_one,
    one_ne_zero, mul_zero, add_zero, zero_add, AddSubgroupClass.coe_sub,
    IntermediateField.coe_mul, IntermediateField.coe_add, A, B, C]
  linear_combination (-(β ^ 2 * a)) * artTowerC3_two

/-- `V_{K'}(α + βW) = V_K(α² + αβ + β²a)` in a quadratic step. -/
theorem artTowerC3_V_quad (hKK' : K ≤ K') {W a : Ω} (hW : W ∈ K') (hWK : W ∉ K)
    (hrep : ∀ x ∈ K', ∃ α ∈ K, ∃ β ∈ K, x = α + β * W) (ha : a ∈ K) (hWa : W ^ 2 + W = a)
    {α β : Ω} (hα : α ∈ K) (hβ : β ∈ K) :
    artTowerC3_V K' (α + β * W) = artTowerC3_V K (α ^ 2 + α * β + β ^ 2 * a) := by
  rw [artTowerC3_V_def K' (add_mem (hKK' hα) (mul_mem (hKK' hβ) hW)),
    artTowerC3_V_def K (add_mem (add_mem (pow_mem hα 2) (mul_mem hα hβ))
      (mul_mem (pow_mem hβ 2) ha)), artTowerC3_norm_quad hKK' hW hWK hrep ha hWa hα hβ]

/-- `V_K(0) = 0` (junk value). -/
theorem artTowerC3_V_zero [FiniteDimensional 𝔽 K] : artTowerC3_V K 0 = 0 := by
  rw [artTowerC3_V_def K (zero_mem K)]
  have h1 : (⟨0, zero_mem K⟩ : K) = 0 := rfl
  rw [h1, Algebra.norm_zero, RatFunc.intDegree_zero, neg_zero]

/-- `V_K(x²) = 2 V_K(x)`. -/
theorem artTowerC3_V_sq [FiniteDimensional 𝔽 K] {x : Ω} (hx : x ∈ K) (hx0 : x ≠ 0) :
    artTowerC3_V K (x ^ 2) = 2 * artTowerC3_V K x := by
  rw [artTowerC3_V_pow hx hx0]
  norm_num

/-- Lower bounds of the form `x = 0 ∨ c ≤ k V_K(x) + r`, `k ≥ 0`, are stable under sums. -/
theorem artTowerC3_GeA_add (hU : artTowerC3_Ultra K) {x y : Ω} (hx : x ∈ K) (hy : y ∈ K)
    {c k r : ℤ} (hk : 0 ≤ k) (h1 : x = 0 ∨ c ≤ k * artTowerC3_V K x + r)
    (h2 : y = 0 ∨ c ≤ k * artTowerC3_V K y + r) :
    x + y = 0 ∨ c ≤ k * artTowerC3_V K (x + y) + r := by
  rcases h1 with rfl | h1
  · rwa [zero_add]
  rcases h2 with rfl | h2
  · rw [add_zero]; exact Or.inr h1
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add]; exact Or.inr h2
  by_cases hy0 : y = 0
  · subst hy0; rw [add_zero]; exact Or.inr h1
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  refine Or.inr ?_
  have h3 := hU x hx y hy hx0 hy0 hxy
  rcases le_total (artTowerC3_V K x) (artTowerC3_V K y) with h4 | h4
  · rw [min_eq_left h4] at h3
    nlinarith
  · rw [min_eq_right h4] at h3
    nlinarith

/-! ## The Artin–Schreier step -/

section Step

variable [FiniteDimensional 𝔽 K] (hKK' : K ≤ K') {W a : Ω}
  (hW : W ∈ K') (hWK : W ∉ K) (hrep : ∀ x ∈ K', ∃ α ∈ K, ∃ β ∈ K, x = α + β * W) (ha : a ∈ K)
  (hWa : W ^ 2 + W = a) (hU : artTowerC3_Ultra K) (hodd : Odd (artTowerC3_V K a))
  (hneg : artTowerC3_V K a < 0)
include hKK' hW hWK hrep ha hWa hU hodd hneg

open Classical in
/-- **The valuation of an Artin–Schreier step**: for an odd negative `V_K(a)`,
`V_{K'}(α + βW) = min(2 V_K(α), 2 V_K(β) + V_K(a))` (only the nonzero terms count). -/
theorem artTowerC3_step_V {α β : Ω} (hα : α ∈ K) (hβ : β ∈ K) (h0 : α + β * W ≠ 0) :
    artTowerC3_V K' (α + β * W) =
      if α = 0 then 2 * artTowerC3_V K β + artTowerC3_V K a
      else if β = 0 then 2 * artTowerC3_V K α
      else min (2 * artTowerC3_V K α) (2 * artTowerC3_V K β + artTowerC3_V K a) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [artTowerC3_V_zero] at hneg
    exact lt_irrefl _ hneg
  rw [artTowerC3_V_quad hKK' hW hWK hrep ha hWa hα hβ]
  by_cases hα0 : α = 0
  · subst hα0
    have hβ0 : β ≠ 0 := by rintro rfl; simp at h0
    simp only [↓reduceIte]
    rw [show (0 : Ω) ^ 2 + 0 * β + β ^ 2 * a = β ^ 2 * a by ring,
      artTowerC3_V_mul (pow_mem hβ 2) ha (pow_ne_zero 2 hβ0) ha0, artTowerC3_V_sq hβ hβ0]
  simp only [hα0, ↓reduceIte]
  by_cases hβ0 : β = 0
  · subst hβ0
    simp only [↓reduceIte]
    rw [show α ^ 2 + α * 0 + (0 : Ω) ^ 2 * a = α ^ 2 by ring, artTowerC3_V_sq hα hα0]
  simp only [hβ0, ↓reduceIte]
  have hA := artTowerC3_V_sq hα hα0
  have hC := artTowerC3_V_mul hα hβ hα0 hβ0
  have hB : artTowerC3_V K (β ^ 2 * a) = 2 * artTowerC3_V K β + artTowerC3_V K a := by
    rw [artTowerC3_V_mul (pow_mem hβ 2) ha (pow_ne_zero 2 hβ0) ha0, artTowerC3_V_sq hβ hβ0]
  have hA0 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0
  have hB0 : β ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hβ0) ha0
  have hC0 : α * β ≠ 0 := mul_ne_zero hα0 hβ0
  have hAm := pow_mem hα 2
  have hBm := mul_mem (pow_mem hβ 2) ha
  have hCm := mul_mem hα hβ
  have hpar : 2 * artTowerC3_V K α ≠ 2 * artTowerC3_V K β + artTowerC3_V K a := by
    intro h
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases lt_or_gt_of_ne hpar with hlt | hlt
  · rw [min_eq_left hlt.le]
    have h1 := artTowerC3_strict hU hAm hCm hA0 hC0 (by rw [hA, hC]; omega)
    have h2 := artTowerC3_strict hU (add_mem hAm hCm) hBm h1.1 hB0 (by rw [h1.2, hA, hB]; omega)
    rw [h2.2, h1.2, hA]
  · rw [min_eq_right hlt.le]
    have h1 := artTowerC3_strict hU hBm hCm hB0 hC0 (by rw [hB, hC]; omega)
    have h2 := artTowerC3_strict hU (add_mem hBm hCm) hAm h1.1 hA0 (by rw [h1.2, hA, hB]; omega)
    rw [show α ^ 2 + α * β + β ^ 2 * a = β ^ 2 * a + α * β + α ^ 2 by ring, h2.2, h1.2, hB]

/-- `V_{K'} = 2 V_K` on `K`. -/
theorem artTowerC3_step_V_base {α : Ω} (hα : α ∈ K) (hα0 : α ≠ 0) :
    artTowerC3_V K' α = 2 * artTowerC3_V K α := by
  have h := artTowerC3_step_V hKK' hW hWK hrep ha hWa hU hodd hneg hα (zero_mem K)
    (by rwa [zero_mul, add_zero])
  rw [zero_mul, add_zero] at h
  rw [h]
  simp [hα0]

/-- `V_{K'}(β W) = 2 V_K(β) + V_K(a)`. -/
theorem artTowerC3_step_V_W {β : Ω} (hβ : β ∈ K) (hβ0 : β ≠ 0) :
    artTowerC3_V K' (β * W) = 2 * artTowerC3_V K β + artTowerC3_V K a := by
  have hW0 : W ≠ 0 := fun h ↦ hWK (h ▸ zero_mem K)
  have h := artTowerC3_step_V hKK' hW hWK hrep ha hWa hU hodd hneg (zero_mem K) hβ
    (by rw [zero_add]; exact mul_ne_zero hβ0 hW0)
  rw [zero_add] at h
  rw [h]
  simp

/-- Upper bounds for `V_{K'}(α + βW)` by the two coordinates. -/
theorem artTowerC3_step_le {α β : Ω} (hα : α ∈ K) (hβ : β ∈ K) (h0 : α + β * W ≠ 0) :
    (α ≠ 0 → artTowerC3_V K' (α + β * W) ≤ 2 * artTowerC3_V K α) ∧
      (β ≠ 0 → artTowerC3_V K' (α + β * W) ≤ 2 * artTowerC3_V K β + artTowerC3_V K a) := by
  rw [artTowerC3_step_V hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ h0]
  constructor
  · intro hα0
    by_cases hβ0 : β = 0
    · simp [hα0, hβ0]
    · simp only [hα0, hβ0, ↓reduceIte]
      exact min_le_left _ _
  · intro hβ0
    by_cases hα0 : α = 0
    · simp [hα0]
    · simp only [hα0, hβ0, ↓reduceIte]
      exact min_le_right _ _

/-- Lower bound for `V_{K'}(α + βW)` from the two coordinates. -/
theorem artTowerC3_step_ge {α β : Ω} (hα : α ∈ K) (hβ : β ∈ K) (h0 : α + β * W ≠ 0) {c : ℤ}
    (h1 : α = 0 ∨ c ≤ 2 * artTowerC3_V K α)
    (h2 : β = 0 ∨ c ≤ 2 * artTowerC3_V K β + artTowerC3_V K a) :
    c ≤ artTowerC3_V K' (α + β * W) := by
  rw [artTowerC3_step_V hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ h0]
  by_cases hα0 : α = 0
  · subst hα0
    have hβ0 : β ≠ 0 := by rintro rfl; simp at h0
    simp only [↓reduceIte]
    exact h2.resolve_left hβ0
  · simp only [hα0, ↓reduceIte]
    by_cases hβ0 : β = 0
    · simp only [hβ0, ↓reduceIte]
      exact h1.resolve_left hα0
    · simp only [hβ0, ↓reduceIte]
      exact le_min (h1.resolve_left hα0) (h2.resolve_left hβ0)

/-- **The step valuation is ultrametric.** -/
theorem artTowerC3_step_ultra : artTowerC3_Ultra K' := by
  intro x hx y hy hx0 hy0 hxy
  obtain ⟨α, hα, β, hβ, rfl⟩ := hrep x hx
  obtain ⟨α', hα', β', hβ', rfl⟩ := hrep y hy
  set c := min (artTowerC3_V K' (α + β * W)) (artTowerC3_V K' (α' + β' * W))
  have hx1 := artTowerC3_step_le hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ hx0
  have hy1 := artTowerC3_step_le hKK' hW hWK hrep ha hWa hU hodd hneg hα' hβ' hy0
  have hc1 : c ≤ artTowerC3_V K' (α + β * W) := min_le_left _ _
  have hc2 : c ≤ artTowerC3_V K' (α' + β' * W) := min_le_right _ _
  have e : α + β * W + (α' + β' * W) = (α + α') + (β + β') * W := by ring
  rw [e] at hxy ⊢
  refine artTowerC3_step_ge hKK' hW hWK hrep ha hWa hU hodd hneg (add_mem hα hα')
    (add_mem hβ hβ') hxy ?_ ?_
  · have := artTowerC3_GeA_add (r := 0) hU hα hα' (c := c) (k := 2) (by norm_num)
      (by
        by_cases h : α = 0
        · exact Or.inl h
        · exact Or.inr (by have := hx1.1 h; omega))
      (by
        by_cases h : α' = 0
        · exact Or.inl h
        · exact Or.inr (by have := hy1.1 h; omega))
    simpa using this
  · exact artTowerC3_GeA_add hU hβ hβ' (by norm_num)
      (by
        by_cases h : β = 0
        · exact Or.inl h
        · exact Or.inr (by have := hx1.2 h; omega))
      (by
        by_cases h : β' = 0
        · exact Or.inl h
        · exact Or.inr (by have := hy1.2 h; omega))

/-- The residue field stays `F₂`: units `u` of `K'` satisfy `u = 1` or `V_{K'}(u + 1) > 0`. -/
theorem artTowerC3_step_residue
    (hres : ∀ u ∈ K, u ≠ 0 → artTowerC3_V K u = 0 → u + 1 = 0 ∨ 0 < artTowerC3_V K (u + 1)) :
    ∀ u ∈ K', u ≠ 0 → artTowerC3_V K' u = 0 → u + 1 = 0 ∨ 0 < artTowerC3_V K' (u + 1) := by
  intro u hu hu0 hV
  obtain ⟨α, hα, β, hβ, rfl⟩ := hrep u hu
  have hV' := artTowerC3_step_V hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ hu0
  rw [hV] at hV'
  obtain ⟨t, ht⟩ := id hodd
  have key : α ≠ 0 ∧ artTowerC3_V K α = 0 ∧
      (β = 0 ∨ 0 < 2 * artTowerC3_V K β + artTowerC3_V K a) := by
    by_cases hα0 : α = 0
    · simp only [hα0, ↓reduceIte] at hV'
      omega
    · simp only [hα0, ↓reduceIte] at hV'
      by_cases hβ0 : β = 0
      · simp only [hβ0, ↓reduceIte] at hV'
        exact ⟨hα0, by omega, Or.inl hβ0⟩
      · simp only [hβ0, ↓reduceIte] at hV'
        refine ⟨hα0, ?_, Or.inr ?_⟩
        · rcases le_total (2 * artTowerC3_V K α) (2 * artTowerC3_V K β + artTowerC3_V K a)
            with h | h
          · rw [min_eq_left h] at hV'; omega
          · rw [min_eq_right h] at hV'; omega
        · rcases le_total (2 * artTowerC3_V K α) (2 * artTowerC3_V K β + artTowerC3_V K a)
            with h | h
          · rw [min_eq_left h] at hV'
            have : 2 * artTowerC3_V K α ≠ 2 * artTowerC3_V K β + artTowerC3_V K a := by omega
            omega
          · rw [min_eq_right h] at hV'; omega
  obtain ⟨hα0, hαV, hβV⟩ := key
  have e : α + β * W + 1 = (α + 1) + β * W := by ring
  rw [e]
  by_cases h0 : α + 1 + β * W = 0
  · exact Or.inl h0
  refine Or.inr (artTowerC3_step_ge hKK' hW hWK hrep ha hWa hU hodd hneg (add_mem hα (one_mem K))
    hβ h0 (c := 1) ?_ ?_)
  · rcases hres α hα hα0 hαV with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases hβV with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

/-- The step valuation takes every integer value. -/
theorem artTowerC3_step_values
    (hval : ∀ k : ℤ, ∃ c ∈ K, c ≠ 0 ∧ artTowerC3_V K c = k) :
    ∀ k : ℤ, ∃ c ∈ K', c ≠ 0 ∧ artTowerC3_V K' c = k := by
  intro k
  obtain ⟨t, ht⟩ := id hodd
  rcases Int.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
  · obtain ⟨c, hc, hc0, hcV⟩ := hval l
    exact ⟨c, hKK' hc, hc0, by
      rw [artTowerC3_step_V_base hKK' hW hWK hrep ha hWa hU ⟨t, ht⟩ hneg hc hc0, hcV]; omega⟩
  · obtain ⟨c, hc, hc0, hcV⟩ := hval (l - t)
    have hW0 : W ≠ 0 := fun h ↦ hWK (h ▸ zero_mem K)
    exact ⟨c * W, mul_mem (hKK' hc) hW, mul_ne_zero hc0 hW0, by
      rw [artTowerC3_step_V_W hKK' hW hWK hrep ha hWa hU ⟨t, ht⟩ hneg hc hc0, hcV]; omega⟩

end Step

/-! ## Artin–Schreier reduction -/

/-- `℘(c + c') = ℘(c) + ℘(c')` in characteristic two. -/
theorem artTowerC3_wp_add (c c' : Ω) :
    (c + c') ^ 2 + (c + c') = (c ^ 2 + c) + (c' ^ 2 + c') := by
  linear_combination (c * c') * artTowerC3_two

/-- Values of `℘(g) = g² + g` are even or nonnegative. -/
theorem artTowerC3_wp_val [FiniteDimensional 𝔽 K] (hU : artTowerC3_Ultra K) {g : Ω} (hg : g ∈ K)
    (h : g ^ 2 + g ≠ 0) : Even (artTowerC3_V K (g ^ 2 + g)) ∨ 0 ≤ artTowerC3_V K (g ^ 2 + g) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at h
  have hsq := artTowerC3_V_sq hg hg0
  rcases lt_or_ge (artTowerC3_V K g) 0 with hlt | hge
  · have h1 := artTowerC3_strict hU (pow_mem hg 2) hg (pow_ne_zero 2 hg0) hg0 (by omega)
    exact Or.inl ⟨artTowerC3_V K g, by rw [h1.2, hsq]; ring⟩
  · have h1 := hU _ (pow_mem hg 2) g hg (pow_ne_zero 2 hg0) hg0 h
    rw [hsq] at h1
    exact Or.inr (le_trans (le_min (by omega) hge) h1)

/-- One reduction step: an even negative value `V(a) = 2l` is raised by subtracting `c² + c` with
`V(c) = l` (residue field `F₂`). -/
theorem artTowerC3_reduce_step [FiniteDimensional 𝔽 K] (hU : artTowerC3_Ultra K)
    (hres : ∀ u ∈ K, u ≠ 0 → artTowerC3_V K u = 0 → u + 1 = 0 ∨ 0 < artTowerC3_V K (u + 1))
    (hval : ∀ k : ℤ, ∃ c ∈ K, c ≠ 0 ∧ artTowerC3_V K c = k) {a : Ω} (ha : a ∈ K) (ha0 : a ≠ 0)
    (hneg : artTowerC3_V K a < 0) (hev : Even (artTowerC3_V K a)) :
    ∃ c ∈ K, a + (c ^ 2 + c) = 0 ∨ artTowerC3_V K a < artTowerC3_V K (a + (c ^ 2 + c)) := by
  obtain ⟨l, hl⟩ := hev
  obtain ⟨c, hc, hc0, hcV⟩ := hval l
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hu : a / c ^ 2 ∈ K := div_mem ha (pow_mem hc 2)
  have hu0 : a / c ^ 2 ≠ 0 := div_ne_zero ha0 hc2
  have huV : artTowerC3_V K (a / c ^ 2) = 0 := by
    rw [artTowerC3_V_div ha (pow_mem hc 2) ha0 hc2, artTowerC3_V_sq hc hc0, hcV, hl]
    ring
  have e : a + c ^ 2 = c ^ 2 * (a / c ^ 2 + 1) := by field_simp
  refine ⟨c, hc, ?_⟩
  rcases hres _ hu hu0 huV with h1 | h1
  · refine Or.inr ?_
    have : a + (c ^ 2 + c) = c := by rw [← add_assoc, e, h1, mul_zero, zero_add]
    rw [this, hcV]
    omega
  · have hac : a + c ^ 2 ≠ 0 := by
      rw [e]; exact mul_ne_zero hc2 (fun h ↦ by rw [h, artTowerC3_V_zero] at h1; omega)
    have hacV : artTowerC3_V K a < artTowerC3_V K (a + c ^ 2) := by
      rw [e, artTowerC3_V_mul (pow_mem hc 2) (add_mem hu (one_mem K)) hc2
        (fun h ↦ by rw [h, artTowerC3_V_zero] at h1; omega), artTowerC3_V_sq hc hc0, hcV]
      omega
    rw [← add_assoc]
    by_cases h0 : a + c ^ 2 + c = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have h2 := hU _ (add_mem ha (pow_mem hc 2)) c hc hac hc0 h0
      have h3 : artTowerC3_V K a < artTowerC3_V K c := by rw [hcV]; omega
      exact lt_of_lt_of_le (lt_min hacV h3) h2

/-- **Artin–Schreier reduction**: every nonzero `a ∈ K` can be changed by some `c² + c`, `c ∈ K`,
to `0` or to an element of value `≥ V(a)` that is nonnegative or odd. -/
theorem artTowerC3_reduce [FiniteDimensional 𝔽 K] (hU : artTowerC3_Ultra K)
    (hres : ∀ u ∈ K, u ≠ 0 → artTowerC3_V K u = 0 → u + 1 = 0 ∨ 0 < artTowerC3_V K (u + 1))
    (hval : ∀ k : ℤ, ∃ c ∈ K, c ≠ 0 ∧ artTowerC3_V K c = k) {a : Ω} (ha : a ∈ K) (ha0 : a ≠ 0) :
    ∃ c ∈ K, a + (c ^ 2 + c) = 0 ∨ (artTowerC3_V K a ≤ artTowerC3_V K (a + (c ^ 2 + c)) ∧
      (0 ≤ artTowerC3_V K (a + (c ^ 2 + c)) ∨ Odd (artTowerC3_V K (a + (c ^ 2 + c))))) := by
  suffices H : ∀ N : ℕ, ∀ a ∈ K, a ≠ 0 → (-artTowerC3_V K a).toNat ≤ N →
      ∃ c ∈ K, a + (c ^ 2 + c) = 0 ∨ (artTowerC3_V K a ≤ artTowerC3_V K (a + (c ^ 2 + c)) ∧
        (0 ≤ artTowerC3_V K (a + (c ^ 2 + c)) ∨ Odd (artTowerC3_V K (a + (c ^ 2 + c))))) from
    H _ a ha ha0 le_rfl
  intro N
  induction N with
  | zero =>
    intro a ha ha0 hN
    refine ⟨0, zero_mem K, Or.inr ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, le_refl,
      true_and]
    exact Or.inl (by omega)
  | succ N ih =>
    intro a ha ha0 hN
    by_cases hgood : 0 ≤ artTowerC3_V K a ∨ Odd (artTowerC3_V K a)
    · refine ⟨0, zero_mem K, Or.inr ?_⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, le_refl,
        true_and]
      exact hgood
    push Not at hgood
    obtain ⟨hneg, hev⟩ := hgood
    obtain ⟨c₁, hc₁, h₁⟩ := artTowerC3_reduce_step hU hres hval ha ha0 hneg hev
    by_cases ha₁0 : a + (c₁ ^ 2 + c₁) = 0
    · exact ⟨c₁, hc₁, Or.inl ha₁0⟩
    replace h₁ := h₁.resolve_left ha₁0
    have hN' : (-artTowerC3_V K (a + (c₁ ^ 2 + c₁))).toNat ≤ N := by
      have h5 : (-artTowerC3_V K a).toNat = -artTowerC3_V K a := Int.toNat_of_nonneg (by omega)
      have h6 := Int.self_le_toNat (-artTowerC3_V K (a + (c₁ ^ 2 + c₁)))
      rcases le_or_gt 0 (-artTowerC3_V K (a + (c₁ ^ 2 + c₁))) with h7 | h7
      · have h8 := Int.toNat_of_nonneg h7
        omega
      · rw [Int.toNat_of_nonpos h7.le]
        omega
    obtain ⟨c₂, hc₂, h₂⟩ := ih _ (add_mem ha (add_mem (pow_mem hc₁ 2) hc₁)) ha₁0 hN'
    refine ⟨c₁ + c₂, add_mem hc₁ hc₂, ?_⟩
    rw [artTowerC3_wp_add, ← add_assoc]
    rcases h₂ with h₂ | ⟨h₂, h₃⟩
    · exact Or.inl h₂
    · exact Or.inr ⟨by omega, h₃⟩

end Ising3D
