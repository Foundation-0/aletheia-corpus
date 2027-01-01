import Ising.Shared.LowTemperature.PolymerExpansion.Polymer
import Ising.Shared.LowTemperature.PolymerExpansion.MayerCoreLine

/-!
# Blowing up a hard-core gas with integer activities (helper for `combQL_mayer_exp`)

For a finite set `P` of polymers with an incompatibility relation `inc` and `N : P → ℕ`, the
blow-up `T_N = {(p, j) : j < N p}` (`combQL_mc_blowup N`) carries the Mayer bond
`η((p, j), (p', j')) = η(p, p')` (`combQL_mc_bond`, from `combQL_mc_eta`: `-1` if `inc p p'`, else
`0`). The labelled gas and connected sums of the library's exponential formula
(`blockEq_gasSum`, `blockEq_ursellSum`) for the positions `T_N` are sums over tuples of polymers
weighted by `∏_i N(p_i)`.

* `combQL_mc_sum_blowup`: the fibre count behind this.
* `combQL_mc_gasSum_blowup`, `combQL_mc_ursellSum_blowup`: the two sums for `T_N`.
* `combQL_mc_tuples_eq_families`: tuples versus families,
  `Σ_{p ∈ Pⁿ} ∏_i w(p_i) ∏_{i<j} (1 + η(p_i, p_j)) = n! Σ_{F compatible, |F| = n} ∏_{p ∈ F} w(p)`.
* `combQL_mc_line_gasXi`: the restriction of the gas polynomial to the ray `z = N X`.
* `combQL_mc_sum_tupleType`: regrouping tuples by their multiplicity vectors.
-/

open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

/-! ### The blow-up -/

open Classical in
/-- The blown-up position set `T_N = {(p, j) : j < N p}`: `N p` copies of each polymer `p`. -/
noncomputable def combQL_mc_blowup {P : Type*} [Fintype P] (N : P → ℕ) : Finset (P × ℕ) :=
  Finset.univ.biUnion fun p ↦ {p} ×ˢ Finset.range (N p)

open Classical in
/-- The hard-core Mayer bond `η(p, p')`: `-1` for incompatible polymers and `0` otherwise. -/
noncomputable def combQL_mc_eta {P : Type*} (inc : P → P → Prop) (p p' : P) : ℝ :=
  if inc p p' then -1 else 0

/-- The Mayer bond on blown-up positions, `η((p, j), (p', j')) = η(p, p')`. -/
noncomputable def combQL_mc_bond {P : Type*} (inc : P → P → Prop) (x y : P × ℕ) : ℝ :=
  combQL_mc_eta inc x.1 y.1

/-- The bond is symmetric when the incompatibility relation is. -/
theorem combQL_mc_bond_symm {P : Type*} {inc : P → P → Prop}
    (hs : ∀ p p', inc p p' → inc p' p) (x y : P × ℕ) :
    combQL_mc_bond inc x y = combQL_mc_bond inc y x := by
  unfold combQL_mc_bond combQL_mc_eta
  by_cases h : inc x.1 y.1
  · simp only [h, hs _ _ h, ↓reduceIte]
  · have h' : ¬inc y.1 x.1 := fun h' ↦ h (hs _ _ h')
    simp only [h, h', ↓reduceIte]

/-- **Fibre count of the blow-up.** A sum over `T_Nⁿ` of a function of the underlying polymers
is the sum over `Pⁿ` weighted by `∏_i N(p_i)`, the number of position tuples over
`(p_1, …, p_n)`. -/
theorem combQL_mc_sum_blowup {P : Type*} [Fintype P] (N : P → ℕ) (n : ℕ)
    (F : (Fin n → P) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ combQL_mc_blowup N), F (fun i ↦ (x i).1) =
      ∑ γ : Fin n → P, (∏ i, (N (γ i) : ℝ)) * F γ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x i ↦ (x i).1) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hfib : (Fintype.piFinset fun _ : Fin n ↦ combQL_mc_blowup N).filter
      (fun x ↦ (fun i ↦ (x i).1) = γ) =
      Fintype.piFinset fun i ↦ {γ i} ×ˢ Finset.range (N (γ i)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, combQL_mc_blowup, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      obtain ⟨p, hp1, hp2⟩ := h1 i
      refine ⟨h2 i, ?_⟩
      rw [← h2 i, hp1]
      exact hp2
    · intro h
      exact ⟨fun i ↦ ⟨γ i, (h i).1, (h i).1 ▸ (h i).2⟩, fun i ↦ (h i).1⟩
  have hconst : ∀ x ∈ (Fintype.piFinset fun _ : Fin n ↦ combQL_mc_blowup N).filter
      (fun x ↦ (fun i ↦ (x i).1) = γ), F (fun i ↦ (x i).1) = F γ :=
    fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib, Fintype.card_piFinset, nsmul_eq_mul]
  simp

/-- The gas sum of the blow-up:
`W_n(T_N) = Σ_{p ∈ Pⁿ} ∏_i N(p_i) ∏_{i<j} (1 + η(p_i, p_j))`. -/
theorem combQL_mc_gasSum_blowup {P : Type*} [Fintype P] (inc : P → P → Prop) (N : P → ℕ)
    (n : ℕ) :
    blockEq_gasSum (combQL_mc_bond inc) (combQL_mc_blowup N) n =
      ∑ γ : Fin n → P, (∏ i, (N (γ i) : ℝ)) *
        ∏ i : Fin n, ∏ j : Fin n, if i < j then 1 + combQL_mc_eta inc (γ i) (γ j) else 1 :=
  combQL_mc_sum_blowup N n fun γ ↦
    ∏ i : Fin n, ∏ j : Fin n, if i < j then 1 + combQL_mc_eta inc (γ i) (γ j) else 1

/-- The connected sum of the blow-up: `C_n(T_N) = Σ_{p ∈ Pⁿ} ∏_i N(p_i) φ(p_1, …, p_n)`. -/
theorem combQL_mc_ursellSum_blowup {P : Type*} [Fintype P] (inc : P → P → Prop) (N : P → ℕ)
    (n : ℕ) :
    blockEq_ursellSum (combQL_mc_bond inc) (combQL_mc_blowup N) n =
      ∑ γ : Fin n → P, (∏ i, (N (γ i) : ℝ)) * (combQL_ursell inc γ : ℝ) := by
  rw [blockEq_ursellSum, ← combQL_mc_sum_blowup N n fun γ ↦ (combQL_ursell inc γ : ℝ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [combQL_ursell]
  push_cast
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  unfold blockEq_gweight
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [combQL_mc_bond, combQL_mc_eta]

/-! ### Tuples versus families -/

open Classical in
/-- The pair product `∏_{i<j} (1 + η(p_i, p_j))` is `1` if the entries of the tuple at distinct
indices are compatible, and `0` otherwise. -/
theorem combQL_mc_pairProd {P : Type*} {inc : P → P → Prop}
    (hs : ∀ p p', inc p p' → inc p' p) {n : ℕ} (γ : Fin n → P) :
    (∏ i : Fin n, ∏ j : Fin n, if i < j then 1 + combQL_mc_eta inc (γ i) (γ j) else 1) =
      if ∀ i j, i ≠ j → ¬inc (γ i) (γ j) then 1 else 0 := by
  classical
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
    split_ifs with hij
    · simp [combQL_mc_eta, h i j hij.ne]
    · rfl
  · push Not at h
    obtain ⟨i, j, hij, hinc⟩ := h
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hlt, combQL_mc_eta, hinc]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hlt, combQL_mc_eta, hs _ _ hinc]))

/-- The tuples of length `|F|` enumerating a finite set `F` bijectively: there are `|F|!` of
them. -/
theorem combQL_mc_card_enum {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) :
    ((Finset.univ : Finset (Fin F.card → P)).filter
      fun γ ↦ Function.Injective γ ∧ Finset.univ.image γ = F).card = F.card.factorial := by
  set s := (Finset.univ : Finset (Fin F.card → P)).filter
    fun γ ↦ Function.Injective γ ∧ Finset.univ.image γ = F
  have hmem : ∀ γ ∈ s, ∀ i, γ i ∈ F := fun γ hγ i ↦
    (Finset.mem_filter.1 hγ).2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let e : s ≃ (Fin F.card ≃ F) :=
    { toFun := fun γ ↦ Equiv.ofBijective (fun i ↦ ⟨γ.1 i, hmem γ.1 γ.2 i⟩)
        ⟨fun i j h ↦ (Finset.mem_filter.1 γ.2).2.1 (congrArg Subtype.val h), fun q ↦ by
          have hq : (q : P) ∈ Finset.univ.image γ.1 := by
            rw [(Finset.mem_filter.1 γ.2).2.2]
            exact q.2
          obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hq
          exact ⟨i, Subtype.ext hi⟩⟩
      invFun := fun σ ↦ ⟨fun i ↦ (σ i).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Subtype.val_injective.comp σ.injective, by
          ext q
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (σ i).2
          · intro hq
            exact ⟨σ.symm ⟨q, hq⟩, by simp⟩⟩⟩
      left_inv := fun γ ↦ rfl
      right_inv := fun σ ↦ Equiv.ext fun i ↦ rfl }
  rw [Finset.card_eq_of_equiv_fintype e, Fintype.card_equiv F.equivFin.symm, Fintype.card_fin]

/-- **Tuples versus families.** For a symmetric reflexive incompatibility relation and weights
`w`, `Σ_{p ∈ Pⁿ} ∏_i w(p_i) ∏_{i<j} (1 + η(p_i, p_j)) = n! Σ_F ∏_{p ∈ F} w(p)` over the
families `F` of `n` pairwise compatible polymers: the pair product kills the tuples with a
repetition (reflexivity) or an incompatible pair, and each such family is enumerated by `n!`
tuples. -/
theorem combQL_mc_tuples_eq_families {P : Type*} [Fintype P] {inc : P → P → Prop}
    (hs : ∀ p p', inc p p' → inc p' p) (hr : ∀ p, inc p p) (w : P → ℝ) (n : ℕ) :
    ∑ γ : Fin n → P, (∏ i, w (γ i)) *
        ∏ i : Fin n, ∏ j : Fin n, (if i < j then 1 + combQL_mc_eta inc (γ i) (γ j) else 1) =
      n.factorial * ∑ F ∈ (combQL_gasFam inc Finset.univ).filter (fun F ↦ F.card = n),
        ∏ p ∈ F, w p := by
  classical
  have hinj : ∀ γ : Fin n → P, (∀ i j, i ≠ j → ¬inc (γ i) (γ j)) → Function.Injective γ :=
    fun γ h i j hij ↦ by
      by_contra hne
      exact h i j hne (hij ▸ hr (γ i))
  simp only [combQL_mc_pairProd hs, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hmaps : ∀ γ ∈ (Finset.univ : Finset (Fin n → P)).filter
      (fun γ ↦ ∀ i j, i ≠ j → ¬inc (γ i) (γ j)),
      Finset.univ.image γ ∈ (combQL_gasFam inc Finset.univ).filter (fun F ↦ F.card = n) := by
    intro γ hγ
    have hg := (Finset.mem_filter.1 hγ).2
    refine Finset.mem_filter.2 ⟨combQL_mem_gasFam.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact hg i j fun h ↦ hab (h ▸ rfl)
    · rw [Finset.card_image_of_injective _ (hinj γ hg), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  obtain ⟨hFfam, hFcard⟩ := Finset.mem_filter.1 hF
  have hFsep := (combQL_mem_gasFam.1 hFfam).2
  have hconst : ∀ γ ∈ ((Finset.univ : Finset (Fin n → P)).filter
      (fun γ ↦ ∀ i j, i ≠ j → ¬inc (γ i) (γ j))).filter (fun γ ↦ Finset.univ.image γ = F),
      ∏ i, w (γ i) = ∏ p ∈ F, w p := by
    intro γ hγ
    obtain ⟨hγ1, hγ2⟩ := Finset.mem_filter.1 hγ
    rw [← hγ2, Finset.prod_image fun i _ j _ hij ↦ hinj γ (Finset.mem_filter.1 hγ1).2 hij]
  have hfib : ((Finset.univ : Finset (Fin n → P)).filter
      (fun γ ↦ ∀ i j, i ≠ j → ¬inc (γ i) (γ j))).filter (fun γ ↦ Finset.univ.image γ = F) =
      (Finset.univ : Finset (Fin n → P)).filter
        (fun γ ↦ Function.Injective γ ∧ Finset.univ.image γ = F) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hinj γ h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hij ↦ hFsep _ ?_ _ ?_ (h1.ne hij), h2⟩
      · exact h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib, nsmul_eq_mul]
  subst hFcard
  rw [combQL_mc_card_enum]

/-- The hard-core gas polynomial restricted to the ray `z = N X`: the coefficient of `X^n` is
`Σ_F ∏_{p ∈ F} N_p` over the families `F` of `n` pairwise compatible polymers. -/
theorem combQL_mc_line_gasXi {P : Type*} [Fintype P] (inc : P → P → Prop) (N : P → ℝ) :
    MvPowerSeries.subst (combQL_mc_line N)
        ((combQL_gasXi inc (fun p ↦ (MvPolynomial.X p : MvPolynomial P ℚ)) Finset.univ :
          MvPolynomial P ℚ) : MvPowerSeries P ℚ) =
      PowerSeries.mk fun n ↦ ∑ F ∈ (combQL_gasFam inc Finset.univ).filter (fun F ↦ F.card = n),
        ∏ p ∈ F, N p := by
  classical
  rw [MvPowerSeries.subst_coe, combQL_gasXi, map_sum]
  ext n
  rw [PowerSeries.coeff_mk, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_prod]
  simp only [MvPolynomial.aeval_X, combQL_mc_line]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, PowerSeries.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-! ### Regrouping tuples by multiplicity vectors -/

/-- For a tuple of type `k`, `N^k = ∏_i N(p_i)`. -/
theorem combQL_mc_prod_tupleType {P M : Type*} [Fintype P] [CommMonoid M] {n : ℕ}
    (γ : Fin n → P) (N : P → M) :
    ∏ p, N p ^ combQL_tupleType γ p = ∏ i, N (γ i) := by
  classical
  simp only [combQL_tupleType, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_comm]
  simp

/-- The multiplicity vector of an `n`-tuple has total degree `n`. -/
theorem combQL_mc_tupleType_mem {P : Type*} [Fintype P] [DecidableEq P] {n : ℕ}
    (γ : Fin n → P) : combQL_tupleType γ ∈ Finset.univ.finsuppAntidiag n := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  simp only [combQL_tupleType, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp

open Classical in
/-- **Regrouping tuples by multiplicity vectors**:
`Σ_{|e| = n} (Σ_{type(p) = e} g(p)) N^e = Σ_{p ∈ Pⁿ} ∏_i N(p_i) g(p)`. -/
theorem combQL_mc_sum_tupleType {P : Type*} [Fintype P] (n : ℕ) (N : P → ℝ)
    (g : (Fin n → P) → ℝ) :
    ∑ e ∈ Finset.univ.finsuppAntidiag n,
        (∑ γ ∈ (Finset.univ : Finset (Fin n → P)).filter (fun γ ↦ combQL_tupleType γ = e),
          g γ) * ∏ p, N p ^ e p =
      ∑ γ : Fin n → P, (∏ i, N (γ i)) * g γ := by
  have h : ∀ e ∈ Finset.univ.finsuppAntidiag n,
      (∑ γ ∈ (Finset.univ : Finset (Fin n → P)).filter (fun γ ↦ combQL_tupleType γ = e),
        g γ) * ∏ p, N p ^ e p =
      ∑ γ ∈ (Finset.univ : Finset (Fin n → P)).filter (fun γ ↦ combQL_tupleType γ = e),
        (∏ i, N (γ i)) * g γ := by
    intro e _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← (Finset.mem_filter.1 hγ).2, combQL_mc_prod_tupleType, mul_comm]
  rw [Finset.sum_congr rfl h,
    Finset.sum_fiberwise_of_maps_to fun γ _ ↦ combQL_mc_tupleType_mem γ]

end Ising3D
