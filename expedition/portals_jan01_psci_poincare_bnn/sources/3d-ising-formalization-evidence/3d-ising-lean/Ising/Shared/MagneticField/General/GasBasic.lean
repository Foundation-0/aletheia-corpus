import Ising.Shared.MagneticField.General.Definitions
import Ising.Shared.LowTemperature.Expansion.GasBasic

/-!
# The general model in a field: sub-region polynomials and cluster weights

For a finite `T ⊆ ℤ³`, `genFldM_poly T = Σ_{S ⊆ T} μ^{|S|} Π_d q_d^{|∂_d S|/2}` is the partition
polynomial of the minus sets inside `T` (boundaries taken in all of `ℤ³`, so
`Ξ_L = genFldM_poly Λ_L`), `genFldM_log T` its formal logarithm and
`genFldM_w T = Σ_{T' ⊆ T} (-1)^{|T \ T'|} log Ξ(T')` its Möbius transform, the cluster weight of
`T`; so `log Ξ_L = Σ_{T ⊆ Λ_L} genFldM_w T`. This is the port of `LowTGasBasic` to the exponent
`genFld_expo S = (|S|, |∂_0 S|/2, |∂_1 S|/2, |∂_2 S|/2)` in four variables, reusing its
weight-free lemmas.

* coefficients of `Ξ(T)` and `Ξ(T) - 1`; the coefficient formula of the formal logarithm;
* the exponent is additive over disjoint non-adjacent unions, so `Ξ` is multiplicative, `log Ξ`
  additive and the cluster weight of such a union vanishes;
* everything is invariant under translations of `ℤ³`;
* the slab argument: a cluster with nonzero weight meets every intermediate coordinate level.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### Definitions -/

/-- The partition polynomial `Ξ(T) = Σ_{S ⊆ T} μ^{|S|} Π_d q_d^{|∂_d S|/2}` of the minus sets
inside `T`. -/
noncomputable def genFldM_poly (T : Finset Site) : MvPolynomial (Fin 4) ℤ :=
  ∑ S ∈ T.powerset, MvPolynomial.monomial (genFld_expo S) 1

/-- `Ξ(T)` as a power series with rational coefficients. -/
noncomputable def genFldM_ser (T : Finset Site) : MvPowerSeries (Fin 4) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) (genFldM_poly T) : MvPolynomial (Fin 4) ℚ) :
    MvPowerSeries (Fin 4) ℚ)

/-- The formal logarithm `log Ξ(T) = Σ_{k ≥ 1} (-1)^{k+1} (Ξ(T) - 1)^k / k`. -/
noncomputable def genFldM_log (T : Finset Site) : MvPowerSeries (Fin 4) ℚ :=
  (PowerSeries.log ℚ).subst (genFldM_ser T - 1)

/-- The cluster weight of `T`: the Möbius transform `Σ_{T' ⊆ T} (-1)^{|T \ T'|} log Ξ(T')`. -/
noncomputable def genFldM_w (T : Finset Site) : MvPowerSeries (Fin 4) ℚ :=
  ∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card • genFldM_log T'

/-- `log Ξ_L` is the formal logarithm of the sub-region polynomial of the cube. -/
theorem genFldM_logXi_eq (L : ℕ) : genFld_logXi L = genFldM_log (lowT_cube L) := rfl

/-- Möbius inversion: `log Ξ_L = Σ_{T ⊆ Λ_L} genFldM_w T`. -/
theorem genFldM_logXi_eq_sum (L : ℕ) :
    genFld_logXi L = ∑ T ∈ (lowT_cube L).powerset, genFldM_w T :=
  (sum_powerset_moebius genFldM_log (lowT_cube L)).symm

/-! ### Exponents and coefficients -/

/-- The `μ`-exponent of the weight of `S` is `|S|`. -/
@[simp] theorem genFldM_expo_zero (S : Finset Site) : genFld_expo S 0 = S.card := by
  simp [genFld_expo]

/-- The empty minus set has weight `1`. -/
theorem genFldM_expo_empty : genFld_expo ∅ = 0 := by
  simp [genFld_expo, lowT_bdry]

/-- The weight of a nonempty minus set is not `1`: its `μ`-exponent is positive. -/
theorem genFldM_expo_ne_zero {S : Finset Site} (hS : S.Nonempty) : genFld_expo S ≠ 0 := by
  intro h
  have h2 : genFld_expo S 0 = 0 := by rw [h]; rfl
  rw [genFldM_expo_zero] at h2
  exact hS.card_pos.ne' h2

/-- The coefficients of `Ξ(T)`: the number of minus sets `S ⊆ T` of exponent `e`. -/
theorem genFldM_coeff_ser (T : Finset Site) (e : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff e (genFldM_ser T) =
      ∑ S ∈ T.powerset, if genFld_expo S = e then 1 else 0 := by
  rw [genFldM_ser, MvPolynomial.coeff_coe, genFldM_poly, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, map_one]

/-- The coefficients of `Ξ(T) - 1`: the number of nonempty minus sets `S ⊆ T` of exponent
`e`. -/
theorem genFldM_coeff_ser_sub_one (T : Finset Site) (e : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff e (genFldM_ser T - 1) =
      ∑ S ∈ T.powerset, if S.Nonempty ∧ genFld_expo S = e then 1 else 0 := by
  rw [map_sub, genFldM_coeff_ser, MvPowerSeries.coeff_one,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T),
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T), genFldM_expo_empty]
  have h : ∀ S ∈ T.powerset.erase ∅, (if genFld_expo S = e then (1 : ℚ) else 0) =
      if S.Nonempty ∧ genFld_expo S = e then 1 else 0 := by
    intro S hS
    have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 (Finset.ne_of_mem_erase hS)
    simp [hne]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.not_nonempty_empty, false_and, ↓reduceIte, zero_add, eq_comm (a := e)]
  ring

/-- `Ξ(T) - 1` has no constant term. -/
theorem genFldM_constantCoeff_ser_sub_one (T : Finset Site) :
    MvPowerSeries.constantCoeff (genFldM_ser T - 1) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, genFldM_coeff_ser_sub_one]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.2 fun h ↦ ?_
  exact absurd h.2 (genFldM_expo_ne_zero h.1)

/-- `Ξ(T)` has constant term `1`. -/
theorem genFldM_constantCoeff_ser (T : Finset Site) :
    MvPowerSeries.constantCoeff (genFldM_ser T) = 1 := by
  have h := genFldM_constantCoeff_ser_sub_one T
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- The coefficient of `x^e` in `log Ξ(T)`: `Σ_{k ≤ |e|} [log]_k [x^e] (Ξ(T) - 1)^k`. -/
theorem genFldM_coeff_log (T : Finset Site) (e : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff e (genFldM_log T) =
      ∑ k ∈ Finset.range (e.degree + 1), PowerSeries.coeff k (PowerSeries.log ℚ) •
        MvPowerSeries.coeff e ((genFldM_ser T - 1) ^ k) := by
  rw [genFldM_log, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero (genFldM_constantCoeff_ser_sub_one T))]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hk'
  apply hk
  dsimp only
  rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : e.degree < k))
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k
      (genFldM_constantCoeff_ser_sub_one T))

/-- `Ξ(∅) - 1 = 0`. -/
theorem genFldM_ser_empty_sub_one : genFldM_ser ∅ - 1 = 0 := by
  ext e
  rw [genFldM_coeff_ser_sub_one, map_zero]
  simp

/-- The cluster weight of the empty set is `0`. -/
theorem genFldM_w_empty : genFldM_w ∅ = 0 := by
  have hlog : genFldM_log ∅ = 0 := by
    ext e
    rw [genFldM_coeff_log, map_zero, genFldM_ser_empty_sub_one]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | k
    · simp
    · simp
  simp [genFldM_w, hlog]

/-! ### Factorisation over non-adjacent unions -/

/-- Halving is additive on even numbers. -/
theorem genFldM_half_add {a b : ℕ} (ha : Even a) (hb : Even b) : (a + b) / 2 = a / 2 + b / 2 := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  omega

/-- The exponent is additive over disjoint unions joined by no bond. -/
theorem genFldM_expo_union {S₁ S₂ : Finset Site} (hd : Disjoint S₁ S₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ S₁ ∧ v + unitVec j ∈ S₂) ∧ ¬(v ∈ S₂ ∧ v + unitVec j ∈ S₁)) :
    genFld_expo (S₁ ∪ S₂) = genFld_expo S₁ + genFld_expo S₂ := by
  unfold genFld_expo
  rw [Finset.card_union_of_disjoint hd, lowTM_bdry_card_union 0 hd hsep,
    lowTM_bdry_card_union 1 hd hsep, lowTM_bdry_card_union 2 hd hsep,
    genFldM_half_add (lowT_bdry_card_even 0 S₁) (lowT_bdry_card_even 0 S₂),
    genFldM_half_add (lowT_bdry_card_even 1 S₁) (lowT_bdry_card_even 1 S₂),
    genFldM_half_add (lowT_bdry_card_even 2 S₁) (lowT_bdry_card_even 2 S₂)]
  simp only [Finsupp.single_add]
  abel

/-- `Ξ(T₁ ∪ T₂) = Ξ(T₁) Ξ(T₂)` when `T₁`, `T₂` are disjoint and joined by no bond. -/
theorem genFldM_poly_union {T₁ T₂ : Finset Site} (hd : Disjoint T₁ T₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ T₁ ∧ v + unitVec j ∈ T₂) ∧ ¬(v ∈ T₂ ∧ v + unitVec j ∈ T₁)) :
    genFldM_poly (T₁ ∪ T₂) = genFldM_poly T₁ * genFldM_poly T₂ := by
  unfold genFldM_poly
  rw [sum_powerset_union_eq_sum_product T₁ T₂ hd, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  rw [Finset.mem_powerset] at hS₁ hS₂
  have hS : Disjoint S₁ S₂ := (hd.mono_left hS₁).mono_right hS₂
  have hsep' : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ S₁ ∧ v + unitVec j ∈ S₂) ∧ ¬(v ∈ S₂ ∧ v + unitVec j ∈ S₁) := fun v j ↦
    ⟨fun h ↦ (hsep v j).1 ⟨hS₁ h.1, hS₂ h.2⟩, fun h ↦ (hsep v j).2 ⟨hS₂ h.1, hS₁ h.2⟩⟩
  rw [genFldM_expo_union hS hsep', MvPolynomial.monomial_mul_monomial, mul_one]

/-- `log Ξ(T₁ ∪ T₂) = log Ξ(T₁) + log Ξ(T₂)` when `T₁`, `T₂` are disjoint and joined by no
bond. -/
theorem genFldM_log_union {T₁ T₂ : Finset Site} (hd : Disjoint T₁ T₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ T₁ ∧ v + unitVec j ∈ T₂) ∧ ¬(v ∈ T₂ ∧ v + unitVec j ∈ T₁)) :
    genFldM_log (T₁ ∪ T₂) = genFldM_log T₁ + genFldM_log T₂ := by
  unfold genFldM_log
  rw [genFldM_ser, genFldM_poly_union hd hsep, map_mul, MvPolynomial.coe_mul]
  exact log_subst_mul _ _ (genFldM_constantCoeff_ser T₁) (genFldM_constantCoeff_ser T₂)

/-- The cluster weight of a union of two nonempty disjoint sets joined by no bond vanishes. -/
theorem genFldM_w_union_eq_zero (T₁ T₂ : Finset Site) (h₁ : T₁.Nonempty) (h₂ : T₂.Nonempty)
    (hd : Disjoint T₁ T₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ T₁ ∧ v + unitVec j ∈ T₂) ∧ ¬(v ∈ T₂ ∧ v + unitVec j ∈ T₁)) :
    genFldM_w (T₁ ∪ T₂) = 0 := by
  have hbij : genFldM_w (T₁ ∪ T₂) = ∑ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • genFldM_log (p.1 ∪ p.2) :=
    sum_powerset_union_eq_sum_product T₁ T₂ hd _
  have hterm : ∀ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • genFldM_log (p.1 ∪ p.2) =
        (-1 : ℚ) ^ (T₂ \ p.2).card • ((-1 : ℚ) ^ (T₁ \ p.1).card • genFldM_log p.1) +
          (-1 : ℚ) ^ (T₁ \ p.1).card • ((-1 : ℚ) ^ (T₂ \ p.2).card • genFldM_log p.2) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hcard : ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card = (T₁ \ p.1).card + (T₂ \ p.2).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset_union hp.1 hp.2),
        Finset.card_sdiff_of_subset hp.1, Finset.card_sdiff_of_subset hp.2,
        Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint ((hd.mono_left hp.1).mono_right hp.2)]
      have := Finset.card_le_card hp.1
      have := Finset.card_le_card hp.2
      omega
    rw [hcard, genFldM_log_union ((hd.mono_left hp.1).mono_right hp.2)
      fun v j ↦ ⟨fun h ↦ (hsep v j).1 ⟨hp.1 h.1, hp.2 h.2⟩,
        fun h ↦ (hsep v j).2 ⟨hp.2 h.1, hp.1 h.2⟩⟩, pow_add, smul_add,
      smul_smul, smul_smul, mul_comm ((-1 : ℚ) ^ (T₂ \ p.2).card)]
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sdiff T₁ h₁,
    sum_powerset_neg_one_pow_card_sdiff T₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

/-! ### Translation invariance -/

/-- The weight exponent is translation invariant. -/
theorem genFldM_expo_image_add (S : Finset Site) (a : Site) :
    genFld_expo (S.image (· + a)) = genFld_expo S := by
  unfold genFld_expo
  simp only [lowTM_bdry_image_add, Finset.card_image_of_injective _ (add_left_injective a)]

/-- `Ξ` is translation invariant. -/
theorem genFldM_poly_image_add (T : Finset Site) (a : Site) :
    genFldM_poly (T.image (· + a)) = genFldM_poly T := by
  unfold genFldM_poly
  rw [sum_powerset_image_add]
  simp only [genFldM_expo_image_add]

/-- `log Ξ` is translation invariant. -/
theorem genFldM_log_image_add (T : Finset Site) (a : Site) :
    genFldM_log (T.image (· + a)) = genFldM_log T := by
  rw [genFldM_log, genFldM_ser, genFldM_poly_image_add, ← genFldM_ser, ← genFldM_log]

/-- The cluster weight is translation invariant. -/
theorem genFldM_w_image_add (T : Finset Site) (a : Site) :
    genFldM_w (T.image (· + a)) = genFldM_w T := by
  unfold genFldM_w
  rw [sum_powerset_image_add]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  rw [genFldM_log_image_add, ← Finset.image_sdiff _ _ (add_left_injective a),
    Finset.card_image_of_injective _ (add_left_injective a)]

/-! ### The slab argument -/

/-- If the cluster weight of `T` is nonzero and two sites of `T` lie on either side of the level
`c + 1/2` in direction `d`, then some site of `T` lies at level `c` in direction `d`. -/
theorem genFldM_exists_mem_level {T : Finset Site} (hT : genFldM_w T ≠ 0) (d : Fin 3)
    {u w : Site} (hu : u ∈ T) (hw : w ∈ T) {c : ℤ} (huc : u d ≤ c) (hcw : c < w d) :
    ∃ z ∈ T, z d = c := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (z : Site) (e : Fin 3),
      (z + unitVec e) d = z d + if e = d then 1 else 0 := fun z e ↦ by
    simp [unitVec, Pi.single_apply, eq_comm]
  apply hT
  rw [← Finset.filter_union_filter_not_eq (fun z : Site ↦ z d ≤ c) T]
  apply genFldM_w_union_eq_zero
  · exact ⟨u, Finset.mem_filter.mpr ⟨hu, huc⟩⟩
  · exact ⟨w, Finset.mem_filter.mpr ⟨hw, not_le.mpr hcw⟩⟩
  · exact Finset.disjoint_filter_filter_not T T _
  · intro v j
    simp only [Finset.mem_filter, hstep]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
      have := hno v h1
      split_ifs at h4 <;> omega
    · rintro ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
      split_ifs at h4 <;> omega

end Ising3D
