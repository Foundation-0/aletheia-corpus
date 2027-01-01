import Ising.Shared.LowTemperature.Expansion.Geom
import Ising.Shared.HighField.LatticeGas.GasClusterDisjoint
import Ising.Shared.HighField.LatticeGas.GasClusterBasic
import Ising.Shared.Lattice.Clusters.MoebiusInversion

/-!
# The low-temperature spin gas: sub-region polynomials and cluster weights (`LT-SPIN-GAS`)

For a finite `T ⊆ ℤ³`, `lowTM_poly T = Σ_{S ⊆ T} q^{A(S)} u^{B(S)}` is the partition polynomial of
the minus sets inside `T` (boundaries taken in all of `ℤ³`, so `Ξ_L = lowTM_poly Λ_L`),
`lowTM_log T` its formal logarithm, and `lowTM_w T = Σ_{T' ⊆ T} (-1)^{|T \ T'|} log Ξ(T')` its
Möbius transform (the cluster weight of `T`), so `log Ξ_L = Σ_{T ⊆ Λ_L} lowTM_w T`. This is the
library's lattice-gas cluster machinery (`GasClusterDisjoint`, `MoebiusInversion`) for the weight
`q^{A} u^{B}`; it replaces the connected-graph (Ursell) form of the formal Mayer series.

* coefficients of `Ξ(T)` and `Ξ(T) - 1`; the coefficient formula of the formal logarithm;
* boundaries, hence weights, are additive over disjoint non-adjacent unions, so `Ξ` is
  multiplicative, `log Ξ` additive and the cluster weight of such a union vanishes;
* everything is invariant under translations of `ℤ³`;
* the slab argument: a cluster with nonzero weight meets every intermediate coordinate level.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### Definitions -/

/-- The exponent `(A(S), B(S))` of the weight `q^{A(S)} u^{B(S)}` of the minus set `S`. -/
noncomputable def lowTM_expo (S : Finset Site) : Fin 2 →₀ ℕ := lowT_mono (lowT_A S) (lowT_B S)

/-- The partition polynomial `Ξ(T) = Σ_{S ⊆ T} q^{A(S)} u^{B(S)}` of the minus sets inside `T`. -/
noncomputable def lowTM_poly (T : Finset Site) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ T.powerset, MvPolynomial.X 0 ^ lowT_A S * MvPolynomial.X 1 ^ lowT_B S

/-- `Ξ(T)` as a power series with rational coefficients. -/
noncomputable def lowTM_ser (T : Finset Site) : MvPowerSeries (Fin 2) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) (lowTM_poly T) : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ)

/-- The formal logarithm `log Ξ(T) = Σ_{k ≥ 1} (-1)^{k+1} (Ξ(T) - 1)^k / k`. -/
noncomputable def lowTM_log (T : Finset Site) : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst (lowTM_ser T - 1)

/-- The cluster weight of `T`: the Möbius transform `Σ_{T' ⊆ T} (-1)^{|T \ T'|} log Ξ(T')`. -/
noncomputable def lowTM_w (T : Finset Site) : MvPowerSeries (Fin 2) ℚ :=
  ∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card • lowTM_log T'

/-- `log Ξ_L` is the formal logarithm of the sub-region polynomial of the cube. -/
theorem lowTM_logXi_eq (L : ℕ) : lowT_logXi L = lowTM_log (lowT_cube L) := rfl

/-- Möbius inversion: `log Ξ_L = Σ_{T ⊆ Λ_L} lowTM_w T`. -/
theorem lowTM_logXi_eq_sum (L : ℕ) :
    lowT_logXi L = ∑ T ∈ (lowT_cube L).powerset, lowTM_w T :=
  (sum_powerset_moebius lowTM_log (lowT_cube L)).symm

/-! ### Exponents and coefficients -/

/-- The `q`-exponent of `q^a u^m` is `a`. -/
@[simp] theorem lowTM_mono_zero (a m : ℕ) : lowT_mono a m 0 = a := by
  simp [lowT_mono]

/-- The `u`-exponent of `q^a u^m` is `m`. -/
@[simp] theorem lowTM_mono_one (a m : ℕ) : lowT_mono a m 1 = m := by
  simp [lowT_mono]

/-- An exponent on two variables is `q^{e_0} u^{e_1}`. -/
theorem lowTM_mono_eq (e : Fin 2 →₀ ℕ) : lowT_mono (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp

/-- `q^a u^m = q^{a'} u^{m'}` iff `a = a'` and `m = m'`. -/
theorem lowTM_mono_inj {a m a' m' : ℕ} : lowT_mono a m = lowT_mono a' m' ↔ a = a' ∧ m = m' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The `q`-exponent of the weight of `S` is `A(S)`. -/
@[simp] theorem lowTM_expo_zero (S : Finset Site) : lowTM_expo S 0 = lowT_A S :=
  lowTM_mono_zero _ _

/-- The `u`-exponent of the weight of `S` is `B(S)`. -/
@[simp] theorem lowTM_expo_one (S : Finset Site) : lowTM_expo S 1 = lowT_B S :=
  lowTM_mono_one _ _

/-- The empty minus set has weight `1`. -/
theorem lowTM_expo_empty : lowTM_expo ∅ = 0 := by
  obtain ⟨hA, hB⟩ := (lowT_A_B_bounds ∅).1 rfl
  rw [← lowTM_mono_eq (lowTM_expo ∅), lowTM_expo_zero, lowTM_expo_one, hA, hB]
  simp [lowT_mono]

/-- The weight of a nonempty minus set is not `1`. -/
theorem lowTM_expo_ne_zero {S : Finset Site} (hS : S.Nonempty) : lowTM_expo S ≠ 0 := by
  intro h
  have h1 := (lowT_A_B_bounds S).2 hS
  have h2 : lowTM_expo S 1 = 0 := by rw [h]; rfl
  rw [lowTM_expo_one] at h2
  omega

/-- The coefficients of `Ξ(T)`: the number of minus sets `S ⊆ T` of exponent `e`. -/
theorem lowTM_coeff_ser (T : Finset Site) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowTM_ser T) =
      ∑ S ∈ T.powerset, if lowTM_expo S = e then 1 else 0 := by
  rw [lowTM_ser, MvPolynomial.coeff_coe, lowTM_poly, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, one_mul]
  rfl

/-- The coefficients of `Ξ(T) - 1`: the number of nonempty minus sets `S ⊆ T` of exponent `e`. -/
theorem lowTM_coeff_ser_sub_one (T : Finset Site) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowTM_ser T - 1) =
      ∑ S ∈ T.powerset, if S.Nonempty ∧ lowTM_expo S = e then 1 else 0 := by
  rw [map_sub, lowTM_coeff_ser, MvPowerSeries.coeff_one,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T),
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T), lowTM_expo_empty]
  have h : ∀ S ∈ T.powerset.erase ∅, (if lowTM_expo S = e then (1 : ℚ) else 0) =
      if S.Nonempty ∧ lowTM_expo S = e then 1 else 0 := by
    intro S hS
    have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 (Finset.ne_of_mem_erase hS)
    simp [hne]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.not_nonempty_empty, false_and, ↓reduceIte, zero_add, eq_comm (a := e)]
  ring

/-- `Ξ(T) - 1` has no constant term. -/
theorem lowTM_constantCoeff_ser_sub_one (T : Finset Site) :
    MvPowerSeries.constantCoeff (lowTM_ser T - 1) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, lowTM_coeff_ser_sub_one]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.2 fun h ↦ ?_
  exact absurd h.2 (lowTM_expo_ne_zero h.1)

/-- `Ξ(T)` has constant term `1`. -/
theorem lowTM_constantCoeff_ser (T : Finset Site) :
    MvPowerSeries.constantCoeff (lowTM_ser T) = 1 := by
  have h := lowTM_constantCoeff_ser_sub_one T
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- The coefficient of `x^e` in `log Ξ(T)`: `Σ_{k ≤ |e|} [log]_k [x^e] (Ξ(T) - 1)^k`. -/
theorem lowTM_coeff_log (T : Finset Site) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowTM_log T) =
      ∑ k ∈ Finset.range (e.degree + 1), PowerSeries.coeff k (PowerSeries.log ℚ) •
        MvPowerSeries.coeff e ((lowTM_ser T - 1) ^ k) := by
  rw [lowTM_log, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero (lowTM_constantCoeff_ser_sub_one T))]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hk'
  apply hk
  dsimp only
  rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : e.degree < k))
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k (lowTM_constantCoeff_ser_sub_one T))

/-- `Ξ(∅) - 1 = 0`. -/
theorem lowTM_ser_empty_sub_one : lowTM_ser ∅ - 1 = 0 := by
  ext e
  rw [lowTM_coeff_ser_sub_one, map_zero]
  simp

/-- The cluster weight of the empty set is `0`. -/
theorem lowTM_w_empty : lowTM_w ∅ = 0 := by
  have hlog : lowTM_log ∅ = 0 := by
    ext e
    rw [lowTM_coeff_log, map_zero, lowTM_ser_empty_sub_one]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | k
    · simp
    · simp
  simp [lowTM_w, hlog]

/-! ### Boundaries -/

/-- `v ∈ ∂_i S` iff exactly one of `v`, `v + e_i` lies in `S`. -/
theorem lowTM_mem_bdry {i : Fin 3} {S : Finset Site} {v : Site} :
    v ∈ lowT_bdry i S ↔ ¬((v ∈ S) ↔ (v + unitVec i ∈ S)) := by
  have h : v ∈ S.image (· - unitVec i) ↔ v + unitVec i ∈ S := by
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      simpa using hy
    · intro hv
      exact Finset.mem_image.2 ⟨v + unitVec i, hv, add_sub_cancel_right v _⟩
  simp only [lowT_bdry, Finset.mem_filter, Finset.mem_union, h, ne_eq, eq_iff_iff]
  tauto

/-- Directional boundaries add over disjoint unions joined by no bond. -/
theorem lowTM_bdry_card_union (i : Fin 3) {S₁ S₂ : Finset Site} (hd : Disjoint S₁ S₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ S₁ ∧ v + unitVec j ∈ S₂) ∧ ¬(v ∈ S₂ ∧ v + unitVec j ∈ S₁)) :
    (lowT_bdry i (S₁ ∪ S₂)).card = (lowT_bdry i S₁).card + (lowT_bdry i S₂).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    have h1 := hsep v i
    have h2 : v ∈ S₁ → v ∉ S₂ := fun h ↦ Finset.disjoint_left.1 hd h
    have h3 : v + unitVec i ∈ S₁ → v + unitVec i ∉ S₂ := fun h ↦ Finset.disjoint_left.1 hd h
    simp only [Finset.mem_union, lowTM_mem_bdry]
    tauto
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [lowTM_mem_bdry] at hv1 hv2
    have h1 := hsep v i
    have h2 : v ∈ S₁ → v ∉ S₂ := fun h ↦ Finset.disjoint_left.1 hd h
    have h3 : v + unitVec i ∈ S₁ → v + unitVec i ∉ S₂ := fun h ↦ Finset.disjoint_left.1 hd h
    tauto

/-- `A` is additive over disjoint unions joined by no bond. -/
theorem lowTM_A_union {S₁ S₂ : Finset Site} (hd : Disjoint S₁ S₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ S₁ ∧ v + unitVec j ∈ S₂) ∧ ¬(v ∈ S₂ ∧ v + unitVec j ∈ S₁)) :
    lowT_A (S₁ ∪ S₂) = lowT_A S₁ + lowT_A S₂ := by
  unfold lowT_A
  rw [lowTM_bdry_card_union 0 hd hsep]
  obtain ⟨r, hr⟩ := lowT_bdry_card_even 0 S₁
  obtain ⟨s, hs⟩ := lowT_bdry_card_even 0 S₂
  omega

/-- `B` is additive over disjoint unions joined by no bond. -/
theorem lowTM_B_union {S₁ S₂ : Finset Site} (hd : Disjoint S₁ S₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ S₁ ∧ v + unitVec j ∈ S₂) ∧ ¬(v ∈ S₂ ∧ v + unitVec j ∈ S₁)) :
    lowT_B (S₁ ∪ S₂) = lowT_B S₁ + lowT_B S₂ := by
  unfold lowT_B
  rw [lowTM_bdry_card_union 1 hd hsep, lowTM_bdry_card_union 2 hd hsep]
  obtain ⟨r, hr⟩ := lowT_bdry_card_even 1 S₁
  obtain ⟨s, hs⟩ := lowT_bdry_card_even 1 S₂
  obtain ⟨r', hr'⟩ := lowT_bdry_card_even 2 S₁
  obtain ⟨s', hs'⟩ := lowT_bdry_card_even 2 S₂
  omega

/-! ### Factorisation over non-adjacent unions -/

/-- `Ξ(T₁ ∪ T₂) = Ξ(T₁) Ξ(T₂)` when `T₁`, `T₂` are disjoint and joined by no bond. -/
theorem lowTM_poly_union {T₁ T₂ : Finset Site} (hd : Disjoint T₁ T₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ T₁ ∧ v + unitVec j ∈ T₂) ∧ ¬(v ∈ T₂ ∧ v + unitVec j ∈ T₁)) :
    lowTM_poly (T₁ ∪ T₂) = lowTM_poly T₁ * lowTM_poly T₂ := by
  unfold lowTM_poly
  rw [sum_powerset_union_eq_sum_product T₁ T₂ hd, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  rw [Finset.mem_powerset] at hS₁ hS₂
  have hS : Disjoint S₁ S₂ := (hd.mono_left hS₁).mono_right hS₂
  have hsep' : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ S₁ ∧ v + unitVec j ∈ S₂) ∧ ¬(v ∈ S₂ ∧ v + unitVec j ∈ S₁) := fun v j ↦
    ⟨fun h ↦ (hsep v j).1 ⟨hS₁ h.1, hS₂ h.2⟩, fun h ↦ (hsep v j).2 ⟨hS₂ h.1, hS₁ h.2⟩⟩
  rw [lowTM_A_union hS hsep', lowTM_B_union hS hsep']
  ring

/-- `log Ξ(T₁ ∪ T₂) = log Ξ(T₁) + log Ξ(T₂)` when `T₁`, `T₂` are disjoint and joined by no
bond. -/
theorem lowTM_log_union {T₁ T₂ : Finset Site} (hd : Disjoint T₁ T₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ T₁ ∧ v + unitVec j ∈ T₂) ∧ ¬(v ∈ T₂ ∧ v + unitVec j ∈ T₁)) :
    lowTM_log (T₁ ∪ T₂) = lowTM_log T₁ + lowTM_log T₂ := by
  unfold lowTM_log
  rw [lowTM_ser, lowTM_poly_union hd hsep, map_mul, MvPolynomial.coe_mul]
  exact log_subst_mul _ _ (lowTM_constantCoeff_ser T₁) (lowTM_constantCoeff_ser T₂)

/-- The cluster weight of a union of two nonempty disjoint sets joined by no bond vanishes. -/
theorem lowTM_w_union_eq_zero (T₁ T₂ : Finset Site) (h₁ : T₁.Nonempty) (h₂ : T₂.Nonempty)
    (hd : Disjoint T₁ T₂)
    (hsep : ∀ (v : Site) (j : Fin 3),
      ¬(v ∈ T₁ ∧ v + unitVec j ∈ T₂) ∧ ¬(v ∈ T₂ ∧ v + unitVec j ∈ T₁)) :
    lowTM_w (T₁ ∪ T₂) = 0 := by
  have hbij : lowTM_w (T₁ ∪ T₂) = ∑ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • lowTM_log (p.1 ∪ p.2) :=
    sum_powerset_union_eq_sum_product T₁ T₂ hd _
  have hterm : ∀ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • lowTM_log (p.1 ∪ p.2) =
        (-1 : ℚ) ^ (T₂ \ p.2).card • ((-1 : ℚ) ^ (T₁ \ p.1).card • lowTM_log p.1) +
          (-1 : ℚ) ^ (T₁ \ p.1).card • ((-1 : ℚ) ^ (T₂ \ p.2).card • lowTM_log p.2) := by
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
    rw [hcard, lowTM_log_union ((hd.mono_left hp.1).mono_right hp.2)
      fun v j ↦ ⟨fun h ↦ (hsep v j).1 ⟨hp.1 h.1, hp.2 h.2⟩,
        fun h ↦ (hsep v j).2 ⟨hp.2 h.1, hp.1 h.2⟩⟩, pow_add, smul_add,
      smul_smul, smul_smul, mul_comm ((-1 : ℚ) ^ (T₂ \ p.2).card)]
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sdiff T₁ h₁,
    sum_powerset_neg_one_pow_card_sdiff T₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

/-! ### Translation invariance -/

/-- The boundary of a translate is the translate of the boundary. -/
theorem lowTM_bdry_image_add (i : Fin 3) (S : Finset Site) (a : Site) :
    lowT_bdry i (S.image (· + a)) = (lowT_bdry i S).image (· + a) := by
  ext v
  rw [mem_image_add_iff, lowTM_mem_bdry, lowTM_mem_bdry, mem_image_add_iff, mem_image_add_iff,
    show v + unitVec i - a = v - a + unitVec i by abel]

/-- `A` is translation invariant. -/
theorem lowTM_A_image_add (S : Finset Site) (a : Site) : lowT_A (S.image (· + a)) = lowT_A S := by
  unfold lowT_A
  rw [lowTM_bdry_image_add, Finset.card_image_of_injective _ (add_left_injective a)]

/-- `B` is translation invariant. -/
theorem lowTM_B_image_add (S : Finset Site) (a : Site) : lowT_B (S.image (· + a)) = lowT_B S := by
  unfold lowT_B
  rw [lowTM_bdry_image_add, lowTM_bdry_image_add,
    Finset.card_image_of_injective _ (add_left_injective a),
    Finset.card_image_of_injective _ (add_left_injective a)]

/-- The weight exponent is translation invariant. -/
theorem lowTM_expo_image_add (S : Finset Site) (a : Site) :
    lowTM_expo (S.image (· + a)) = lowTM_expo S := by
  rw [lowTM_expo, lowTM_A_image_add, lowTM_B_image_add, lowTM_expo]

/-- `Ξ` is translation invariant. -/
theorem lowTM_poly_image_add (T : Finset Site) (a : Site) :
    lowTM_poly (T.image (· + a)) = lowTM_poly T := by
  unfold lowTM_poly
  rw [sum_powerset_image_add]
  simp only [lowTM_A_image_add, lowTM_B_image_add]

/-- `log Ξ` is translation invariant. -/
theorem lowTM_log_image_add (T : Finset Site) (a : Site) :
    lowTM_log (T.image (· + a)) = lowTM_log T := by
  rw [lowTM_log, lowTM_ser, lowTM_poly_image_add, ← lowTM_ser, ← lowTM_log]

/-- The cluster weight is translation invariant. -/
theorem lowTM_w_image_add (T : Finset Site) (a : Site) :
    lowTM_w (T.image (· + a)) = lowTM_w T := by
  unfold lowTM_w
  rw [sum_powerset_image_add]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  rw [lowTM_log_image_add, ← Finset.image_sdiff _ _ (add_left_injective a),
    Finset.card_image_of_injective _ (add_left_injective a)]

/-! ### The slab argument -/

/-- If the cluster weight of `T` is nonzero and two sites of `T` lie on either side of the level
`c + 1/2` in direction `d`, then some site of `T` lies at level `c` in direction `d`. -/
theorem lowTM_exists_mem_level {T : Finset Site} (hT : lowTM_w T ≠ 0) (d : Fin 3) {u w : Site}
    (hu : u ∈ T) (hw : w ∈ T) {c : ℤ} (huc : u d ≤ c) (hcw : c < w d) : ∃ z ∈ T, z d = c := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (z : Site) (e : Fin 3),
      (z + unitVec e) d = z d + if e = d then 1 else 0 := fun z e ↦ by
    simp [unitVec, Pi.single_apply, eq_comm]
  apply hT
  rw [← Finset.filter_union_filter_not_eq (fun z : Site ↦ z d ≤ c) T]
  apply lowTM_w_union_eq_zero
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
