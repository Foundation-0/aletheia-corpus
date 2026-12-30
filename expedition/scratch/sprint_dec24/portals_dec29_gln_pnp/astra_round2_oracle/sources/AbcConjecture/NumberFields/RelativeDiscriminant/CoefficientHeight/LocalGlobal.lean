import Mathlib.NumberTheory.Height.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

namespace AbcNumberFields.Relative.CoeffHeight
open Height Height.AdmissibleAbsValues

private theorem hasFiniteMulSupport_max_one {K : Type} [Field K] [AdmissibleAbsValues K] (z : K) :
    Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  · fun_prop

theorem mulHeight₁_le_of_local {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type} (s : Finset ι) (y : ι → K)
    (x : K) (C : ℝ) (e : ℕ) (hC : 0 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), max (v x) 1 ≤ C * ∏ i ∈ s, max (v (y i)) 1 ^ e)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), max (v x) 1 ≤ ∏ i ∈ s, max (v (y i)) 1 ^ e) :
    mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
  classical
  have hfin := hasFiniteMulSupport_max_one (K := K)
  have hpow : ∀ z : K, Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1 ^ e :=
    fun z ↦ by have := hfin z; fun_prop
  have hprod : Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ ∏ i ∈ s, max (v.val (y i)) 1 ^ e := by
    have := hpow; fun_prop
  have harchEq : (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod =
      C ^ totalWeight K * ∏ i ∈ s, (archAbsVal.map fun v ↦ max (v (y i)) 1).prod ^ e := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [totalWeight, Multiset.prod_map_pow]
  have hnonEq : ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e =
      ∏ i ∈ s, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (y i)) 1) ^ e := by
    rw [finprod_prod_comm _ _ fun i _ ↦ hpow (y i)]
    exact Finset.prod_congr rfl fun i _ ↦ (finprod_pow (hfin (y i)) e).symm
  calc mulHeight₁ x
      = (archAbsVal.map fun v ↦ max (v x) 1).prod * ∏ᶠ v : nonarchAbsVal (K := K), max (v.val x) 1 :=
        mulHeight₁_eq x
    _ ≤ (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e := by
        refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity) ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) harch
        · exact finprod_le_finprod₀ (hfin x) (fun _ ↦ by positivity) hprod fun v ↦ hnon v.val v.prop
        · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
    _ = C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
        rw [harchEq, hnonEq]
        simp only [mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

private theorem abv_prod_le_prod_max_one {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type} [Fintype ι]
    (r : ι → K) (t : Finset ι) : v (∏ i ∈ t, r i) ≤ ∏ i, max (v (r i)) 1 := by
  rw [map_prod]
  calc ∏ i ∈ t, v (r i) ≤ ∏ i ∈ t, max (v (r i)) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ le_max_left _ _
    _ ≤ ∏ i, max (v (r i)) 1 :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ t) (fun _ _ ↦ by positivity)
          fun _ _ _ ↦ le_max_right _ _

theorem max_abv_esymm_le {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type} [Fintype ι] (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le h2 hA)
  rw [Finset.esymm_map_val]
  calc v (∑ t ∈ Finset.powersetCard j Finset.univ, t.prod r)
      ≤ ∑ t ∈ Finset.powersetCard j Finset.univ, v (t.prod r) := v.sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ∏ i, max (v (r i)) 1 :=
        Finset.sum_le_sum fun t _ ↦ abv_prod_le_prod_max_one v r t
    _ = (Finset.powersetCard j (Finset.univ : Finset ι)).card * ∏ i, max (v (r i)) 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hA)
        rw [Finset.card_powersetCard, Finset.card_univ]
        exact_mod_cast Nat.choose_le_two_pow _ _

theorem max_abv_esymm_le_of_isNonarchimedean {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {ι : Type} [Fintype ι] (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  refine max_le ?_ hA
  rw [Finset.esymm_map_val]
  rcases (Finset.powersetCard j (Finset.univ : Finset ι)).eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, map_zero]
    exact zero_le_one.trans hA
  · exact (hv.apply_sum_le_sup hs).trans
      (Finset.sup'_le hs _ fun t _ ↦ abv_prod_le_prod_max_one v r t)

end AbcNumberFields.Relative.CoeffHeight
