/- Reading edition
Establishes iterated growth bounds for finite unions, insertions and images, then bounds
the cardinalities of coefficient sets of univariate and bivariate polynomials.
-/

module
public import P.Arithmetic.S.SparsePolynomialSizeFunction
public import P.Arithmetic.P.PolynomialDescentByJointDetection

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section Sets
variable {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {α β : Type*} {Z W : Set α}

private theorem encard_finset_biUnion_le_sum (s : Finset β) (U : β → Set α) :
    (⋃ l ∈ s, U l).encard ≤ ∑ l ∈ s, (U l).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

include hG

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_le_iterate_mono {j : ℕ} (hDataZ : Z.encard ≤ (G^[i] b : ℕ)) (hij : i ≤ j) :
    Z.encard ≤ (G^[j] b : ℕ) :=
  hDataZ.trans (by exact_mod_cast hG.iterate_growth_le_tower hij le_rfl)

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_union_le_iterate (hDataZ : Z.encard ≤ (G^[i] b : ℕ)) (hW : W.encard ≤ (G^[i] b : ℕ)) :
    (Z ∪ W).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (Z ∪ W).encard ≤ Z.encard + W.encard := Set.encard_union_le Z W
    _ ≤ ((G^[i] b + G^[i] b : ℕ) : ℕ∞) := by push_cast; exact add_le_add hDataZ hW
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.val_add_le le_rfl le_rfl

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_insert_le_iterate (a : α) (hDataZ : Z.encard ≤ (G^[i] b : ℕ)) :
    (insert a Z).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (insert a Z).encard ≤ Z.encard + 1 := Set.encard_insert_le Z a
    _ ≤ ((G^[i] b + 1 : ℕ) : ℕ∞) := by push_cast; exact add_le_add hDataZ le_rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.add_one_le_iterate_succ le_rfl

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_singleton_le_iterate (a : α) : ({a} : Set α).encard ≤ (G^[i + 1] b : ℕ) := by
  rw [Set.encard_singleton]
  exact_mod_cast hG.one_le_bound3

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_image_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α)
    (T : Set β) :
    (u '' T).encard ≤ (G^[i] b : ℕ) := by
  calc (u '' T).encard ≤ T.encard := Set.encard_image_le u T
    _ ≤ ENat.card β := Set.encard_le_card
    _ = (Nat.card β : ℕ∞) := ENat.card_eq_coe_natCard β
    _ ≤ (G^[i] b : ℕ) := by exact_mod_cast hG.up hβ le_rfl

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_range_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α) :
    (Set.range u).encard ≤ (G^[i] b : ℕ) := by
  rw [← Set.image_univ]
  exact hG.encard_image_le_iterate hβ u Set.univ

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_i_union_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l, U l).encard ≤ (G^[i + 1] b : ℕ) := by
  have := Fintype.ofFinite β
  have hsub : (⋃ l, U l) ⊆ ⋃ l ∈ (Finset.univ : Finset β), U l := by simp
  calc (⋃ l, U l).encard ≤ ∑ l ∈ (Finset.univ : Finset β), (U l).encard :=
        (Set.encard_le_encard hsub).trans (encard_finset_biUnion_le_sum _ U)
    _ ≤ (Finset.univ : Finset β).card • ((G^[i] b : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hU l
    _ = ((Nat.card β * G^[i] b : ℕ) : ℕ∞) := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.val_prod_le_add hβ le_rfl

theorem _root_.ArithmeticCore.V.Vojta.Good.encard_bi_union_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) (T : Set β)
    {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l ∈ T, U l).encard ≤ (G^[i + 1] b : ℕ) :=
  (Set.encard_le_encard (Set.iUnion₂_subset fun l _ => Set.subset_iUnion U l)).trans (hG.encard_i_union_le_iterate hβ hU)

end Sets

variable {R : Type} [CommRing R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem RingSize2.encard_coeffs_le_iterate {q : R[X]} (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) :
    (coeffRange q).encard ≤ (G^[i + 2] b : ℕ) := by
  have hd : q.natDegree + 1 ≤ G^[i + 1] b := hG.add_one_le_iterate_succ (ν.natDegree_le2 hG hq)
  have hsub : coeffRange q ⊆ insert 0 (Set.range fun j : Fin (q.natDegree + 1) => q.coeff j) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ q.natDegree
    · exact Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hk)))
  exact (Set.encard_le_encard hsub).trans
    (hG.encard_insert_le_iterate 0 (hG.encard_range_le_iterate (hG.natCard_fin_le_iterate hd) _))

theorem RingSize2.encard_bivariateCoeffSet_le_iterate {q : R[X][Y]} (hq : ν.bivariatePolySize.size q ≤ G^[i] b) :
    (bivariateCoeffSet q).encard ≤ (G^[i + 5] b : ℕ) := by
  have hd : q.natDegree + 2 ≤ G^[i + 3] b := by
    have h₁ := hG.add_one_le_iterate_succ (hG.add_one_le_iterate_succ (ν.doubleCoverPoly.natDegree_le2 hG hq))
    exact hG.up (by omega) (by omega)
  have hsub : bivariateCoeffSet q ⊆ ⋃ j : Fin (q.natDegree + 2), coeffRange (q.coeff j) := by
    rintro _ ⟨⟨k, j⟩, rfl⟩
    by_cases hj : j ≤ q.natDegree
    · exact Set.mem_iUnion.2 ⟨⟨j, by omega⟩, k, rfl⟩
    · refine Set.mem_iUnion.2 ⟨⟨q.natDegree + 1, by omega⟩, 0, ?_⟩
      simp only [coeff_eq_zero_of_natDegree_lt (not_le.1 hj),
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree), coeff_zero]
  have hU : ∀ j : Fin (q.natDegree + 2), (coeffRange (q.coeff (j : ℕ))).encard ≤ (G^[i + 3] b : ℕ) :=
    fun j => ν.encard_coeffs_le_iterate hG (ν.doubleCoverPoly.size_coeff_le_iterate hG hq j)
  exact (Set.encard_le_encard hsub).trans
    (hG.encard_le_iterate_mono (hG.encard_i_union_le_iterate (hG.natCard_fin_le_iterate hd) hU) (by omega))

end ArithmeticCore.FrobeniusProjectiveFiltration
