/- Reading edition
Bounds heights of vectors with entries zero or ±1 and of permutation products of matrix
entries, then assembles the supplementary linear algebra input.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.I.InvariantAnnihilatorMatrices
set_option autoImplicit false

open Matrix Equiv
namespace CanonicalHeights2.P.UniformizationHoms

theorem height_le_zero_of_zero_or_sq_eq_one (hk : ProjectiveHeightLaws) {κ : Type} [Fintype κ] {y : κ → Q} (h : ∀ j, y j = 0 ∨ y j ^ 2 = 1) : ht y ≤ 0 :=
  ((hk _ κ (tensorPower 0 (1 : Unit → Q)) y).2.2.2.2.2.1 fun j => (h j).imp id fun e => ⟨Fin.elim0, y j, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, e⟩, by simp [tensorPower]⟩).trans_eq
    (((hk Unit κ 1 y).2.2.2.2.1 0).trans (by simp))

theorem height_perm_products_le_card_mul (hk : ProjectiveHeightLaws) {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι Q} {H : ℝ} (H0 : 0 ≤ H) (h : ∀ l, ht (M l) ≤ H) (s : Finset ι) :
    ht (fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) ≤ s.card * H := by
  induction s using Finset.induction_on with
  | empty => exact (height_le_zero_of_zero_or_sq_eq_one hk fun _ => .inr (by simp)).trans (by simp)
  | insert a s n ih =>
    simp only [Finset.prod_insert n]
    by_cases z : M a = 0 ∨ (fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) = 0
    · exact (height_le_zero_of_zero_or_sq_eq_one hk fun σ => .inl (mul_eq_zero.2 (z.imp (congrFun · _) (congrFun · σ)))).trans (by positivity)
    rw [not_or] at z
    refine ((hk _ _ (toTensor2 (M a) fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) _).2.2.2.2.2.1 fun σ => .inr ⟨(σ a, σ), 1, IsOfFinOrder.one, (one_mul _).symm⟩).trans ?_
    rw [(hk _ _ _ _).2.2.2.1 z.1 z.2, Finset.card_insert_of_notMem n]
    push_cast
    linarith [h a]

end CanonicalHeights2.P.UniformizationHoms
open CanonicalHeights2 CanonicalHeights2.P.UniformizationHoms

theorem CanonicalHeights2.P.ratio_scalar_descends (hk : CanonicalHeights2.ProjectiveHeightLaws) : CanonicalHeights2.GaloisAnnihilatorHeightBound := by
  intro α ι _ k r hr
  classical
  obtain ⟨G, g1, g2, hAnnihilates, hNormalized⟩ := exists_normalized_annihilator_matrix r
  refine ⟨G, fun i j => ?_, fun p => ⟨fun h => g2 p h ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun h a => ?_⟩, fun H H0 h i => ?_⟩
  · obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (G i j)).2 fun s => congrFun (annihilator_row_fixed_by_aut hr g1 g2 hAnnihilates s i) j
    exact e ▸ c.2
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    simp [sum_dotProduct, g1]
  rcases hNormalized i with z | ⟨o, c, c0, M, m, e⟩
  · exact (height_le_zero_of_zero_or_sq_eq_one hk fun j => by cases j <;> simp [one2, z]).trans (by positivity)
  refine ((hk _ _ (G i) _).2.2.2.2.2.1 fun j => .inr ⟨j.elim i id, 1, IsOfFinOrder.one, by cases j <;> simp [one2, o]⟩).trans ?_
  rw [(hk _ Unit (G i) 1).2.1 _ ⟨c, c0, e⟩]
  refine ((hk _ ι _ 1).2.2.2.2.2.2.2 _).trans ?_
  have h1 := height_perm_products_le_card_mul hk (M := M) H0 (fun l => (m l).elim (fun ⟨a, u⟩ => u ▸ h a) fun u => (height_le_zero_of_zero_or_sq_eq_one hk fun j => (u j).imp id fun v => by rw [v, one_pow]).trans H0) Finset.univ
  have h2 := height_le_zero_of_zero_or_sq_eq_one hk (y := fun p : ι × Perm ι => (of fun j (σ : Perm ι) => if σ i = j then ((Perm.sign σ : ℤ) : Q) else 0) p.1 p.2) fun p => by
    simp only [of_apply]
    split_ifs
    · rcases Int.units_eq_one_or (Perm.sign p.2) with u | u <;> simp [u]
    · exact .inl rfl
  rw [Fintype.card_perm, mul_add]
  rw [Finset.card_univ] at h1
  linarith [log_factorial_le_sq2 (Fintype.card ι)]
