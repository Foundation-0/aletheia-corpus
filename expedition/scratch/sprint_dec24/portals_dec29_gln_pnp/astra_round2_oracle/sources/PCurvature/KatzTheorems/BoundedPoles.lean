import PCurvature.KatzTheorems.EulerOperator
namespace PCurvatureTheory.Katz
open Polynomial
open HahnSeries (single)
open scoped LaurentSeries
variable {K ι : Type*} [Field K] [Fintype ι] {C : Matrix ι ι K⸨X⸩} {w : ι → K⸨X⸩} {a m : ℤ} {P : K[X]}

theorem exists_indicial (h : w ∈ stable C m) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ Fintype.card ι ∧ aeval (nabla C) P w ∈ stable C (m + 1) := by
  classical
  obtain ⟨g, hg, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := K⸨X⸩)
    (v := fun n : Fin (Fintype.card ι + 1) => (nabla C ^ n.1) w)).1 fun h => by simpa using h.fintype_card_le_finrank
  obtain ⟨i, hi, hm⟩ := Set.exists_min_image {i | g i ≠ 0} (fun i => (g i).order) (Set.toFinite _) ⟨i, hi⟩
  let f n : K⸨X⸩ := single (-(g i).order) 1 * g n
  have hf : ∑ n, f n • (nabla C ^ n.1) w = 0 := by simp only [f, mul_smul, ← Finset.smul_sum, hg, smul_zero]
  have h0 n : Deep 0 (f n) := by
    by_cases hn : g n = 0
    · simp [f, hn, Deep]
    exact ((deep_single _ 1).mul (deep_order (g n))).mono (by have := hm n hn; omega)
  refine ⟨∑ n, monomial n.1 ((f n).coeff 0), fun e => hi ?_,
    natDegree_sum_le_of_forall_le _ _ fun n _ => (natDegree_monomial_le _).trans n.is_le, ?_⟩
  · simpa [coeff_monomial, Fin.val_inj, f, HahnSeries.coeff_single_mul] using congrArg (coeff · i.1) e
  rw [← sub_zero (aeval (nabla C) _ w), ← hf, map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib, add_comm m]
  refine sum_mem fun n _ => ?_
  rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, smul_row, ← sub_smul]
  refine smul_mem_stable (fun k hk => ?_) (pow_mem_stable h _)
  by_cases e : k = 0
  · simp [e]
  · simp [e, h0 n k (by omega)]

theorem exists_recurrence (h : w ∈ stable C a) (m : ℤ) : ∃ P : K[X], P ≠ 0 ∧ aeval (nabla C) P w ∈ stable C m := by
  rcases le_total m a with hm | hm
  · exact ⟨1, one_ne_zero, by simpa using stable_mono h hm⟩
  induction m, hm using Int.leInduction with
  | base => exact ⟨1, one_ne_zero, by simpa⟩
  | succ m _ ih =>
    obtain ⟨P, hP, h⟩ := ih
    obtain ⟨Q, hQ, -, h⟩ := exists_indicial h
    exact ⟨Q * P, mul_ne_zero hQ hP, by simpa⟩

theorem stable_of_aeval (hP : P ≠ 0) (h : aeval (nabla C) P w ∈ stable C m)
    (hw : ∀ n ≤ P.natDegree, (nabla C ^ n) w ∈ deep K ι m) : w ∈ stable C m := fun n => by
  rw [← aeval_X_pow (R := K), ← EuclideanDomain.div_add_mod' (X ^ n) P, map_add, map_mul]
  refine add_mem (aeval_mem_stable h _ 0) ?_
  rw [aeval_endomorphism]
  exact sum_mem fun k hk => Submodule.smul_mem _ _
    (hw k ((le_natDegree_of_mem_supp k hk).trans (natDegree_le_natDegree (degree_mod_lt _ hP).le)))

theorem exists_stable (hP : P ≠ 0) (h : aeval (nabla C) P w = 0) : ∃ m, w ∈ stable C m := by
  obtain ⟨m, -, hm⟩ := exists_deep fun x : Fin (P.natDegree + 1) × ι => (nabla C ^ x.1.1) w x.2
  exact ⟨m, stable_of_aeval hP (by simp [h]) fun n hn j => hm (⟨n, by omega⟩, j)⟩

theorem stable_of_first (h : w ∈ stable C a) (hw : ∀ n ≤ Fintype.card ι, (nabla C ^ n) w ∈ deep K ι m) : w ∈ stable C m := by
  rcases le_total m a with hm | hm
  · exact stable_mono h hm
  induction m, hm using Int.leInduction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨P, hP, hd, h⟩ := exists_indicial (ih fun n hn j => (hw n hn j).mono (by omega))
    exact stable_of_aeval hP h fun n hn => hw n (hn.trans hd)

end PCurvatureTheory.Katz
