section Coupled
instance {ι : Type*} (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (i j : ι) :
    Decidable (unionRel R i j) := by unfold unionRel; infer_instance

instance {ι : Type*} (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (i j : ι) :
    Decidable (mutualRel R i j) := by unfold mutualRel; infer_instance

/-- Directed nearest-neighbour coupling does not conserve total spin: explicit points
0, 2, 3 with `k = 1` and some choice of unit headings give a nonzero total torque. -/
theorem directed_knn_breaks_spin {J : ℝ} (hJ : J ≠ 0) :
    ∃ v : Fin 3 → V3, (∀ i, v i ⬝ᵥ v i = 1) ∧
      ∑ i, v i ⨯₃ field J (adj (knn (lineDist ![0, 2, 3]) 1)) v i ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := (spin_conservation_iff_symmetric hJ).1 hc 0 1
  have h01 : adj (knn (lineDist ![0, 2, 3]) 1) 0 1 = 1 := ite_eq_left knn_not_reciprocal.1
  have h10 : adj (knn (lineDist ![0, 2, 3]) 1) 1 0 = 0 := ite_eq_right knn_not_reciprocal.2
  rw [h01, h10] at h
  exact one_ne_zero h

variable {ι : Type*} [Fintype ι]

/-- Union and mutual symmetrisation both restore a vanishing total torque. -/
theorem union_knn_restores_spin (J : ℝ) (R : ι → ι → Prop) [∀ i j, Decidable (R i j)]
    (v : ι → V3) : ∑ i, v i ⨯₃ field J (adj (unionRel R)) v i = 0 :=
  exchange_torque_sum_zero J (fun i j => by simp only [adj, unionRel_symm R i j]) v

theorem mutual_knn_restores_spin (J : ℝ) (R : ι → ι → Prop) [∀ i j, Decidable (R i j)]
    (v : ι → V3) : ∑ i, v i ⨯₃ field J (adj (mutualRel R)) v i = 0 :=
  exchange_torque_sum_zero J (fun i j => by simp only [adj, mutualRel_symm R i j]) v
end Coupled
