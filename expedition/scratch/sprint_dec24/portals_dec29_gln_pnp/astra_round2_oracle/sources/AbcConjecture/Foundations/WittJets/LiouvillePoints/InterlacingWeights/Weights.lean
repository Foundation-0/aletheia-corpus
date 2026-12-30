module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses

@[expose] public section

open scoped NNReal BigOperators

namespace AbcFoundations.Heights.OrderLadder

variable {n : ℕ} (o : Fin n)

theorem sum_sing_mul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (sing o t j : ℝ) * f j = t * f o := by
  simp [sing, apply_ite NNReal.toReal]

theorem lev_sing (t : ℝ≥0) (l : ℕ) : lev (sing o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [lev, Finset.sum_eq_single o (fun j _ hj => by simp [sing, hj]) (by simp)]
  simp [sing]

theorem orderClassWeight_succ (i : ℕ) : orderClassWeight o (i + 1) = orderClassWeight o i + sing o 1 := by
  funext j
  simp only [orderClassWeight, sing, Pi.add_apply]
  split_ifs <;> simp

theorem lev_orderClassWeight_of_lt (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : lev (orderClassWeight o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [orderClassWeight, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl

theorem orderClassWeight_sub_sing (i : ℕ) (j : Fin n) : (orderClassWeight o i j : ℝ) - sing o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [orderClassWeight, sing, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sum_lt (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_orderClassWeight_sub_sing_le (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((orderClassWeight o i j : ℝ) - sing o i j) * (orderClassWeight o i j' - sing o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((orderClassWeight o i j : ℝ) - sing o i j) * (orderClassWeight o i j' - sing o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sum_lt]
    simp only [orderClassWeight_sub_sing]
    split_ifs <;> simp
  simp only [inner]
  rw [sum_lt o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), sum_min_succ]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end AbcFoundations.Heights.OrderLadder
