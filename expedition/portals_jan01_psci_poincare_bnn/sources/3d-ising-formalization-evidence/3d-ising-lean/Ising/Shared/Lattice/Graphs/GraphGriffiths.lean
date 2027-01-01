import Ising.Shared.Lattice.Currents.SwitchingLemma

/-!
# Griffiths inequalities on a finite graph, from the switching lemma
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Double-current weights are nonnegative for nonnegative couplings. -/
theorem doubleCurrentWeight_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (P : SimpleGraph V → Prop) :
    0 ≤ doubleCurrentWeight E J A B P :=
  tsum_nonneg fun p ↦ Set.indicator_nonneg
    (fun q _ ↦ mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)) p

/-- Double-current weights are monotone in the event. -/
theorem doubleCurrentWeight_mono (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) {P Q : SimpleGraph V → Prop}
    (hPQ : ∀ G, P G → Q G) :
    doubleCurrentWeight E J A B P ≤ doubleCurrentWeight E J A B Q := by
  have hnn : ∀ q : (E → ℕ) × (E → ℕ), 0 ≤ currentWeight E J q.1 * currentWeight E J q.2 :=
    fun q ↦ mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)
  unfold doubleCurrentWeight
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_doubleCurrent E J hJ _)
    (summable_doubleCurrent E J hJ _)
  exact Set.indicator_le_indicator_of_subset
    (fun q hq ↦ by exact ⟨hq.1, hq.2.1, hPQ _ hq.2.2⟩) hnn p

/-- `σ_A σ_B = σ_{A Δ B}`, since spins square to one. -/
theorem prod_spin_mul_prod_spin (S A B : Finset V) :
    (∏ x ∈ A, spin S x) * ∏ x ∈ B, spin S x = ∏ x ∈ symmDiff A B, spin S x := by
  have hsq : ∏ x ∈ A ∩ B, spin S x * spin S x = 1 :=
    Finset.prod_eq_one fun x _ ↦ by unfold spin; split_ifs <;> norm_num
  rw [← Finset.prod_inter_mul_prod_sdiff A B, ← Finset.prod_inter_mul_prod_sdiff B A,
    symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff,
    Finset.inter_comm B A]
  calc _ = (∏ x ∈ A ∩ B, spin S x * spin S x) *
        ((∏ x ∈ A \ B, spin S x) * ∏ x ∈ B \ A, spin S x) := by
          rw [Finset.prod_mul_distrib]
          ring
    _ = _ := by rw [hsq, one_mul]

/-- A double-current probability lies in `[0, 1]`. -/
theorem doubleCurrentProb_mem_Icc (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (P : SimpleGraph V → Prop) :
    doubleCurrentProb E J A B P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (doubleCurrentWeight_nonneg E J hJ A B P)
    (doubleCurrentWeight_nonneg E J hJ A B _), ?_⟩
  exact div_le_one_of_le₀ (doubleCurrentWeight_mono E J hJ A B fun _ _ ↦ trivial)
    (doubleCurrentWeight_nonneg E J hJ A B _)

/-- First Griffiths inequality: `⟨σ_A⟩ ≥ 0`. -/
theorem graphGibbs_prod_spin_nonneg (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Finset V) (hA : A ⊆ Vs) :
    0 ≤ graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) := by
  rw [graphGibbs_prod_spin_eq Vs E J hE hJ A hA]
  exact div_nonneg (currentSum_nonneg E J hJ _) (currentSum_empty_pos E J hJ).le

/-- Correlations are at most `1` in absolute value. -/
theorem abs_graphGibbs_prod_spin_le_one (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (A : Finset V) :
    |graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x)| ≤ 1 := by
  unfold graphGibbs
  have hpos : 0 < ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e) :=
    Finset.sum_pos (fun S _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun S _ ↦ ?_))
  rw [abs_mul, Finset.abs_prod, Finset.prod_congr rfl (fun x _ ↦ abs_spin S x),
    Finset.prod_const_one, one_mul, abs_of_pos (Real.exp_pos _)]

/-- Second Griffiths inequality for a pair: `⟨σ_A⟩ ⟨σ_c σ_d⟩ ≤ ⟨σ_A σ_c σ_d⟩`. -/
theorem graphGibbs_prod_spin_mul_le (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Finset V) (hA : A ⊆ Vs) (c d : V) (hc : c ∈ Vs) (hd : d ∈ Vs) (hcd : c ≠ d) :
    graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) *
        graphGibbs Vs E J (fun S ↦ spin S c * spin S d) ≤
      graphGibbs Vs E J (fun S ↦ (∏ x ∈ A, spin S x) * (spin S c * spin S d)) := by
  have hcd' : ({c, d} : Finset V) ⊆ Vs := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · rw [Finset.mem_singleton.1 hx]
      exact hd
  have hAcd : symmDiff A {c, d} ⊆ Vs := by
    intro x hx
    rcases Finset.mem_symmDiff.1 hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hA h
    · exact hcd' h
  have e1 : graphGibbs Vs E J (fun S ↦ spin S c * spin S d) =
      graphGibbs Vs E J (fun S ↦ ∏ x ∈ ({c, d} : Finset V), spin S x) := by
    congr 1
    funext S
    rw [Finset.prod_pair hcd]
  have e2 : graphGibbs Vs E J (fun S ↦ (∏ x ∈ A, spin S x) * (spin S c * spin S d)) =
      graphGibbs Vs E J (fun S ↦ ∏ x ∈ symmDiff A {c, d}, spin S x) := by
    congr 1
    funext S
    rw [← Finset.prod_pair hcd, prod_spin_mul_prod_spin]
  rw [e1, e2, graphGibbs_prod_spin_eq Vs E J hE hJ A hA,
    graphGibbs_prod_spin_eq Vs E J hE hJ _ hcd', graphGibbs_prod_spin_eq Vs E J hE hJ _ hAcd]
  have hZ := currentSum_empty_pos E J hJ
  have key : currentSum E J (A : Set V) * currentSum E J {c, d} ≤
      currentSum E J (symmDiff (A : Set V) {c, d}) * currentSum E J ∅ := by
    rw [← doubleCurrentWeight_true E J hJ, ← doubleCurrentWeight_true E J hJ,
      doubleCurrentWeight_switch E J (fun e he ↦ (hE e he).1) hJ _ c d hcd]
    exact doubleCurrentWeight_mono E J hJ _ _ fun _ _ ↦ trivial
  rw [Finset.coe_symmDiff, Finset.coe_insert, Finset.coe_singleton, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  calc _ ≤ currentSum E J (symmDiff (A : Set V) {c, d}) * currentSum E J ∅ *
        currentSum E J ∅ := mul_le_mul_of_nonneg_right key hZ.le
    _ = _ := by ring

end Ising3D
