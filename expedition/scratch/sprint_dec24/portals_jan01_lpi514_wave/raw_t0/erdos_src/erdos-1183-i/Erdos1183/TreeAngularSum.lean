import Erdos1183.TreeAngular

/-! Summing over the actual slot list and the actual band list costs
one copy of the angular fee and one copy of the local error. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal.Run Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {s : Tree.Stage α} {wt : α → ℕ} {P : Recipe}
    {m H B c i : ℕ} {v : Kit H} {u : BandPlan H B c P}

theorem bands_le (h : P.Valid) : P.bands.card ≤ P.F :=
  (card_filter_le _ _).trans ((card_range _).le.trans h.log)

theorem residual (h : P.Valid) :
    (P.F:ℝ)*(P.F*((P.N/P.F^4:ℕ):ℝ)) ≤ Rate.error P.N * P.N := by
  have hh : P.F*(P.F*(P.N/P.F^4)) ≤ P.N/P.F^2 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos P.positive)).mpr
    rw [show P.F*(P.F*(P.N/P.F^4))*P.F^2 = P.N/P.F^4*P.F^4 by ring]
    exact Nat.div_mul_le_self _ _
  exact (by exact_mod_cast hh : (P.F:ℝ)*(P.F*((P.N/P.F^4:ℕ):ℝ)) ≤ ((P.N/P.F^2:ℕ):ℝ)).trans
    h.node_rate

namespace Early
variable (he : u.Early)

theorem cost_le (s : Tree.Stage α) (wt : α → ℕ) :
    (∑ i : u.Cell v m, he.cost s.P wt i) ≤ Sweep.fees v m c wt s := by
  let f := fun i : Sweep.Slots v m c => (Sweep.book v i).price s.P wt
  have h := sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ (univ.image (he.slot (v := v) (m := m))))
    (fun i _ _ => (Sweep.book v i).positive s.P wt)
  rw [sum_image he.inj.injOn] at h
  exact h

theorem sum (hn : P.N = s.P.length wt) :
    (∑ _ ∈ P.bands, ∑ i : u.Cell v m, he.tax s.P wt i) ≤
      Sweep.fees v m c wt s + Rate.error P.N * P.N := by
  have hn' : 0 ≤ ∑ i : u.Cell v m, he.tax s.P wt i := sum_nonneg fun _ _ => he.tax_nn ..
  have hu : Fintype.card (u.Cell v m) ≤ P.F := (u.valid.frame v m u.slots u.reach).slots
  have hf : (P.F:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.positive.ne'
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bands_le u.valid)) hn').trans ?_
  unfold tax
  rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,card_univ,← hn,mul_add,mul_div_cancel₀ _ hf]
  exact add_le_add (he.cost_le s wt) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
      (residual u.valid))

end Early
end
end Erdos1183.Tree.Compare.BandPlan
