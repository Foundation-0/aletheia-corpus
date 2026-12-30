import PCurvature.ZeroEstimate.Jets.Relations
import PCurvature.ZeroEstimate.Jets.Minors

namespace PCurvatureTheory.Zero

open Polynomial Filter Module IsLocalRing Jets
open scoped PowerSeries

variable {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι] [CharZero K]

theorem Effective.independent {τ : Type} [Fintype τ] {S : Sys K ι} {B : τ → Matrix ι ι K[X]} (eff : Effective S B) (irred : S.Irred) {Y : τ → Matrix ι ι K⟦X⟧}
    (hY : ∀ t, (S.q : K⟦X⟧) • (Y t).map (PowerSeries.derivative (R := K)) =
      S.A.map (fun a : K[X] => (a : K⟦X⟧)) * Y t + (B t).map (fun a : K[X] => (a : K⟦X⟧)) * S.fund) :
    LinearIndependent K[X] fun x : Option τ × ι × ι => x.1.elim S.fund Y x.2.1 x.2.2 := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have e : ∑ i, ∑ j, (c (none, i, j) : K⟦X⟧) * S.fund i j + pair (fun (n : ι × τ) i => Y n.2 i n.1) (fun n i => c (some n.2, i, n.1)) = 0 := by
    simp only [← hc, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, Fund.poly_smul, pair_apply]
    exact congrArg _ Finset.sum_comm_cycle.symm
  have h0 := deformation eff irred (fun n i => by exact sub_eq_of_eq_add' (congrFun₂ (hY n.2) i n.1))
    ((S.span.add_mem_iff_right (S.mem_span.2 ⟨.of fun i j => c (none, i, j), rfl⟩)).1 (Set.mem_of_eq_of_mem e S.span.zero_mem))
  rw [h0, map_zero, add_zero] at e
  rintro ⟨_ | t, i, j⟩
  exacts [congrFun₂ (irred (.of fun i j => c (none, i, j)) e) i j, congrFun₂ h0 (j, t) i]

theorem Jets.nabla_iterate (S : Sys K ι) (h : Matrix ι ι K[X]) (k : ℕ) (i : ι) : (nabla S.q S.A)^[k] h i = (step S)^[k] (h i) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => exact ih _

theorem le_wronskians [Nonempty ι] (S : Sys K ι) {d : ℕ} (D : Fin d → Derivation κ K K) (hq : ∀ i k, D i (S.q.coeff k) = 0)
    (h : LinearIndependent K[X] fun x : Option (Fin d) × ι × ι => x.1.elim S.fund (fun i => S.fund.map (termwise (D i))) x.2.1 x.2.2) :
    ∃ C, ∀ N, N ^ d ≤ (wronskians S.q S.A (d * N) (C * N)).finrank κ := by
  have comm (t) : Function.Commute (Jets.lift (D t)) (theta S.q) := fun y => by
    have h1 : Jets.lift (D t) S.q = 0 := by ext; simp [hq]
    have h2 : Jets.lift (D t) (PowerSeries.derivative y) = PowerSeries.derivative (Jets.lift (D t) y) := by
      ext
      simp [PowerSeries.coeff_derivative, mul_comm]
    simp [theta_apply, h1, h2]
  obtain ⟨C, hC⟩ := independent_jets S.unit.ne_zero (by
    rintro ⟨_ | t, i, j⟩
    · refine Set.mem_of_eq_of_mem (Sys.solves_iff.1 S.solves_fund i j) (Submodule.sum_mem _ fun k _ => ?_)
      rw [← Fund.poly_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(none, k, j), rfl⟩)
    · change theta S.q (Jets.lift (D t) (S.fund i j)) ∈ _
      rw [← comm, theta_apply, Sys.solves_iff.1 S.solves_fund, map_sum]
      refine sum_mem fun k _ => ?_
      have : Jets.lift (D t) (S.A i k) = (PowerSeries.trunc S.deg (Jets.lift (D t) (S.A i k)) : K⟦X⟧) := by
        ext n
        rw [coeff_coe, PowerSeries.coeff_trunc, left_eq_ite_iff]
        exact fun hn => by simp [coeff_eq_zero_of_natDegree_lt ((S.natDegree_A_lt i k).trans_le (not_lt.1 hn))]
      rw [Derivation.leibniz, this, smul_eq_mul, smul_eq_mul, mul_comm (S.fund k j), ← Fund.poly_smul, ← Fund.poly_smul]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(some t, k, j), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(none, k, j), rfl⟩))) h
  refine ⟨C * d, fun N => le_minors D (v := fun (b : Fin (d * N) × ι × ι) (o : Fin (C * d * N)) =>
    ((nabla S.q S.A)^[o] (.single b.2.1 b.2.2 (X ^ (b.1 : ℕ)))).trace.coeff 0) ?_ (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ Fintype.card_pos)⟩
  have entry (o a b) (j : ℕ) : ((nabla S.q S.A)^[o] (.single a b (X ^ j))).trace.coeff 0 =
      PowerSeries.constantCoeff ((theta S.q)^[o] (PowerSeries.X ^ j * S.fund b a)) := by
    simp only [Matrix.trace, Matrix.diag, finsetSum_coeff, nabla_iterate, ← constantCoeff_iterate_row]
    rw [Fintype.sum_eq_single a fun i hi => by simp [hi.symm], Fintype.sum_eq_single b fun i hi => by simp [hi.symm]]
    simp
  have hX (t) : Jets.lift (D t) PowerSeries.X = 0 := by ext; simp [PowerSeries.coeff_X, apply_ite (D t)]
  convert (hC (d * N) (C * d * N) (mul_assoc ..).ge).comp (fun x : Option (Fin d) × Fin (d * N) × ι × ι => ((x.1, x.2.2.2, x.2.2.1), x.2.1))
    (Function.LeftInverse.injective (g := fun x => (x.1.1, x.2, x.1.2.2, x.1.2.1)) fun _ => rfl) using 1
  funext ⟨t, j, a, b⟩ o
  simp only [entry]
  rcases t with _ | t
  · rfl
  · change D t _ = PowerSeries.constantCoeff ((theta S.q)^[o] (PowerSeries.X ^ (j : ℕ) * Jets.lift (D t) (S.fund b a)))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_lift, (comm t).iterate_right]
    simp [hX]

end PCurvatureTheory.Zero
