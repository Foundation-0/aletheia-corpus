import PCurvature.ZeroEstimate.SpectralCurve.PlaneCurve
import PCurvature.ZeroEstimate.SpectralCurve.EigenvalueRelation

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing Spectral
open scoped PowerSeries
variable {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι]

theorem Spectral.integral {q : κ[X]} {A ψ : Matrix ι ι K[X]} {p : ℕ} (hp : 0 < p)
    (hψ : ∀ k, ψ ^ k - (nabla (q.map (algebraMap κ K)) A)^[p * k] 1 ∈ lower q A 1 (p * k))
    (O : Subalgebra κ K) (hO : ∀ j k, (ψ.charpoly.coeff j).coeff k ∈ O) : Integral O (q.map (algebraMap κ K)) A := by
  let r := ψ.charpoly.natDegree
  have mem (f : K[X]) : f ∈ liftsRing O.val.toRingHom ↔ ∀ k, f.coeff k ∈ O := by simp [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  let N := Submodule.span (liftsRing O.val.toRingHom) (Set.range fun i : Fin (p * r) => (nabla (q.map (algebraMap κ K)) A)^[i] 1)
  have le {h k} (hh : h ∈ lower q A 1 k) (hk : k ≤ p * r) : h ∈ N := lower_le (.id _) N.toAddSubgroup hh fun f i hi =>
    N.smul_mem ⟨_, (mem (f.map (algebraMap κ K))).2 (by simp)⟩ (Submodule.subset_span ⟨⟨i, hi.trans_le hk⟩, rfl⟩)
  have top : ψ ^ r ∈ N := by
    have := ψ.aeval_self_charpoly
    rw [aeval_eq_sum_range, Finset.sum_range_succ, ψ.charpoly_monic.coeff_natDegree, one_smul] at this
    exact eq_neg_of_add_eq_zero_right this ▸ neg_mem (sum_mem fun j hj =>
      N.smul_mem ⟨_, (mem _).2 (hO j)⟩ (le (mem_lower_succ (hψ j)) (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hp)))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (N.sub_mem top (le (hψ r) le_rfl))
  exact ⟨p * r, (c ·), fun i => (mem _).1 (c i).2, (hc.trans (sub_sub_cancel _ _)).symm⟩

theorem Equation.exists_integral {q : κ[X]} {A G : Matrix ι ι K[X]} {n : ℕ} (h : Equation q A G n) (hG : G.det ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP κ p] [Infinite κ] [IsAlgClosed K] :
    ∃ s : Finset K, s.card < n ∧ Integral {x : K | IsAlgebraic (Algebra.adjoin κ (s : Set K)) x} (q.map (algebraMap κ K)) A := by
  have hp : p.Prime := Fact.out
  obtain ⟨ψ, hψ⟩ := exists_powers q A hp (by rw [← map_natCast (algebraMap κ K), CharP.cast_eq_zero, map_zero])
  obtain ⟨Q, hQ, rel⟩ := exists_relation (dependent h fun k => mem_lower_succ (hψ G k))
  obtain ⟨s, hs, alg⟩ := exists_parameters ψ.charpoly_monic ((finite_setOfPred_isRoot hG).preimage (algebraMap κ K).injective.injOn).infinite_compl hQ rel
  exact ⟨s, hs, integral hp.pos (by simpa using hψ 1) ((Subalgebra.algebraicClosure (Algebra.adjoin κ (s : Set K)) K).restrictScalars κ) alg⟩

end PCurvatureTheory.Zero
