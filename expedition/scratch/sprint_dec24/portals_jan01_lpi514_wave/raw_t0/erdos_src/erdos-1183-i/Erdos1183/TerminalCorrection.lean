import Erdos1183.TerminalCramer
import Mathlib.Tactic.Abel

/-! Bounded integral projection of raw colours. -/

namespace Erdos1183.Terminal

open Finset Matrix
open scoped Classical

variable {S : Finset ℕ} {k s N : ℕ} {c : ℕ → Fin k → ℤ}
variable {J : Finset (Fin k)} {r : Fin k → Quad} {i : Fin k} {q : Quad}
variable {M : Matrix (Fin k) (Fin k) ℤ}

theorem Correction.eval_apply {G : Type*} [AddCommGroup G] (P : Correction S k N)
    (f : ℕ → G) (q : Quad) :
    q.eval (P.apply f) = (P.d : ℤ) • q.eval f -
      ∑ i, (q.eval (fun x => P.coeff x i)) • (P.rel i).eval f := by
  simp only [Quad.eval,Correction.apply,sub_smul,add_smul,smul_sub,smul_add,
    sum_sub_distrib,sum_add_distrib]
  abel

theorem corrected_eval (hz : ∀ i ∉ J, M.cramer (q.eval c) i = 0) (i : Fin k) :
    q.eval (fun x => correctedCoeff M J c x i) = M.det.sign * M.cramer (q.eval c) i := by
  by_cases hi : i ∈ J
  · simp only [Quad.eval,correctedCoeff,hi,ite_true,map_sub,map_add,Pi.sub_apply,Pi.add_apply,
      mul_sub,mul_add]
  · rw [hz i hi]
    simp [Quad.eval,correctedCoeff,hi]

theorem corrected_sum
    (hz : ∀ i ∉ J, (relationMatrix c J r).cramer (q.eval c) i = 0) :
    ∑ i, (relationMatrix c J r).cramer (q.eval c) i • (r i).eval c =
      (relationMatrix c J r).det • q.eval c := by
  rw [← mulVec_cramer]
  funext a
  rw [Finset.sum_apply,mulVec,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [relationMatrix,hi,mul_comm]
  · rw [hz i hi]
    simp

/-- The projection takes a nonempty physical support and k raw
colour coordinates of magnitude at most s to an integral valuation.
The scale and total coefficient variation are bounded together. -/
theorem projection_exists (hs : S.Nonempty) (hc : ∀ x ∈ S, ∀ i, (c x i).natAbs ≤ s) :
    ∃ P : Correction S k (projectionCost k s), Preserves S (P.apply c) := by
  obtain ⟨J,r,hr,hne,hz⟩ := max_relations hs c
  let M := relationMatrix c J r
  let P : Correction S k (projectionCost k s) := {
    d := M.det.natAbs
    rel := r
    coeff := correctedCoeff M J c
    pos := Int.natAbs_pos.mpr hne
    valid := hr
    cost := projection_cost (relation_bound hc hr) hne J hc
  }
  refine ⟨P,?_⟩
  intro q hq
  have h : ∀ i ∉ J, M.cramer (q.eval c) i = 0 := fun i hi => hz i hi q hq
  rw [P.eval_apply]
  change (M.det.natAbs : ℤ) • q.eval c -
    (∑ i, q.eval (fun x => correctedCoeff M J c x i) • (r i).eval c) = 0
  simp_rw [corrected_eval h,mul_smul]
  rw [← smul_sum,corrected_sum h,← mul_smul,Int.sign_mul_self_eq_natAbs,sub_self]

end Erdos1183.Terminal
