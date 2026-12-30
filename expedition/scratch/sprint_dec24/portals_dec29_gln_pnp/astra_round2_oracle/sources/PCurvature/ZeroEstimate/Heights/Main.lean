import PCurvature.ZeroEstimate.Heights.WronskianDegrees

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι]

open Heights in
theorem Equation.wronskians_le [CharZero κ] {q : κ[X]} {A G : Matrix ι ι K[X]} {n : ℕ} (h : Equation q A G n) (hG : G.det ≠ 0) :
    ∃ C, ∀ N W, (wronskians (q.map (algebraMap κ K)) A N W).finrank κ ≤ C * (N * W + 1) ^ (n - 1) := by
  obtain ⟨δ, hq, hA⟩ := ((eventually_ge_atTop (q.map (algebraMap κ K)).natDegree).and <|
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_ge_atTop (A a b).natDegree).exists
  obtain ⟨M, hM⟩ := key ι δ
  obtain ⟨m, D, hD, h⟩ := h
  have growth (F : IntermediateField κ K) := exists_growth (F := F) (a := entries δ A) (n := n)
  choose! C hC using growth
  obtain ⟨C', hC'⟩ := Finite.exists_le fun I => C (.adjoin κ ((entries δ A · ^ M) '' I))
  refine ⟨C' * (Fintype.card (ι × ι) + 1) ^ (n - 1), fun N W => ?_⟩
  have := FiniteDimensional.span_of_finite κ (A := wronskians (q.map (algebraMap κ K)) A N W) (Set.finite_range _)
  obtain ⟨w, ho, -, hw⟩ := Submodule.exists_fun_fin_finrank_span_eq κ (wronskians (q.map (algebraMap κ K)) A N W)
  choose o ho using ho
  obtain rfl := funext ho
  refine le_of_forall_lt fun j hj => hj.trans_le ?_
  obtain ⟨I, hw, H⟩ := Heights.exists_maximal (entries δ A · ^ M) hw ⟨j, hj⟩
  specialize hC' I
  generalize IntermediateField.adjoin κ ((entries δ A · ^ M) '' I) = F at hw H hC'
  choose c hc H using H
  have eq : (q.map (algebraMap κ F)).map (algebraMap F K) = q.map (algebraMap κ K) := Polynomial.map_map ..
  have eD (β) : ((D β).map (algebraMap κ F)).map (algebraMap F K) = (D β).map (algebraMap κ K) := MvPolynomial.map_map ..
  have R : Rooted M (o · ·) (algebraMap F K) (q.map (algebraMap κ F)) (fun β => (D β).map (algebraMap κ F)) c A G := by
    refine ⟨eq ▸ hq, hA, hG, ?_, ?_, fun i => ?_, fun i => ?_⟩ <;> simp only [eq, eD]
    · exact (Function.ne_iff.1 hD).imp fun β => (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap κ K).injective)).2
    · exact h
    · exact sum_ne_zero hw (hc i)
    · simpa [combo, eval_finsetSum] using H i
  refine (hC F (hM F K R) _ _ _ hw fun j => eq ▸ wronskian_low (q.map (algebraMap κ F)) hA (o j)).trans ?_
  rw [mul_assoc, ← mul_pow, Fintype.card_prod, Fintype.card_fin]
  gcongr
  nlinarith [Nat.zero_le (N * W)]

end PCurvatureTheory.Zero
