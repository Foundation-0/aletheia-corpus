import PCurvature.ReductionToIrreducible.RankInduction
import PCurvature.ReductionToIrreducible.AlgebraicBasis
import PCurvature.KatzTheorems.Main
import Mathlib.Analysis.Complex.Polynomial.Basic
import PCurvature.Statement

namespace PCurvatureTheory

def IrreducibleCase : Prop := ∀ (r : ℕ) (S : Sys ℂ (Fin r)), 0 < r → S.Flat → S.Irred → S.Tame → S.Algebraic

theorem IrreducibleCase.algebraic (h : IrreducibleCase) {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {S : Sys K ι}
    (hS : S.Flat) : S.Algebraic := by
  refine Reduce.algebraic_of_irred (fun K ι _ _ _ _ _ _ S hS hi => ?_) hS
  have f : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  rw [← Sys.flat_map f] at hS
  rw [← Sys.irred_map f] at hi
  rw [← Sys.algebraic_map f]
  generalize S.map f = T at hS hi
  intro i j
  let e := (Fintype.equivFin ι).symm
  have hT : (T.reindex e).Flat := Sys.flat_iff.2 ⟨fun k => ⟨(hS.1 k).1, fun _ _ => (hS.1 k).2 _ _⟩, fun _ _ => by
    rw [T.fund_reindex]; exact (Sys.flat_iff.1 hS).2 _ _⟩
  have := h _ _ (Fintype.card_pos_iff.2 ⟨i⟩) hT (fun g hg => ?_) (hT.tame (IsAlgClosed.splits _)) (e.symm i) (e.symm j)
  · simpa [T.fund_reindex] using this
  · have := hi (g.submatrix e.symm e.symm) (by simpa [T.fund_reindex, ← e.sum_comp] using hg)
    exact Matrix.ext fun a b => by simpa using congrFun₂ this (e a) (e b)

theorem IrreducibleCase.grothendieck (h : IrreducibleCase) : Grothendieck := by
  intro K _ _ r q A hq hp L _ _ b y _ hy
  obtain ⟨a, S, hS, hY⟩ := Reduce.exists_flat hq hp
  refine (algebraicBasis_of_series (A := A.map (Polynomial.map (algebraMap _ K))) a ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero
    (h.algebraic hS) hY).isAlgebraic (algebraMap K L) b ?_ ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ K)).2 hq)
  simpa only [Matrix.map_apply, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using hy

end PCurvatureTheory
