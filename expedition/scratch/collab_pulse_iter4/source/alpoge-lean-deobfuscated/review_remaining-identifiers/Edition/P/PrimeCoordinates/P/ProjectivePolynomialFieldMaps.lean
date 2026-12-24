/- Reading edition
Proves that field embeddings preserve pair degrees, projective vanishing orders and local
scores and commute with target polynomials and projective evaluation.
-/

module

public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FunctionEstimates

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem pair_degree_map (f g : k[X]) : pairDegree (f.map φ) (g.map φ) = pairDegree f g := by
  simp [pairDegree]
theorem targetPolynomial_map (l : OnePoint k) (f g : k[X]) :
    targetPolynomial (l.map φ) (f.map φ) (g.map φ) = (targetPolynomial l f g).map φ := by
  induction l using OnePoint.rec <;> simp [targetPolynomial]
theorem projectiveVanishingOrder_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (b.map φ) D (q.map φ) = projectiveVanishingOrder b D q := by
  induction b using OnePoint.rec <;> simp [projectiveVanishingOrder, ← eq_rootMultiplicity_map φ.injective]
theorem local_pair_score_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    localPairScore a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = localPairScore a b l f g := by
  unfold localPairScore
  rw [targetPolynomial_map, pair_degree_map, projectiveVanishingOrder_map]
  split_ifs <;> simp_all
theorem projective_ratio_map (x y : k) : projectiveRatio (φ x) (φ y) = (projectiveRatio x y).map φ := by
  by_cases x = 0 <;> simp_all [projectiveRatio]
theorem projective_pair_eval_map (f g : k[X]) (s : OnePoint k) :
    projectivePairEval (f.map φ) (g.map φ) (s.map φ) = (projectivePairEval f g s).map φ := by
  induction s using OnePoint.rec <;> simp [projectivePairEval, pair_degree_map, ← projective_ratio_map]
end AuxiliaryTheory.PrimeCoordinates.FunctionEstimates
