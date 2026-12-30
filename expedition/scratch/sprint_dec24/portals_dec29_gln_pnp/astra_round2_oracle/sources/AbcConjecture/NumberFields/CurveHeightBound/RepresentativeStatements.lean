import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

def at2 {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def WeightDegree (p a N : ℕ) : ℕ := p * (a * N + 2)

def CharpolyWeight : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  HasWeightedDegreeLE a (a * N : ℕ) G → HasWeightedDegreeLE a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def RankBound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), Aff p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (dt G ^ p)))))

def SmallRep : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), Aff p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs qt R R' : K[X][X], Rep p G b c Δ q qs qt R R' ∧ HasSmallNorm p a N ((k1 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def PointRep : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), Aff p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, at2 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs qt R R' : K[X][X], Rep p G b c Δ q qs qt R R' ∧ HasSmallNorm p a N (k1 p N : ℤ) R R' ∧
      at2 R t0 s0 + at2 R' t0 s0 * t1 ≠ 0

def RepWeights : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), Aff p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs qt R R' : K[X][X], Rep p G b c Δ q qs qt R R' → HasSmallNorm p a N 0 R R' →
    ∃ q' qs' qt' : K[X][X], Rep p G b c Δ q' qs' qt' R R' ∧ HasWeightedDegreeLE a (WeightDegree p a N : ℕ) q' ∧
      HasWeightedDegreeLE a ((WeightDegree p a N : ℤ) - (a + 1) * p) qs' ∧ HasWeightedDegreeLE a ((WeightDegree p a N : ℤ) - 2 * p) qt'

end AbcNumberFields.D
