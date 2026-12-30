import AbcConjecture.NumberFields.CurveHeightBound.WittAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial AbcFoundations.WittJets.WittPolynomials

def xyz : Fin 3 → Fin 5 := ![0, 1, 2]

def depthTwoCoord (l : Fin 5) (j : Fin 2) : Var depthTwo := ⟨(l, (j : ℕ)), j.isLt⟩

def depthTwoEmbedding (K : Type) [CommRing K] : B3 K →ₐ[K] O K depthTwo := MvPolynomial.rename fun v => depthTwoCoord (xyz v.1) v.2

def firstTwoWittCoords {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (xyz v.1)).coeff v.2

def universalPointRelations (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (O K depthTwo) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (uni p depthTwo K) (rho G m0 q)

def wG (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    B3 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 G)).coeff i

def WittEmbed : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    IsMonicWeightedForm a N G →
    (toRel3 G).IsWeightedHomogeneous (w3 a) (a * N) ∧
    MvPolynomial.map wittReduction (toRel3 G) = toRel3 (G.map (MvPolynomial.map wittReduction)) ∧
    (∀ i < 2, depthTwoEmbedding K (wG p K G i) = (universalPointRelations p K G m0 0).coeff i) ∧
    (universalPointRelations p K G m0 1).coeff 0 = MvPolynomial.C (wittReduction m0) -
      (MvPolynomial.X (depthTwoCoord 3 0) * MvPolynomial.X (depthTwoCoord 0 0) + MvPolynomial.X (depthTwoCoord 4 0) * MvPolynomial.X (depthTwoCoord 2 0)) ∧
    (∀ P : B3 K, ev K depthTwo ζ (depthTwoEmbedding K P) = MvPolynomial.eval (firstTwoWittCoords ζ) P) ∧
    (MvPolynomial.eval ζ (rho G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (firstTwoWittCoords ζ) (wG p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : B3 K), P.IsWeightedHomogeneous (w6 a p) e →
      depthTwoEmbedding K P ∈ weightedDegreeLE p depthTwo K (wt a) ((e : ℝ) / p) ∧ depthTwoEmbedding K P ∈ weightedDegreeLE p depthTwo K 1 ((e : ℝ) / p)) ∧
    bar p depthTwo K (MvPolynomial.X 0) = depthTwoEmbedding K (MvPolynomial.X (0, 0)) ^ p

def LevelZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (Gw : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N Gw C0 → (toRel3 Gw).IsWeightedHomogeneous (w3 a) (a * N) →
    Aff p a N (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) b (dehomogeniseTernary C0)
      (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))) →
    (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))).IsHomogeneous
      (a * N * (N - 1)) →
    nablaY p K (wG p K Gw 1) = -(lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction))) ^ (p - 1) *
      nablaY p K (lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction))))) ∧
    (nablaY p K (lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction))))).IsWeightedHomogeneous (w6 a p) (a * (N - 1)) ∧
    (lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction)))).IsWeightedHomogeneous (w6 a p) (a * N) ∧
    (wG p K Gw 1).IsWeightedHomogeneous (w6 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))) ≠ 0 →
      at2 (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (nablaY p K (lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction))))) ≠ 0)

def ProjectorStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (w0 w1 Q : B3 K) (Δ : MvPolynomial (Fin 2) K), Projector → ProjectorWeight → HomogeneousCofactors → 1 ≤ a → 1 ≤ N →
    nablaY p K w0 ≠ 0 → nablaY p K w1 = -(w0 ^ (p - 1) * nablaY p K w0) →
    (nablaY p K w0).IsWeightedHomogeneous (w6 a p) (a * (N - 1)) → w0.IsWeightedHomogeneous (w6 a p) (a * N) →
    w1.IsWeightedHomogeneous (w6 a p) (p * (a * N)) → Q.IsWeightedHomogeneous (w6 a p) (WeightDegree p a N) →
    Δ.IsHomogeneous δ →
    lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (WeightDegree p a N + k1 p N), w0, w1} →
    ∃ P A E0 E1 : B3 K, P.IsWeightedHomogeneous (w6 a p) (p * n0 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w0 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (nablaY p K w0) ^ (2 * p) * MvPolynomial.eval ξ Q ^ TT a N) ∧
      lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * TT a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (n0 a N + 1)) + E0 * w0 ^ p + E1 * w1 ∧
      A.IsWeightedHomogeneous (w6 a p) (p * (TT a N * δ + n0 a N) - p * (n0 a N + 1)) ∧
      E0.IsWeightedHomogeneous (w6 a p) (p * (TT a N * δ + n0 a N) - p * (a * N)) ∧
      E1.IsWeightedHomogeneous (w6 a p) (p * (TT a N * δ + n0 a N) - p * (a * N))

def FormsStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (O K depthTwo)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A E0 E1 : O K depthTwo)
    (δ T n c k : ℕ), CoprimeForms → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (depthTwoCoord 3 0) * MvPolynomial.X (depthTwoCoord 0 0) + MvPolynomial.X (depthTwoCoord 4 0) * MvPolynomial.X (depthTwoCoord 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ weightedDegreeLE p depthTwo K 1 n → A ∈ weightedDegreeLE p depthTwo K 1 c → E0 ∈ weightedDegreeLE p depthTwo K 1 c → E1 ∈ weightedDegreeLE p depthTwo K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (depthTwoCoord 0 0), MvPolynomial.X (depthTwoCoord 2 0)] Δ ^ (p * T) * P =
      A * bar p depthTwo K (MvPolynomial.X 0) ^ (n + 1) + E0 * (r 0).coeff 0 ^ p + E1 * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {bar p depthTwo K (MvPolynomial.X 0) ^ (n + 1)} ⊔ null₀ p K 2 k r) * weightedDegreeLE p depthTwo K 1 k

end AbcNumberFields.D
