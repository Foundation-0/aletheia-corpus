import AbcConjecture.NumberFields.CurveHeightBound.RepresentativeStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

abbrev B3 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def u3 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (B3 K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def lv0 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] B3 K := MvPolynomial.rename fun j => (j, 0)
def w3 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def w6 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * w3 a v.1
def toRel3 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def dehomogeniseForm (Δ : BinaryFormRing K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def dehomogenise₂ (G : (BinaryFormRing K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def dehomogeniseTernary (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def homE (a e : ℕ) (u : K[X][X]) : B3 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : B3 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def T1 (p : ℕ) : B3 K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def S1p (p a : ℕ) : B3 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : B3 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def HomogenisedSum (p a N : ℕ) (q qs qt : K[X][X]) : B3 K :=
  homE a (WeightDegree p a N) q + homE a (WeightDegree p a N - (a + 1) * p) qs * S1p p a + homE a (WeightDegree p a N - 2 * p) qt * T1 p
end

def pj {B : Type} [CommRing B] (nab : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => nab u
  | j + 2 => g * nab (pj nab g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (nab g * pj nab g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (nab : Derivation K B B) (g w0 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-w0) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * pj nab g u j
def nablaY (p : ℕ) (K : Type) [CommRing K] : Derivation K (B3 K) (B3 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (B3 K) (B3 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : B3 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (B3 K) (B3 K))

def WittCarry : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (w3 a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w3 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) f).coeff 0 = lv0 K (MvPolynomial.map wittReduction f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) f).coeff 1 =
      ∑ j, lv0 K (MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p) * MvPolynomial.X (j, 1) + lv0 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittReduction f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittReduction f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (Gw : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : IsMonicWeightedForm a N Gw
  data : ∃ (α β : K) (lam : BinaryFormRing K), IrreducibleCurveData a N (Gw.map (MvPolynomial.map wittReduction)) α β lam
  d01 : MvPolynomial.eval ![0, 1] (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (w3 a) (p * (a * N))
  w1 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1 =
      ∑ j, lv0 K (MvPolynomial.pderiv j (MvPolynomial.map wittReduction (toRel3 Gw)) ^ p) * MvPolynomial.X (j, 1) + lv0 K C0
  dC : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittReduction (toRel3 Gw)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittReduction (toRel3 Gw) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittReduction (toRel3 Gw))

def AffineDataAt : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (Gw : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N Gw C0 →
  ∃ b : K[X][X], Aff p a N (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) b (dehomogeniseTernary C0)
    (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))))

def HomogeneousRep : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (Gw : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N Gw C0 → 12 * a * N ^ 2 < p →
  Aff p a N (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) b (dehomogeniseTernary C0)
    (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))) →
  ∀ q qs qt R R' : K[X][X],
    Rep p (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) b (dehomogeniseTernary C0)
      (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))) q qs qt R R' →
    HasSmallNorm p a N (k1 p N : ℤ) R R' → HasWeightedDegreeLE a (WeightDegree p a N : ℕ) q → HasWeightedDegreeLE a ((WeightDegree p a N : ℤ) - (a + 1) * p) qs →
    HasWeightedDegreeLE a ((WeightDegree p a N : ℤ) - 2 * p) qt →
    (HomogenisedSum p a N q qs qt).IsWeightedHomogeneous (w6 a p) (WeightDegree p a N) ∧
    lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))) ^ p * HomogenisedSum p a N q qs qt ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (WeightDegree p a N + k1 p N), lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (lv0 K (toRel3 (Gw.map (MvPolynomial.map wittReduction)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))) ≠ 0 →
      at2 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        at2 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (T1 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (HomogenisedSum p a N q qs qt) ≠ 0

def Projector : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (nab : Derivation K B B) (g w0 w1 : B), g ≠ 0 → nab w0 = g → nab w1 = -(w0 ^ (p - 1) * g) →
  (∀ c u : B, nab c = 0 → proj p nab g w0 (c * u) = c * proj p nab g w0 u) ∧
  (∀ u v : B, proj p nab g w0 (u + v) = proj p nab g w0 u + proj p nab g w0 v) ∧
  (∀ u : B, proj p nab g w0 u - g ^ (2 * p) * u ∈ Ideal.span {w0}) ∧
  (∀ E : B, proj p nab g w0 (w0 * E) ∈ Ideal.span {w0 ^ p, w1} ∧ proj p nab g w0 (w1 * E) ∈ Ideal.span {w0 ^ p, w1})

def ProjectorWeight : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g w0 u : B3 K),
  g.IsWeightedHomogeneous (fun v => (w6 a p v : ℤ)) eg → w0.IsWeightedHomogeneous (fun v => (w6 a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (w6 a p v : ℤ)) e →
  (proj p (nablaY p K) g w0 u).IsWeightedHomogeneous (fun v => (w6 a p v : ℤ)) (e + 2 * p * eg)

def HomogeneousCofactors : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def CoprimeForms : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def JetAlgebraOfLaws : Prop := WeightLaws → CharpolyWeight → RankBound → SmallRep → RepDerivation → NoTangentSolution → PointRep → RepWeights → WittCarry → AffineDataAt → HomogeneousRep → Projector → ProjectorWeight → HomogeneousCofactors → CoprimeForms → AlgOne

theorem algOne_of (h0 : WeightLaws) (h0' : CharpolyWeight) (h1 : RankBound) (h2 : SmallRep) (h3 : RepDerivation) (h4 : NoTangentSolution) (h5 : PointRep) (h6 : RepWeights) (h7 : WittCarry)
    (h8 : AffineDataAt) (h9 : HomogeneousRep) (h10 : Projector) (h10w : ProjectorWeight) (h11 : HomogeneousCofactors) (h12a : CoprimeForms) (h12 : JetAlgebraOfLaws) : AlgOne :=
  h12 h0 h0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10w h11 h12a

end AbcNumberFields.D
