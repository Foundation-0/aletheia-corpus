/- Reading edition
Defines total degree bounds, homogeneous evaluation, recursive polynomial constructions,
and plane charts with separating coordinates, good reduction conditions, and a scaled
derivative.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def TotalDegreeLE (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def homogeneousEval4 [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def NonzeroNatCastsThrough (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def evalLinearForm {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def homogeneousEvalSpace (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def derivativeResultant2 (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def criticalValueCharPoly [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def iteratedCriticalPolynomial [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (iteratedCriticalPolynomial r (criticalValueCharPoly r B)).comp B

def iteratedCriticalValues [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((iteratedCriticalPolynomial r (criticalValueCharPoly r B)).eval 0) (iteratedCriticalValues r (criticalValueCharPoly r B))

def padMonic {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section CurveCells

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def AttainsDivisorBound (A : Divisor3 k L) (s : L) (P : Place2 k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure IsPlaneModel (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  heightBound22 : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def IsRegularChartAt (x y : L) (G : k[X][Y]) (P : Place2 k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def chartX (s : Fin 3 → L) : L := s 1 / s 0

def chartY (s : Fin 3 → L) : L := s 2 / s 0

structure BasePointFreeGeneratingTriple (A : Divisor3 k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ riemannRochSpace A
  free : ∀ P, AttainsDivisorBound A (s 0) P ∨ AttainsDivisorBound A (s 1) P
  transcendental : Transcendental k (chartX s)
  heightBound22 : adjoin k {chartX s, chartY s} = ⊤

structure IsSeparatingPlaneChart (A : Divisor3 k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends BasePointFreeGeneratingTriple A s where
  isPlaneModel : IsPlaneModel (chartX s) (chartY s) G
  isDeg : TotalDegreeLE G.natDegree G
  is_separating_parameter2 : IsSeparatingElement k (chartX s)

def scaledPlaneDerivative (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (chartX s) (chartY s) (derivative G)

def evalLinearTriple {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => evalLinearForm e (la i)

end CurveCells

end ArithmeticCore.FrobeniusProjectiveFiltration
