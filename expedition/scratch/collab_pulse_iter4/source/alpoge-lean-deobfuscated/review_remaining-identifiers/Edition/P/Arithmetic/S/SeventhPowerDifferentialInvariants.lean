/- Reading edition
Defines differential minors, normalized valuation expressions and six polynomial
coefficient rows used to formulate an adjugate bound for four coordinates whose seventh
powers sum to zero.
-/

import P.Arithmetic.V.ValuationComplexesAndApproximateDerivations

noncomputable section
namespace ArithmeticCore.ValuationComplexes
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure NondegenerateSolution (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  exists_nondegenerate_index : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def derivativeBracket (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def deletedRowDerivativeMinor (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def sumLastTwoSeventhPowers (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def normalizedPairSymbol (δ : F → F) (a : Fin 4 → F) : F :=
  sumLastTwoSeventhPowers a * symbol D δ (sumLastTwoSeventhPowers a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def exceptionalProjectionPolynomial (a : Fin 4 → F) : F := derivativeBracket D a 2 3 ^ 5 *
    (derivativeBracket D a 1 2 ^ 7 + derivativeBracket D a 1 3 ^ 7) / a 1 ^ 24
def permutePairing (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def swapPairs3 (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def maxCoordValuation : Γ := Finset.univ.sup fun i => w (a i)
def normalizedBracketSup : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) / maxCoordValuation w a ^ 2
def normalizedBracketPairMax : Γ := max (w (derivativeBracket D a 0 1)) (w (derivativeBracket D a 2 3)) / maxCoordValuation w a ^ 2
def pairMaxRatio : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / maxCoordValuation w a
def normalizedDerivativeMinorSup : Γ := (Finset.univ.sup fun k => w (deletedRowDerivativeMinor D a (δ ∘ a) k)) / maxCoordValuation w a ^ 3
def symbolOrMinorSize : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (normalizedPairSymbol D δ a) * maxCoordValuation w a ^ 3
  else w (deletedRowDerivativeMinor D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < maxCoordValuation w a then 2 else 0)) / maxCoordValuation w a ^ 3
def localValuationBound : Γ := max (max ((normalizedBracketSup D w a * normalizedBracketPairMax D w a) ^ 12)
    ((w (sumLastTwoSeventhPowers a) / maxCoordValuation w a ^ 7 * normalizedBracketSup D w a ^ 2) ^ 12 / pairMaxRatio w a ^ 59))
  (max (pairMaxRatio w a ^ 11 * normalizedBracketSup D w a ^ 10 * symbolOrMinorSize D w δ a ^ 14) (pairMaxRatio w a * symbolOrMinorSize D w δ a ^ 24))
def pairingGrowth : Γ :=
  if h : ∃ i, normalizedBracketPairMax D w (permutePairing i a) < normalizedBracketSup D w a then localValuationBound D w δ (permutePairing h.choose a)
  else max (normalizedBracketSup D w a) (normalizedDerivativeMinorSup D w δ a) ^ 24
def normalizedBracketRatio : Γ := ((∏ i, normalizedBracketPairMax D w (permutePairing i a)) / normalizedBracketSup D w a) ^ 12

def base_proof : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = derivativeBracket D a i j}
def comparisonList : List F := List.ofFn a ++ List.ofFn (deletedRowDerivativeMinor D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (derivativeBracket D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [sumLastTwoSeventhPowers (permutePairing i a), normalizedPairSymbol D δ (permutePairing i a),
        exceptionalProjectionPolynomial D (permutePairing i a), exceptionalProjectionPolynomial D (swapPairs3
        (permutePairing i a))]
def pairing_radical_bound : Set F := boundedLaurentProducts 400 (comparisonList D δ a)

def signatureCoefficientRows {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := signatureCoefficientRows (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  deletedRowDerivativeMinor D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def frameMatrix {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def HasStrictAdjugateBound : Prop := ∀ k, w (a k) = maxCoordValuation w a → ∀ i j,
  w ((frameMatrix (sig D δ a k)).adjugate i j) < (normalizedBracketSup D w a * maxCoordValuation w a) ^ 2

end ArithmeticCore.ValuationComplexes
