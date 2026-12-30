module

public import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity
public import AbcConjecture.Foundations.HarderNarasimhan.GradedSubbundleFiber

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

abbrev Mon (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def ternarySymPowerMatrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (Mon n) (Mon n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def lineCond (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (Mon n) :=
  (directSumSub fun m : Mon n => z.step (R - m.1 0)).map (ternarySymPowerMatrix g n)
def firstBinomialMoment (x : M.F) (c : ℝ) : ℝ := c * M.mass - x.mean
def secondBinomialMoment (x : M.F) (c : ℝ) : ℝ := (nrm x ^ 2 - (2 * c - 1) * x.mean + c * (c - 1) * M.mass) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def lineMat (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def allRationalNodes (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (rat p)
def onRat (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (rat p) v)
variable {p}
def pencilLabelsAtDirection (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  onRat p fun t => t.elim z₀ (z j)
def pencilLabelsAtAffinePoint (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  onRat p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure Plane (M : FiniteLengthSystem.{0} K) where
  c : Cells M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, IsIntegerLabel (z j a) c.R
namespace Plane
variable (P : Plane p M)
def E (n : ℕ) : M.Sub (Mon n) := lineCond 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, lineCond (lineMat p j a) (P.z j a) P.c.R n
variable [Infinite K]
def hStar (j : OnePoint (ZMod p)) : M.F := hFin (allRationalNodes p K) (pencilLabelsAtDirection P.c.z P.z j) P.c.R OnePoint.infty
def hOff (a b : ZMod p) : M.F := hFin (allRationalNodes p K) (pencilLabelsAtAffinePoint P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (ofNodes (allRationalNodes p K) (pencilLabelsAtDirection P.c.z P.z j) P.c.R).hn.curveGradedFiber
  (nodeMat OnePoint.infty) (by rw [det_nodeMat]; exact one_ne_zero) P.c
def Theta : M.F := hFin (allRationalNodes p K) (onRat p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end Plane
end AbcFoundations.JetTheory
