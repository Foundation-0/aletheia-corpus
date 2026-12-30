import AbcConjecture.NumberFields.Effective.Scale.Shape
import AbcConjecture.NumberFields.Effective.Certificate.Defs
import AbcConjecture.NumberFields.IntegralCoordinates.Defs
import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds
import AbcConjecture.NumberFields.FieldSide.Statements

namespace AbcNumberFields.Tower
open E UniformInequality

def templateSize (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def localBound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (templateSize a k) + 1) * templateSize a k

def homogBound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def calcBound : ℕ → ℕ → ℕ := homogBound (localBound Scale.machineF)

def shape (d t : ℕ) : ℕ := max ((17 + 3 * rN d t ^ 2) * d) (Cert.mOf (lN Cert.s0 d t) + 1)

def size (d t : ℕ) : ℕ := integralCoordDegreeBound (kOf Cert.s0 Cert.mOf Cert.kapOf d t)

def fieldBound (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  aN F.fieldStageConst d t (B (shape d t) (size d t)) ((B (shape d t) (size d t) + 1) * size d t)

def fieldConstant (d t : ℕ) : ℕ := fieldBound calcBound d t

end AbcNumberFields.Tower
