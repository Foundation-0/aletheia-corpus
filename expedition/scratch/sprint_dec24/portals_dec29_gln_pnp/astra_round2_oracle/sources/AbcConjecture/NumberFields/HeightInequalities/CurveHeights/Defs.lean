import AbcConjecture.NumberFields.AllDegrees.CurveHeights

namespace AbcNumberFields.Extra.CurveHeights

def resultantConst (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def matrixSize (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def curveModelConst (a N : ℕ) : ℕ := 16 * (resultantConst a N + 1) * (a * N + N + 2) ^ 4

def curvePointConst (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def irreducibleConst (a N : ℕ) : ℕ := 2 * matrixSize a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + matrixSize a N + 3)

def divisorConst (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (resultantConst a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def positionConst (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * resultantConst a N * (N + 1))

def curveDataConst (a N : ℕ) : ℕ := irreducibleConst a N + divisorConst a N

def curveConst (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  DegreeFree.curveBound curveModelConst curvePointConst curveDataConst positionConst B a N

def allDegreesConst (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * curveConst B a N * (curveConst B a N).factorial

def planeConst (B : ℕ → ℕ) (δ : ℕ) : ℕ := DegreeFree.planeBound (curveConst B) δ

end AbcNumberFields.Extra.CurveHeights
