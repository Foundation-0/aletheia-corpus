import AbcConjecture.Foundations.WittJets.LengthDimension.CornerNormalLaw

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence

def cV (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def c0 (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def cA (b : ℕ) : ℝ := cV b * b
def cLo (b : ℕ) : ℝ := cV b * (8 * b)
def layerCountConst (b : ℕ) : ℝ := 8 * b * cV b
def cCnt (b : ℕ) (C₀ : ℝ) : ℝ := layerCountConst b + |C₀| * (2 + layerCountConst b)
def cTot (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (cA b + (1 + cA b) * |C₀| + 10 * b)
def cokernelConst (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (cLo b + 2 * |C₀| + 10 * b) + 2
def cCirc (b : ℕ) (C₀ : ℝ) : ℝ := cTot b C₀ + cokernelConst b C₀ + 2
def letterTConst (b : ℕ) (C₀ : ℝ) : ℝ := cCirc b C₀ + 20 * b + layerCountConst b + cCnt b C₀ + 4 * |C₀|
def letterCConst (b : ℕ) (C₀ : ℝ) : ℝ := cCirc b C₀ + 20 * b + cTot b C₀ + cCnt b C₀
def dictionaryConst (b : ℕ) : ℝ :=
  6 * max (max (max (letterTConst b (c0 b)) (letterCConst b (c0 b))) (cCirc b (c0 b))) (cTot b (c0 b))

def epsOf (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (dictionaryConst b * k + 1)))

def aPar (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def nuPar (b n : ℕ) (ε : ℝ) : ℝ := ε / aPar b n ε
def cLow (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(aPar b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * nuPar b n ε) ^ b
def rhoPar (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * nuPar b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (cLow b n ε * (ε * nuPar b n ε) ^ b))))
def vPar (b n : ℕ) (ε : ℝ) : ℝ := cLow b n ε * (nuPar b n ε / b) ^ b
def sigPar (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * nuPar b n ε)))
def sigLarge (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|rhoPar b n ε + ε * (ε / aPar b n ε)| + 2)

def dictionaryNatBound (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def dictionaryUniformBound (k : ℕ) : ℕ := dictionaryNatBound (k ^ 2) k k

end AbcNumberFields.E.EffectiveCorrespondence
