/- Reading edition
Defines explicit error constants, tolerances, Gaussian scale parameters, and a natural
comparison bound with its specialization at b = k² and n = k.
-/

import P.CoordinateModels.G.GaussianScalingForOrthogonalRegions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds

def hPairRel (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def baseErrorConstant (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def growthBound5 (b : ℕ) : ℝ := hPairRel b * b
def growthTimesEightB (b : ℕ) : ℝ := hPairRel b * (8 * b)
def eightBTimesGrowth (b : ℕ) : ℝ := 8 * b * hPairRel b
def weightedGrowthError (b : ℕ) (C₀ : ℝ) : ℝ := eightBTimesGrowth b + |C₀| * (2 + eightBTimesGrowth b)
def offsetError (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (growthBound5 b + (1 + growthBound5 b) * |C₀| + 10 * b)
def growthError (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (growthTimesEightB b + 2 * |C₀| + 10 * b) + 2
def combinedError (b : ℕ) (C₀ : ℝ) : ℝ := offsetError b C₀ + growthError b C₀ + 2
def expandedGrowthError (b : ℕ) (C₀ : ℝ) : ℝ := combinedError b C₀ + 20 * b + eightBTimesGrowth b + weightedGrowthError b C₀ + 4 * |C₀|
def expandedOffsetError (b : ℕ) (C₀ : ℝ) : ℝ := combinedError b C₀ + 20 * b + offsetError b C₀ + weightedGrowthError b C₀
def errorConstant (b : ℕ) : ℝ :=
  6 * max (max (max (expandedGrowthError b (baseErrorConstant b)) (expandedOffsetError b (baseErrorConstant b)))
      (combinedError b (baseErrorConstant b))) (offsetError b (baseErrorConstant b))

def comparisonTolerance (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (errorConstant b * k + 1)))

def comparisonHeight (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def comparisonStep (b n : ℕ) (ε : ℝ) : ℝ := ε / comparisonHeight b n ε
def gaussianMassFactor (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(comparisonHeight b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * comparisonStep b n ε) ^ b
def comparisonRadius (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * comparisonStep b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (gaussianMassFactor b n ε * (ε * comparisonStep b n ε) ^ b))))
def volumeLowerBound (b n : ℕ) (ε : ℝ) : ℝ := gaussianMassFactor b n ε * (comparisonStep b n ε / b) ^ b
def scaleThreshold (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * comparisonStep b n ε)))
def radiusThreshold (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|comparisonRadius b n ε + ε * (ε / comparisonHeight b n ε)| + 2)

def importedComparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def importedComparisonConstantDiagonal (k : ℕ) : ℕ := importedComparisonConstant (k ^ 2) k k

end ArithmeticCore.E.UniformDimensionBounds
