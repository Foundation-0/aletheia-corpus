/- Reading edition
Defines a power of four bound and an iterated quadratic degree bound from fixed offsets,
and verifies that the extended offset equals 54.
-/

import P.Arithmetic.C.ComputableBoundsFromUniformExposurePart2

namespace ArithmeticCore.E.LocalCertificateExistence

def powerFourBound (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def quadraticStep (N : ℕ) : ℕ := (N + 1) * N
def iteratedQuadraticStep (S N : ℕ) : ℕ := quadraticStep^[S] N
def baseOffset : ℕ := 6
def growthScale : ℕ := 22
def growthBound5 : ℕ := baseOffset + 1 + 2 * growthScale
def mul_integer_log_height_zero_le2 : ℕ := growthBound5 + 3
def basePowerFourBound (l : ℕ) : ℕ := powerFourBound baseOffset l
def auxiliaryDegreeBound (l : ℕ) : ℕ := iteratedQuadraticStep (2 * basePowerFourBound l) (2 * (8 * (basePowerFourBound l + 1) ^ 2 * (l + (growthBound5 + 2))))

theorem extendedOffset_eq_fifty_four : mul_integer_log_height_zero_le2 = 54 := rfl

end ArithmeticCore.E.LocalCertificateExistence
