import Mathlib

namespace AbcNumberFields.E.Bounds

def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ tower m n

end AbcNumberFields.E.Bounds
