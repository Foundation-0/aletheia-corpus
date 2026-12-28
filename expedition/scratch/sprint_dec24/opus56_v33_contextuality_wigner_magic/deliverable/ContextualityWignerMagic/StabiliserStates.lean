import ContextualityWignerMagic.QutritWigner

/-!
# The twelve qutrit stabiliser states

Four mutually unbiased bases and the forward discrete Hudson theorem.
-/

namespace ContextualityWignerMagic
open Eis M3

/-! ## The twelve stabiliser projectors -/

/-- Projector onto the `k`-th vector of basis `m`: for `m = 0,1,2` the vector has entries
`ω^{m x(x-1)/2 + k x}/√3`, and `m = 3` is the computational basis. -/
def stab (m : Fin 4) (k : Fin 3) : M3 := fun x y =>
  if m = 3 then (if x = k ∧ y = k then 1 else 0)
  else ofRat (1 / 3) * (wpow (m.val * (x.val * (x.val - 1) / 2) + k.val * x.val)
    * conj (wpow (m.val * (y.val * (y.val - 1) / 2) + k.val * y.val)))

theorem stab_projector : ∀ (m : Fin 4) (k i j : Fin 3),
    mul (stab m k) (stab m k) i j = stab m k i j ∧ conj (stab m k i j) = stab m k j i := by
  decide +kernel
theorem stab_trace : ∀ (m : Fin 4) (k : Fin 3), tr (stab m k) = 1 := by decide +kernel

/-- The four bases are orthonormal and mutually unbiased. -/
theorem stab_mub : ∀ (m m' : Fin 4) (k k' : Fin 3), tr (mul (stab m k) (stab m' k'))
    = if m = m' then (if k = k' then 1 else 0) else ofRat (1 / 3) := by decide +kernel

/-- Support line of a stabiliser state: `p = m(q+1) + k`, or `q = k` for `m = 3`. -/
def onLine (m : Fin 4) (k q p : Fin 3) : Bool :=
  if m = 3 then q == k else p.val == (m.val * (q.val + 1) + k.val) % 3

/-- Forward discrete Hudson theorem: the Wigner function is the uniform distribution on an
affine line. -/
theorem hudson_forward : ∀ (m : Fin 4) (k q p : Fin 3),
    wig q p (stab m k) = if onLine m k q p then 1 / 3 else 0 := by
  simp only [wig_eq]; decide +kernel

theorem stab_nonneg (m : Fin 4) (k q p : Fin 3) : 0 ≤ wig q p (stab m k) := by
  rw [hudson_forward]; split <;> decide +kernel

theorem stab_wnorm : ∀ (m : Fin 4) (k : Fin 3), wnorm (stab m k) = 1 := by
  simp only [wnorm, hudson_forward]; decide +kernel

end ContextualityWignerMagic
