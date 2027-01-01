import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`: differential operators without an operator ring

Stage C needs the ring `k[X][∂]` only through two facts: an identity between operators (the
cofactor identity `T ^ m ∂ ^ m = W_m L + U_m`) and one faithful representation in which the
lowest Euler-weight component of an operator can be read off. Both are formulated here without
constructing the ring:

* `ackOpEval x d y N = Σ_{i < N} y_i(x) d ^ i` — the value of an operator with polynomial
  coefficients in an arbitrary algebra `A` with two elements `x`, `d` (in the applications
  `d * x = x * d + 1`);
* `ackCofW` — the coefficients of the polynomial cofactor `W_m`, by a recursion parallel to
  `ackRemU`;
* `ackSymX`, `ackSymD` — the model: on `ℤ → R[x]` (the function `v` standing for
  `Σ_j v_j (X - α) ^ (x + j)` with a formal exponent `x`), multiplication by `X` and `d/dX`;
  they satisfy `ackSymD * ackSymX = ackSymX * ackSymD + 1`;
* `ackSymbol` — the symbol of Euler weight `w` at `α` of an operator, a polynomial in `x`.
-/

open Polynomial

namespace Ising3D

/-- The value `Σ_{i < N} y_i(x) d ^ i` of the operator with coefficients `y i` in an algebra `A`
with two distinguished elements `x` and `d`. -/
noncomputable def ackOpEval {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x d : A)
    (y : ℕ → R[X]) (N : ℕ) : A :=
  ∑ i ∈ Finset.range N, aeval x (y i) * d ^ i

/-- `ackCofW c n m i` is the coefficient of `∂ ^ i` in the polynomial cofactor `W_m` of
`(c n) ^ m ∂ ^ m = W_m L + Σ_{i < n} (ackRemU c n m i) ∂ ^ i`, `L = Σ_{i ≤ n} c i ∂ ^ i`; defined
over any commutative ring by `W_0 = 0`, `W_{m+1} = (T ∂ - m T') W_m + u_{m,n-1}`, `T = c n`. -/
noncomputable def ackCofW {R : Type*} [CommRing R] (c : ℕ → R[X]) (n : ℕ) : ℕ → ℕ → R[X]
  | 0, _ => 0
  | m + 1, i =>
      c n * derivative (ackCofW c n m i) - (m : R[X]) * derivative (c n) * ackCofW c n m i
        + (if i = 0 then ackRemU c n m (n - 1) else c n * ackCofW c n m (i - 1))

/-- The model operator "multiplication by `X`" on `ℤ → R[x]`, where `v` stands for
`Σ_j v_j (X - α) ^ (x + j)`:
`X · (X - α) ^ (x + j) = (X - α) ^ (x + j + 1) + α (X - α) ^ (x + j)`. -/
noncomputable def ackSymX (R : Type*) [CommRing R] (α : R) : Module.End R[X] (ℤ → R[X]) where
  toFun v := fun j ↦ v (j - 1) + C α * v j
  map_add' v w := by funext j; simp only [Pi.add_apply]; ring
  map_smul' r v := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The model operator `d/dX` on `ℤ → R[x]`:
`d/dX (X - α) ^ (x + j + 1) = (x + j + 1) (X - α) ^ (x + j)`. -/
noncomputable def ackSymD (R : Type*) [CommRing R] : Module.End R[X] (ℤ → R[X]) where
  toFun v := fun j ↦ (X + C ((j + 1 : ℤ) : R)) * v (j + 1)
  map_add' v w := by funext j; simp only [Pi.add_apply]; ring
  map_smul' r v := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The symbol of Euler weight `w` at `α` of the operator `Σ_{i < N} y i ∂ ^ i`:
`Σ_{i < N, 0 ≤ w + i} [(X - α) ^ (w + i)] (y i) · x (x - 1) ⋯ (x - i + 1)`, a polynomial in the
formal exponent `x`. -/
noncomputable def ackSymbol {R : Type*} [CommRing R] (y : ℕ → R[X]) (N : ℕ) (α : R) (w : ℤ) :
    R[X] :=
  ∑ i ∈ Finset.range N,
    if 0 ≤ w + i then C ((taylor α (y i)).coeff (w + i).toNat) * descPochhammer R i else 0

section Model

variable (R : Type*) [CommRing R]

/-- `ackSymD` evaluated. -/
theorem ackSymD_apply (v : ℤ → R[X]) (j : ℤ) :
    (ackSymD R v) j = (X + C ((j + 1 : ℤ) : R)) * v (j + 1) := rfl

/-- `ackSymX` evaluated. -/
theorem ackSymX_apply (α : R) (v : ℤ → R[X]) (j : ℤ) :
    (ackSymX R α v) j = v (j - 1) + C α * v j := rfl

/-- The Weyl relation `[∂, X] = 1` in the model. -/
theorem ackSymD_mul_ackSymX (α : R) :
    ackSymD R * ackSymX R α = ackSymX R α * ackSymD R + 1 := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  simp only [ackSymD, ackSymX, mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, one_apply_eq_self, Pi.add_apply]
  have h1 : ((j - 1 + 1 : ℤ) : R) = (j : R) := by push_cast; ring
  have h2 : ((j + 1 : ℤ) : R) = (j : R) + 1 := by push_cast; ring
  rw [h1, h2, show j - 1 + 1 = j by ring, show j + 1 - 1 = j by ring]
  simp only [map_add, map_one]
  ring

/-- The scalars of `R` act on the model through constant polynomials. -/
theorem ackSym_algebraMap_apply (r : R) (v : ℤ → R[X]) (j : ℤ) :
    (algebraMap R (Module.End R[X] (ℤ → R[X])) r) v j = C r * v j := by
  simp [Module.algebraMap_end_apply, Polynomial.smul_eq_C_mul]

/-- Iterating `d/dX` in the model: `∂ ^ i (X - α) ^ (x + j + i)` is
`(x + j + i) (x + j + i - 1) ⋯ (x + j + 1) (X - α) ^ (x + j)`. -/
theorem ackSymD_pow_apply (i : ℕ) (v : ℤ → R[X]) (j : ℤ) :
    ((ackSymD R ^ i) v) j =
      (descPochhammer R i).comp (X + C ((j + i : ℤ) : R)) * v (j + i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ackSymD_apply, ih, descPochhammer_succ_right]
    simp only [mul_comp, sub_comp, X_comp, natCast_comp]
    have h1 : j + 1 + (i : ℤ) = j + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (X + C ((j + ((i + 1 : ℕ) : ℤ) : ℤ) : R) : R[X]) - (i : R[X]) =
        X + C ((j + 1 : ℤ) : R) := by
      push_cast; simp only [map_add, map_one, map_natCast, map_intCast]; ring
    rw [h1, h2]
    ring

/-- Powers of the shift `ackSymX R 0`. -/
theorem ackSymX_zero_pow_apply (n : ℕ) (v : ℤ → R[X]) (j : ℤ) :
    ((ackSymX R 0 ^ n) v) j = v (j - n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ackSymX_apply, ih]
    have : j - 1 - (n : ℤ) = j - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp [this]

/-- `ackSymX R α` is the shift plus the scalar `α`. -/
theorem ackSymX_eq (α : R) :
    ackSymX R α = ackSymX R 0 + algebraMap R (Module.End R[X] (ℤ → R[X])) α := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  rw [LinearMap.add_apply, Pi.add_apply, ackSym_algebraMap_apply, ackSymX_apply, ackSymX_apply]
  simp

/-- A polynomial in the shift `ackSymX R 0`, evaluated. -/
theorem ackSymX_zero_aeval_apply (g : R[X]) (v : ℤ → R[X]) (j : ℤ) :
    (aeval (ackSymX R 0) g v) j = g.sum fun a r ↦ C r * v (j - a) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, sum_add_index] <;> simp [add_mul]
  | monomial n r =>
    rw [aeval_monomial, mul_apply_eq_comp, ackSym_algebraMap_apply, ackSymX_zero_pow_apply,
      sum_monomial_index]
    simp

/-- A polynomial in `ackSymX R α`, evaluated: it acts through its Taylor expansion at `α`. -/
theorem ackSymX_aeval_apply (α : R) (f : R[X]) (v : ℤ → R[X]) (j : ℤ) :
    (aeval (ackSymX R α) f v) j = (taylor α f).sum fun a r ↦ C r * v (j - a) := by
  rw [← ackSymX_zero_aeval_apply, taylor_apply, aeval_comp, ackSymX_eq R α]
  simp

/-- **The action formula.** The operator `Σ_{i < N} y i ∂ ^ i` acts on the model by
`(Y v)_j = Σ_{i < N} Σ_a [(X - α) ^ a] (y i) · (x + j - a + i) ⋯ (x + j - a + 1) ·
v_{j - a + i}`. -/
theorem ackOpEval_ackSym_apply (α : R) (y : ℕ → R[X]) (N : ℕ) (v : ℤ → R[X]) (j : ℤ) :
    (ackOpEval (ackSymX R α) (ackSymD R) y N v) j =
      ∑ i ∈ Finset.range N, (taylor α (y i)).sum fun a r ↦
        C r * ((descPochhammer R i).comp (X + C ((j - a + i : ℤ) : R)) * v (j - a + i)) := by
  rw [ackOpEval, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply_eq_comp, ackSymX_aeval_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ackSymD_pow_apply]

end Model

end Ising3D
