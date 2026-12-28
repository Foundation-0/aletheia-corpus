import ContextualityWignerMagic.QutritWigner

/-!
# Clifford covariance of the qutrit Wigner function
-/

namespace ContextualityWignerMagic
open Eis M3

/-! ## Clifford covariance -/

/-- Generators of the single-qutrit Clifford group modulo phases. -/
inductive Gen where
  | X | Z | S | F
deriving DecidableEq, Repr

namespace Gen
/-- Unnormalised matrix. `S = diag(1,1,ω)` has exponents `x(x-1)/2`; `F` has entries `ω^{jk}`. -/
def mat : Gen → M3
  | X => shiftX
  | Z => clockZ
  | S => fun y x => if y = x then wpow (x.val * (x.val - 1) / 2) else 0
  | F => fun y x => wpow (y.val * x.val)
/-- Rational scale `s` with `s U U† = 1`; no square root of three is needed. -/
def scale : Gen → Rat
  | F => 1 / 3
  | _ => 1
/-- Induced affine map on phase space. -/
def map : Gen → Fin 3 → Fin 3 → Fin 3 × Fin 3
  | X, q, p => (q + 2, p)
  | Z, q, p => (q, p + 2)
  | S, q, p => (q, p + 2 * q + 2)
  | F, q, p => (p, 2 * q)
/-- Conjugation `ρ ↦ s U ρ U†`. -/
def apply (g : Gen) (rho : M3) : M3 := smul g.scale (mul (mul g.mat rho) (dag g.mat))
end Gen

theorem gen_unitary (g : Gen) : ∀ i j : Fin 3,
    smul g.scale (mul g.mat (dag g.mat)) i j = one i j := by cases g <;> decide +kernel

/-- `s U† A_u U = A_{g(u)}` for each generator. -/
theorem gen_covariance (g : Gen) (q p : Fin 3) :
    smul g.scale (mul (dag g.mat) (mul (phasePt q p) g.mat))
      = phasePt (g.map q p).1 (g.map q p).2 := by
  have h : ∀ q p i j : Fin 3,
      smul g.scale (mul (dag g.mat) (mul (phasePtClosed q p) g.mat)) i j
        = phasePtClosed (g.map q p).1 (g.map q p).2 i j := by cases g <;> decide +kernel
  funext i j
  rw [phasePt_eq, phasePt_eq]
  exact h q p i j

/-- The Wigner function transforms by relabelling phase space, for every matrix `ρ`. -/
theorem wig_covariance (g : Gen) (rho : M3) (q p : Fin 3) :
    wig q p (g.apply rho) = wig (g.map q p).1 (g.map q p).2 rho := by
  unfold wig wigE Gen.apply
  rw [← gen_covariance, mul_smul, tr_smul, smul_mul, tr_smul]
  have : tr (mul (phasePt q p) (mul (mul g.mat rho) (dag g.mat)))
      = tr (mul (mul (dag g.mat) (mul (phasePt q p) g.mat)) rho) := by
    rw [← M3.mul_assoc, tr_mul_comm, M3.mul_assoc, M3.mul_assoc, ← M3.mul_assoc (phasePt q p)]
  rw [this]

/-- Each induced map is an affine bijection with linear part of determinant one. -/
theorem gen_map_injective (g : Gen) : ∀ q p q' p' : Fin 3,
    g.map q p = g.map q' p' → q = q' ∧ p = p' := by cases g <;> decide

theorem sum9_map (g : Gen) (f : Fin 3 → Fin 3 → Rat) :
    sum9 (fun q p => f (g.map q p).1 (g.map q p).2) = sum9 f := by
  cases g <;> simp only [sum9, Gen.map, Fin.reduceAdd, Fin.reduceMul] <;> grind

theorem wnorm_clifford (g : Gen) (rho : M3) : wnorm (g.apply rho) = wnorm rho := by
  unfold wnorm
  simp only [wig_covariance]
  exact sum9_map g (fun q p => rabs (wig q p rho))

/-- The linear parts `(a,b,c,d) : (q,p) ↦ (aq+bp, cq+dp)` of `S` and `F` generate a closed list. -/
def slClosure : Nat → List (Fin 3 × Fin 3 × Fin 3 × Fin 3)
  | 0 => [(1, 0, 0, 1)]
  | n + 1 =>
    let l := slClosure n
    (l.foldl (fun acc (a, b, c, d) =>
      let s := (a, b, c + 2 * a, d + 2 * b)
      let f := (c, d, 2 * a, 2 * b)
      let acc := if acc.contains s then acc else acc ++ [s]
      if acc.contains f then acc else acc ++ [f]) l)

/-- The generated group is all of `SL(2,3)`, of order 24. -/
theorem sl_generated : (slClosure 8).length = 24 ∧ ∀ a b c d : Fin 3,
    (slClosure 8).contains (a, b, c, d) = decide (a * d + 2 * (b * c) = 1) := by decide +kernel

end ContextualityWignerMagic
