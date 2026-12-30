module

public import Mathlib.LinearAlgebra.Matrix.Hermitian

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

open Matrix

private theorem symm_aux {n α : Type*} [Fintype n] [NonUnitalCommSemiring α]
    {A : Matrix n n α} (hA : A.IsSymm) (x y : n → α) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

if_missing Matrix.IsSymm.dotProduct_mulVec_comm =>
  theorem Matrix.IsSymm.dotProduct_mulVec_comm {n α : Type*} [Fintype n] [NonUnitalCommSemiring α]
      {A : Matrix n n α} (hA : A.IsSymm) {x y : n → α} : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x :=
    symm_aux hA x y
