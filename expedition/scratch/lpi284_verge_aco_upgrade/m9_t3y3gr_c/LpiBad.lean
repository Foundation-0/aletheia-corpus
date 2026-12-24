import SignedArith
open VergeCore
set_option warningAsError true
theorem LpiBad.step (p q X Y : Z) :
    Z.le Z.zero (Z.add (Z.mul Z.zero (Z.sq p)) (Z.mul (Z.ofNat 1) (Z.sq q))) ∧
    Z.eq (Z.mul (Z.add X Y) (Z.add X Y))
         (Z.add (Z.mul X (Z.add X Y)) (Z.mul Y (Z.add X Y))) := by
  constructor
  · exact Z.le_of_eq_right (Z.le_add_nonneg (Z.le_refl Z.zero) (Z.sq_nonneg q))
      (Z.eq_symm (Z.eq_add (Z.zero_mul (Z.sq p)) (Z.one_mul (Z.sq q))))
  · exact Classical.choice ⟨Z.add_mul X Y (Z.add X Y)⟩
