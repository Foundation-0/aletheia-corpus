/- Reading edition
Constructs a power basis from first matrix columns, proves the companion relation and
extends evaluation at any solution to a rational algebra homomorphism.
-/

import P.Periods.C.CompanionAlgebraArithmeticTests

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def firstColumnMap : CompanionAlgebra f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem first_col_mul_apply (x y : CompanionAlgebra f) (i : Fin (s + 1)) : firstColumnMap (x * y) i = ∑ k, x.1 i k * firstColumnMap y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem first_col_gen_pow : ∀ (n : ℕ) (h : n < s + 1), firstColumnMap (companionGenerator f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', first_col_mul_apply, first_col_gen_pow n (by omega)]
    simp [Pi.single_apply, companionGenerator, companionMatrix3, ne, Fin.ext_iff (a := i)]

private theorem first_col_mul_gen_pow_apply (x : CompanionAlgebra f) (i j : Fin (s + 1)) : firstColumnMap (x * companionGenerator f ^ j.1) i = x.1 i j := by
  rw [first_col_mul_apply, first_col_gen_pow _ j.2]
  simp [Pi.single_apply]

private theorem first_col_injective : Function.Injective (firstColumnMap (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← first_col_mul_gen_pow_apply, ← first_col_mul_gen_pow_apply, mul_comm x, mul_comm y, first_col_mul_apply, first_col_mul_apply, h])

private theorem first_col_sum_smul_gen_pow (v : Fin (s + 1) → ℚ) : firstColumnMap (∑ i, v i • companionGenerator f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, first_col_gen_pow _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def powersBasis : Module.Basis (Fin (s + 1)) ℚ (CompanionAlgebra f) :=
  .ofEquivFun (.ofBijective firstColumnMap ⟨first_col_injective, fun v => ⟨_, first_col_sum_smul_gen_pow v⟩⟩)

private theorem power_basis_repr_apply (x : CompanionAlgebra f) (i : Fin (s + 1)) : powersBasis.repr x i = firstColumnMap x i := rfl

private theorem powersBasis_apply (i : Fin (s + 1)) : powersBasis i = companionGenerator f ^ i.1 :=
  first_col_injective (funext fun j => by
    rw [← power_basis_repr_apply, Module.Basis.repr_self, first_col_gen_pow _ i.2, Finsupp.single_eq_pi_single])

private theorem first_col_gen_pow_succ_apply (i : Fin (s + 1)) : firstColumnMap (companionGenerator f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (first_col_mul_gen_pow_apply (companionGenerator f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem root_pow_succ : companionGenerator f ^ (s + 1) = ∑ i, f i • companionGenerator f ^ i.1 := by
  refine (first_col_injective ((funext first_col_gen_pow_succ_apply).trans (first_col_sum_smul_gen_pow fun i => (f i : ℚ)).symm)).trans ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem sum_smul_root_pow_coeff (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) : (∑ i, v i • companionGenerator f ^ i.1 : CompanionAlgebra f).1 j 0 = v j :=
  congrFun (first_col_sum_smul_gen_pow v) j

theorem eval_at_generator (x : CompanionAlgebra f) : quadratic_packing_normal_form (companionGenerator f) x = x :=
  first_col_injective (first_col_sum_smul_gen_pow _)

theorem exists_aeval_lift {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i, f i • r ^ i.1) :
    ∃ ψ : CompanionAlgebra f →ₐ[ℚ] A, ψ (companionGenerator f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (CompanionAlgebra f) := ⟨companionGenerator f, s + 1, powersBasis, powersBasis_apply⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← first_col_gen_pow_succ_apply]
    rfl
  have gen : powers.lift r zero (companionGenerator f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← eval_at_generator x, quadratic_packing_normal_form]
  simp only [map_sum, map_smul, map_pow, gen]

theorem exists_powerBasis_leftMulMatrix : ∃ b : Module.Basis (Fin (s + 1)) ℚ (CompanionAlgebra f), (∀ i, b i = companionGenerator f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨powersBasis, powersBasis_apply, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, power_basis_repr_apply, powersBasis_apply, first_col_mul_gen_pow_apply]⟩

end PeriodLatticeRealization.PeriodEncodingEnumeration
