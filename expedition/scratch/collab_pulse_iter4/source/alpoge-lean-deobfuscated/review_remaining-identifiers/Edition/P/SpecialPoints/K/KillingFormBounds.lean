/- Reading edition
Shows ring maps commute with matrix-vector products, transfers bounds through injective
matrices, and proves the Killing form matrix of a bounded Lie lattice has bounded entries.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.U.UnipotentPathSubmonoidViaLocalization

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
open PureShimura2 PureShimura2.L Matrix AlgebraicHeight IntermediateField Module
open PureShimura2.Top.U hiding Condition
open PureShimura2.W (reindexRat isIrreducibleDatum)
variable {F G : Sc} {R n m : ℕ} {D H : Datum2}

theorem modularAction {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem bounded_of_injective_mulVec2 (li : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : Condition R M) {x}
    (t : IsIrreducibleClosed R (M *ᵥ x)) : IsIrreducibleClosed (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => height_bound_map (Rat.castHom ℂ) (t j)).2 x (modularAction (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((modularAction (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem killing_matrix_bounded (g : MonotoneWithAckermannLowerBound F) {L : LieLattice2 n} (s : BoxRow R L) : Condition (F (F R)) (killingMatrix2 L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := height_bound_sum g (exists_model_with_given_periods g s.1) (c.trans (self_le_ground g R)) fun x _ => height_bound_sum_mul (K := ℚ) g s.1 c (fun y => of_int_cast_abs_le (s.2.2 i x y) (b2 s.1))
    fun y => of_int_cast_abs_le (s.2.2 j y x) (b2 s.1)
  simpa [killingMatrix2, trace, mul_apply] using this
theorem growthRate {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
