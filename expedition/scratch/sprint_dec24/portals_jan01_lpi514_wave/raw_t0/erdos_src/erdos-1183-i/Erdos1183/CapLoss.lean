import Erdos1183.CapTail

/-! The step scale differs from its slow anchor factor by at most
the product of the physical radices, up to a factor of two. -/
namespace Erdos1183.Word.Layout
open Finset Rows Growth
open scoped Classical
noncomputable section

variable {U : Layout} {i j k d v w a b p q u c t s : ℕ}

theorem head_lower (U : Layout) (i : ℕ) :
    U.D i ≤ (∏ j ∈ Finset.range i, U.R j*bins U j) * ∏ j ∈ Finset.range i, U.P j := by
  rw [← U.place i,← prod_mul_distrib]
  apply prod_le_prod
  intro j _
  rw [mul_comm (U.P j)]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (bins_pos _ _))

theorem ScaleBand.loss (h : ScaleBand U i d v) :
    d ≤ factor U i v * (2*∏ j ∈ Finset.range (i+1), U.P j) := by
  apply h.cover.le.trans
  refine (Nat.mul_le_mul h.tail_lower (head_lower U i)).trans_eq ?_
  rw [factor,prod_range_succ]
  ring

theorem ScaleBand.save (h : ScaleBand U i d v) (hs : ∀ j ≤ i, (U.slot j).Sparse)
    (he : 4*2^(U.dimensions (i+1))*u*2^b ≤ U.volume i) :
    factor U i v * u * 2^b ≤ d := by
  have hv : 0 < U.volume i := prod_pos fun j hj =>
    pow_pos (hs j (mem_range.mp hj).le).pos _
  apply Nat.le_of_mul_le_mul_left _ hv
  calc
    _ = U.volume i * factor U i v * u * 2^b := by ring
    _ ≤ 4*d*2^(U.dimensions (i+1))*u*2^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h.compared hs))
    _ = 4*2^(U.dimensions (i+1))*u*2^b*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he
end
end Erdos1183.Word.Layout
