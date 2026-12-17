/- Reading edition
Defines uniform positive bounds for predicates on standard graded Lie data and compares
explicit power scales with Ackermann and general growth bounds.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.I.IntegerSizeBoundsForLieData

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open PureShimura2 PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
variable {F F' : ℕ → ℕ} {R k n : ℕ} {P : ∀ {n l : ℕ}, WeightedLieData n l → ℕ → AuxVar2 l → Prop} {X : Prop} {e : X = PureShimura2.FiniteGrowthAlgebra.everyAtom P}

variable (F P) in
def HasUniformGradedLieBound : Prop := ∀ n l (H : WeightedLieData n l), Std H → ∀ R, ScaleAtLeast65536 R → Sc R H.L → ∃ c ≤ F R, 0 < c ∧ ∀ Λ, P H c Λ
variable (F X) in
def HoldsAt (_ : X = PureShimura2.FiniteGrowthAlgebra.everyAtom P) : Prop := HasUniformGradedLieBound F P
theorem HasUniformGradedLieBound.mono (h : HasUniformGradedLieBound F P) (a : ∀ R, ScaleAtLeast65536 R → F R ≤ F' R) : HasUniformGradedLieBound F' P := fun n l H σ R b s =>
  (h n l H σ R b s).imp fun _ c => ⟨c.1.trans (a R b), c.2⟩
theorem ninety_nine_le_of_large (h : ScaleAtLeast65536 R) : 99 ≤ R := le_trans (by norm_num) h
theorem power_scale_le_ack (h : ScaleAtLeast65536 R) (a : k < R) : AuxiliaryBounds R k ≤ A 1 R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.one_le_two_pow (n := x); rw [ack_three, pow_add]; omega
  have q : ∀ {x y}, x ≤ y → 2 ^ x ≤ ack 3 y := fun b => (p _).trans (ack_mono_right 3 b)
  have r := Nat.lt_two_pow_self (n := R)
  have s : R * R ≤ 2 ^ R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((by omega : 4 ≤ 99).trans (ninety_nine_le_of_large h))
    clear * -
    induction m with
    | zero => norm_num
    | succ m ih => rw [add_right_comm, pow_succ]; nlinarith
  calc AuxiliaryBounds R k ≤ (2 ^ R) ^ R ^ k := Nat.pow_le_pow_left r.le _
    _ = 2 ^ R ^ (k + 1) := by rw [← pow_mul, pow_succ']
    _ ≤ ack 3 (ack 3 (ack 4 R)) := q (((Nat.pow_le_pow_left r.le _).trans (pow_mul 2 R _).ge).trans
      (q (((Nat.mul_le_mul_left R a).trans s).trans ((p R).trans (ack_mono_left R (by omega : 3 ≤ 4))))))
    _ = ack 4 (R + 1 + 1) := by rw [ack_succ_succ, ack_succ_succ]
    _ ≤ ack 6 R := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem power_scale_le_growth (g : MonotoneWithAckermannLowerBound F) (h : ScaleAtLeast65536 R) (a : k ≤ 98 := by omega) : AuxiliaryBounds R k ≤ F R := (power_scale_le_ack h (by have := ninety_nine_le_of_large h; omega)).trans
  ((Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) (by omega : 1 ≤ 9) R).trans (g.le R))
theorem HoldsAt.to (h : HoldsAt (AuxiliaryBounds · k) X e) (g : MonotoneWithAckermannLowerBound F) (a : k ≤ 98 := by omega) : HoldsAt F X e := HasUniformGradedLieBound.mono h fun _ b => power_scale_le_growth g b a
theorem lie_dimension_and_power_scale_bounds {L : LieLattice2 n} (h : ScaleAtLeast65536 R) (s : Sc R L) : 99 ≤ R ∧ n ≤ R ∧ R ≤ AuxiliaryBounds R 3 ∧ (n + 1) ^ n ≤ AuxiliaryBounds R 3 ∧ n ^ n ≤ AuxiliaryBounds R 3 ∧ n ^ n * n ≤ AuxiliaryBounds R 3 ∧
    99 * AuxiliaryBounds R 3 ≤ AuxiliaryBounds R 4 ∧ 99 * AuxiliaryBounds R 4 ≤ AuxiliaryBounds R 5 ∧ 99 * AuxiliaryBounds R 5 ≤ AuxiliaryBounds R 6 ∧ 99 * AuxiliaryBounds R 6 ≤ AuxiliaryBounds R 7 := by
  have a := ninety_nine_le_of_large h
  have b := s.1
  have c : (n + 1) ^ (n + 1) ≤ AuxiliaryBounds R 3 := (Nat.pow_le_pow_left (show n + 1 ≤ R ^ 2 by nlinarith) _).trans
    ((pow_mul R 2 _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul a a])))
  have d := (Nat.pow_le_pow_right n.succ_pos n.le_succ).trans c
  exact ⟨a, b, exponent_le_slotDegree a, d, (Nat.pow_le_pow_left n.le_succ _).trans d, (Nat.pow_le_pow_left n.le_succ (n + 1)).trans c,
    mul_fieldConstruction_le_succ a, mul_fieldConstruction_le_succ a, mul_fieldConstruction_le_succ a, mul_fieldConstruction_le_succ a⟩

end PureShimuraBounds2.FiniteGrowthAlgebra
