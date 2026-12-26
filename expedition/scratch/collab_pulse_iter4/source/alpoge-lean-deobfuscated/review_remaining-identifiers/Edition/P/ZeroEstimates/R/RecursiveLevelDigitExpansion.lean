/- Reading edition
Expands the recursive level values as weighted sums of integer lifts modulo the
corresponding level modulus and derives the full expansion at level zero.
-/

module
public import P.ZeroEstimates.L.LevelDataAndModularRecursions

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

theorem integer_lift_bounds {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : 0 ≤ lift2 X ω ∧ lift2 X ω < q := by
  simp only [lift2]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem IsBoundedMeasurable {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem recursive_value_eq_digit_sum_mod (j : ℕ) (hj : j ≤ L.n) (ω : SampleDomain) :
    L.largeRec j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * lift2 (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * lift2 L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [largeRec, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := integer_lift_bounds L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [largeRec]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.IsBoundedMeasurable hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * lift2 (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * lift2 L.Z ω
    have hRemainderSumEq : lift2 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (lift2 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [hRemainderSumEq, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * lift2 (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * lift2 (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem integer_lift_level_congr {a a' : ℕ} (h : a = a') (ω : SampleDomain) : lift2 (L.X a) ω = lift2 (L.X a') ω := by
  subst h
  rfl

theorem level_zero_eq_digit_sum_mod (ω : SampleDomain) :
    L.largeRecursionAtLevel 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift2 (L.X k) ω + (L.s : ℤ) ^ L.n * lift2 L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold largeRecursionAtLevel
  rw [Nat.sub_zero, L.recursive_value_eq_digit_sum_mod L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.integer_lift_level_congr (show L.n - L.n + i = i by omega) ω]

end LevelData
end ZeroEstimates
