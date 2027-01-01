import Goldberg.Backwards

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


def horizon (i j : ℕ) := max i (j+1) + j + 1

theorem same_bit (h : Cascade D F) {n l : ℕ}
    (a : Approx D F (natZ n) p) (b : Approx D F (natZ l) q)
    (j i : ℕ) (r : horizon i j ≤ n) (s : horizon i j ≤ l) :
    natZ j ∈ ev p (natZ i) ↔ natZ j ∈ ev q (natZ i) := by
  unfold horizon at r s
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    suffices ∀ k i, j+1-i ≤ k → max i (j+1) + j + 1 ≤ n → max i (j+1) + j + 1 ≤ l →
        (natZ j ∈ ev p (natZ i) ↔ natZ j ∈ ev q (natZ i)) from this _ _ le_rfl r s
    clear i r s
    intro k
    induction k using Nat.strong_induction_on with
    | ind k hk =>
      intro i d r s
      have c := natZ_in_omega (i+1)
      have x := a.1 _ c
      have y := b.1 _ c
      have t : Prefix (ev p (natZ (i+1))) (ev q (natZ (i+1))) (natZ j) := by
        intro z e
        obtain ⟨u,lt,rfl⟩ := natZ_cases e
        exact ih _ lt _ (by omega) (by omega)
      rw [step a (show i < n by omega),step b (show i < l by omega)]
      obtain ⟨f,w|w⟩ := h _ (natZ_in_omega i)
      · exact w _ x _ y _ (natZ_in_omega _) t
      by_cases v : j < i
      · exact w _ x _ y _ (natZ_lt.mpr v)
      apply f.2 _ x _ y _ (natZ_in_omega (j+1)) _ _ (natZ_lt.mpr (Nat.lt_succ_self j))
      intro z e
      obtain ⟨u,lt,rfl⟩ := natZ_cases e
      by_cases z' : u = j
      · subst u
        exact hk (k-1) (by omega) _ (by omega) (by omega) (by omega)
      exact t _ (natZ_lt.mpr (by omega))

end
end VerificationMaster.Goldberg
