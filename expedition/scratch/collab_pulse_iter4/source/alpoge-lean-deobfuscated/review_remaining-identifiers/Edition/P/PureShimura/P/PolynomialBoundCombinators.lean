/- Reading edition
Builds closure rules for effectively bounded growth functions under sums, products and
powers, then shows an explicit nested arithmetic expression is bounded by a fixed power of
W for all W ≥ 2.
-/

import P.PureShimura.E.EffectivePrimeAndDegreeBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open PureShimuraBounds2 PureShimuraBounds2.WeightedTensor
variable [Sc]
section
variable {S : KernelTestBounds} {u v : ℕ → ℕ} {a i j : ℕ}
theorem LinearApproach.selectByKeyOrder (x : Control S (Condition a) i) : Control S (EndomorphismLevelData (↑) fun _ : ℕ => a) i := Control.instBlockFamily
theorem LinearApproach.linearApproach_add (x : Control S (EndomorphismLevelData (↑) u) i) (y : Control S (EndomorphismLevelData (↑) v) j) : Control S (EndomorphismLevelData (↑) fun X => u X + v X) (Nat.add 1 (Nat.add i j)) := Control.natPolyAdd
theorem LinearApproach.pm (x : Control S (EndomorphismLevelData (↑) u) i) (y : Control S (EndomorphismLevelData (↑) v) j) : Control S (EndomorphismLevelData (↑) fun X => u X * v X) (Nat.add 1 (Nat.add i j)) := Control.natPolyMul
theorem LinearApproach.pp (x : Control S (EndomorphismLevelData (↑) u) i) (y : Control S (Condition a) j) : Control S (EndomorphismLevelData (↑) fun X => u X ^ a) (Nat.add 1 (Nat.add i j)) := Control.natPolyPow
theorem LinearApproach.linearApproach_polynomial_bound (x : Control S (EndomorphismLevelData (↑) u) i) : Control S (eventuallyBlock fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i := Control.polyGrowthNat
theorem LinearApproach.bracket2 (a : ℕ) (h : a ≤ 16 := by decide) : Control S (Condition a) 2 := .mono12 (T := Condition (16 : ℕ)) (fun _ e => h.trans e) (x := Control.of_nat2)
end
theorem explicit_nested_bound_le_pow (n r d c1 c2 finiteness_branch_of_auxiliary_results expE : ℕ) : WeightedTensor.ExponentVector ((Condition n).conj2 ((Condition r).conj2 ((Condition d).conj2 ((Condition c1).conj2 ((Condition c2).conj2 ((Condition finiteness_branch_of_auxiliary_results).conj2 (Condition expE))))))) 999 Condition
    fun c : ℕ => ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + expE) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + expE) ^ c1) + 1) ^ n) ^ n * W ^ expE)) ^ (finiteness_branch_of_auxiliary_results * 4) *
      W ^ finiteness_branch_of_auxiliary_results + 1) * r ≤ W ^ c := by
  suffices h : ∀ R, n ≤ R → r ≤ R → d ≤ R → c1 ≤ R → c2 ≤ R → finiteness_branch_of_auxiliary_results ≤ R → expE ≤ R → ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + expE) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + expE) ^ c1) + 1) ^ n) ^ n * W ^ expE)) ^ (finiteness_branch_of_auxiliary_results * 4) *
      W ^ finiteness_branch_of_auxiliary_results + 1) * r ≤ W ^ PortIndex 999 R from
    .of_dist_le2 ⟨_, h (n + r + d + c1 + c2 + finiteness_branch_of_auxiliary_results + expE) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩ fun R s =>
      ⟨_, le_refl (PortIndex 999 R), h R s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2⟩
  intro R hn hr hd h1 h2 h3 h4
  have i : Control (Condition R) (EndomorphismLevelData (↑) fun X : ℕ => X) 2 := Control.natPolyId
  have x : ∀ {m}, m ≤ R → Control (Condition R) (Condition m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have E := LinearApproach.linearApproach_add (LinearApproach.linearApproach_add (LinearApproach.pm (LinearApproach.pm (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 16)) (LinearApproach.selectByKeyOrder (x h1))) (LinearApproach.pp (LinearApproach.linearApproach_add i (LinearApproach.pp i (x hd))) (x h2))) (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 2))) (LinearApproach.pm (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 16)) i)
  have q := LinearApproach.pp (LinearApproach.linearApproach_add (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 1)) (LinearApproach.selectByKeyOrder (x h4))) (x h1)
  have Y := LinearApproach.pm (LinearApproach.pm (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 2)) (LinearApproach.pp (LinearApproach.pp (LinearApproach.linearApproach_add (LinearApproach.pm (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 2)) (LinearApproach.pm (LinearApproach.linearApproach_add (LinearApproach.pm (LinearApproach.pm (LinearApproach.pm (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 2)) (LinearApproach.pp (LinearApproach.selectByKeyOrder (x hn)) (LinearApproach.bracket2 4))) q) E) (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 1))) q))
    (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 1))) (x hn)) (x hn))) (LinearApproach.pp i (x h4))
  exact (LinearApproach.linearApproach_polynomial_bound (LinearApproach.pm (LinearApproach.linearApproach_add (LinearApproach.pm (LinearApproach.pp (LinearApproach.pm (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 4)) Y) (@Control.mul _ _ _ _ _ _ (x h3) (LinearApproach.bracket2 4))) (LinearApproach.pp i (x h3))) (LinearApproach.selectByKeyOrder (LinearApproach.bracket2 1))) (LinearApproach.selectByKeyOrder (x hr)))).le R le_rfl _
    (monotone_A (by decide) le_rfl)
end PureShimura2.SubdataAndModularForms.M
