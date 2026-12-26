# Beal finiteness proof verified, commit blocked by file collisions

- Clean worktree `fc_wt_next_abc` on `feat/next-abc-closure` at upstream/main `eba767225cde6a8a4234a2d6432ea2ba3e70fec6`.
- No new commit or push. All three allowed paths occur in open PRs.
- Checked the requested search and 1,576 open PRs, including paginated file lists for large PRs.
- `ErdosProblems/208.lean` asks for the squarefree gap bound in part i. Draft #4198 changes an import.
- `ErdosProblems/1108.lean` asks about powers and powerful sums of distinct factorials. PRs #4198, #4354, #7494.
- `Wikipedia/BealConjecture.lean` has PRs #4198, #10589, #10776.
- Verified draft saved as [BealOfABC.lean](BealOfABC.lean) outside the worktree.
- Tested in a copy of upstream/main as `FormalConjectures/Wikipedia/BealOfABC.lean`. Zero PRs touch that new path.
- `lake build --wfail FormalConjectures.Wikipedia.BealOfABC` exited 0 with zero warnings and zero `sorry` in the draft.
- `#print axioms` returned only `[propext, Classical.choice, Quot.sound]`.

```lean
theorem BealConjecture.beal_conjecture.variants.finite_of_abc
    (habc : type_of% ABC.abc.variants.lt_constant_mul) :
    {t : ℕ × ℕ × ℕ | ∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧
      2 < x ∧ 2 < y ∧ 2 < z ∧ A ^ x + B ^ y = C ^ z ∧ t = (A ^ x, B ^ y, C ^ z)}.Finite
```
