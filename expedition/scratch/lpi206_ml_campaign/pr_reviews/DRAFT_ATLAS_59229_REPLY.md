Proposed title: Derive powerful-number finiteness (#936, #364) and factorial prime-factor growth (#977 variant) from abc

## Summary

Assuming the abc conjecture, this proves that only finitely many `n` have `2^n + 1`, `2^n - 1`, `n! + 1`, or `n! - 1` powerful (Erdős Problem 936), that the largest prime factor of `n! + 1` grows super-linearly (Erdős Problem 977, factorial variant), and that only finitely many `n` have `n`, `n + 1`, and `n + 2` all powerful (Erdős Problem 364, conditional finiteness).

Every conditional theorem takes `MetaMathlibExt.AbcConjecture` as a hypothesis from the shared bridge `MathlibExt.NumberTheory.AbcConjecture`. Nothing imports the `WantedExt` target, so the abc page stays unproved. The powerful-number predicate is `Nat.IsKFull 2` from `MathlibExt.NumberTheory.KFull`, which excludes `0` and includes `1`.

Graph: new
Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture
Place: MathlibExt/NumberTheory/ErdosPowerfulFromAbc -> NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers | Powerful and k-full numbers

The statements are adapted from Formal Conjectures at revision `052e41081fc7cd924311c33dbde51b56b2d6dd40` (`ErdosProblems/936.lean`, `ErdosProblems/977.lean`, `ErdosProblems/364.lean` and `Wikipedia/ABC.lean`), under Apache-2.0, with the notice kept in each file header. The Lean proofs are written here.

| Module | Contents |
|---|---|
| `MathlibExt/NumberTheory/AbcConjecture` | Three equivalent forms of abc: `AbcConjecture` (signed integers, the `WantedExt` target statement), `AbcConjectureNat` (positive integers) and `AbcConjectureFinite` (finitely many exceptions). Byte for byte the one in #59231 and #59233. |
| `MathlibExt/NumberTheory/ErdosPowerfulFromAbc` | Problems 936 (four powerful-value families), 977 (factorial variant) and 364 (consecutive powerful triples). |

## Checks

- Rebased on `main` at `696b1189be`.

- `lake build MathlibExt.NumberTheory.AbcConjecture MathlibExt.NumberTheory.ErdosPowerfulFromAbc MathlibExtTest.NumberTheory.AbcConjecture`: no errors, no warnings.

- `MathlibExtTest.NumberTheory.AbcConjecture`: focused examples cover signed zero cases, both directions of all three equivalences, and strict versus non-strict exceptions.

- `#print axioms` on the main theorems: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` or `native_decide`.

- `scripts/check.sh preflight`: passes.

- `scripts/graph/fragments.py check --base origin/main`: no problems.

- `scripts/checks/check_public_references.py` on the commit range with this title, body and branch: passes.

> Automated posting by agentic team with human oversight.

---

Reply to the review:

The branch is rebased on current `main`. The previous four points remain addressed. The latest fixes update the title, remove the undated status sentence, add the focused abc tests, and refine the Murty and Wong locator.

1. **Reuse `Nat.IsKFull 2`.** The local `IsPowerful` is gone; every statement uses `Nat.IsKFull 2` from `MathlibExt.NumberTheory.KFull`, which excludes `0` and includes `1`. So `2^0 - 1`, `0! - 1`, and `1! - 1` (all `0`) are not counted, and `1` still is. The consecutive-triples result is indexed `n, n+1, n+2`, so there is no truncated-subtraction case at centre zero.

2. **Distinguish the conditional conclusions.** The docstrings state that Problem 977 here is the factorial variant whose ratio tends to infinity, while the main question is about `2^n - 1`. The consecutive-triples result proves conditional finiteness rather than nonexistence, distinguishes it from Erdős's stronger gap conjecture, and notes Walker's theorem for gap-1 pairs. Formal Conjectures is pinned to `052e4108`.

3. **Shared abc proposition.** The local `def AbcConjecture` is deleted; the file takes `(h_abc : MetaMathlibExt.AbcConjecture)` from the shared bridge `MathlibExt.NumberTheory.AbcConjecture` (byte-identical across the three related PRs) and unpacks it via `.nat`. The conjecture stays a hypothesis, nothing imports `WantedExt`, and the existing abc graph node is preserved.

4. **Metadata.** Description has `Graph: new` then two `Place:` lines. `AbcConjecture` goes to `NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture` (the `WantedExt` abc target). `ErdosPowerfulFromAbc` goes to `NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers | Powerful and k-full numbers` (`KFull`). No generated graph files.
