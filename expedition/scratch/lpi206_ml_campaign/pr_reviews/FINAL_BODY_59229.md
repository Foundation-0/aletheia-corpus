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
