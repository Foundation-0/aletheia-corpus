# KrawtchoukZero upgrade receipt

- Lean 4.37.1, Init-only theorem modules. 101 source theorems, up from 36. The audit checked 344 theorem constants among 412 package constants.

- The upgrade proves exact duality and symmetries, the offset 0, 1 and 2 results, all terms of the offset 3, 4, 5, 6 and 8 families, and the offset-seven Thue reduction.

- The offset-three formula uses a positive index. The all-natural theorem shifts that index by one because the original index zero gives coefficient 1.

- Resource-guarded `lake build --wfail` RC 0. Resource-guarded `leanchecker --fresh KrawtchoukZero` RC 0.

- Strict `AxiomAudit.lean` RC 1. Observed axioms were `propext`, `Quot.sound` and `Classical.choice`. Lean 4.37.1 arithmetic tactics and gcd lemmas bring in choice through 60 source theorems.

- The three-axiom audit RC was 0. The audit found zero `sorryAx` or other axioms.

- T1 returned `[0, 13]` for `x(x-13)` on `[0,14]`. Each of `-I -B`, `-I -O -B` and `-I -B -W error` passed with `PYTHONDONTWRITEBYTECODE=1` and zero bare asserts.

- Each mode found zero counterexamples in the 1,673,711-triple oracle box, the 95,744-pair root grid, and the 49,992-pair degree-eight grid. The companion checker also found zero across the larger README scan bounds.

- External PARI/GP 2.19.1 enumerated the divisors of 23296 and recovered exactly `(2,47,21)` and `(3,14,5)` in the ordered domain.

- README apros gate RC 0, 0 failures, 0 warnings, 0 em dashes, 0 host paths, usernames or internal IDs.

- Removed `.lake/` and Python caches before hashing. `SHA256SUMS` has 20 entries. Strict verification RC 0.

- SHA-256 of `SHA256SUMS` is `f07f9239e1e0fd44b625ab202df6e7f11ea8aabca668c769b17ef922c20edcdc`.
