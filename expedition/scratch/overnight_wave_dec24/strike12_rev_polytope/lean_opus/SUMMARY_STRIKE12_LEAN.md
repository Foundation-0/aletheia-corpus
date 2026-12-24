# Reversible-mixture polytope: Lean 4 formalization summary

- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/27 (OPEN, MERGEABLE, all CI checks pass; CI does not build this Lean project)
- Commit: `127a13964624d1bd1f0729232217a2a0c90a5a0c` on `feat/reversible-mixture-polytope-lean`
- Counts (pinned in `Audit.lean`): 353 theorems, 90 definitions, 1841 declarations (incl. generated), 13 modules
- Axioms: only `propext`, `Classical.choice`, `Quot.sound`; 0 `sorry`, 0 `native_decide`, 0 warnings (warnings are errors)
- Fresh clone of the pushed commit: `sha256sum -c` PASS (20 files), `lake build` RC 0, `leanchecker --fresh RevPolytope` RC 0, `Audit.lean` RC 0, 39 existing Python tests pass
- `leanchecker` must run as `lake env leanchecker ...`; the bare command cannot find the compiled modules
- Planted faults, 10/10 caught, clean control passes. Build: `sorry`, triangle polynomial, 4/7 -> 4/6, 15/4 -> 3, separating entry, 2451 -> 2450, quartic 27 -> 28, sextic 3s -> 4s. Audit: custom axiom, `native_decide`

## Proved
- Barrier for every N with equality cases; strict for cycles and strong orientations with S >= 0; height witness error N/K
- F_N = cl(conv(R_N)) = T_N for every N; extreme points are exactly the forestal maps (4, 25, 218, 2451 for N = 2..5)
- T_N = C_N iff N <= 3; separation 15/4 > 3 for every N >= 4; 11 irredundant inequalities at N = 3; half-weight triangle obstruction
- C_3, C_4, C_5: every table entry; two-term law for every k; m < k leaves a gap; approach to 1 - 1/k iff m >= k

## Tightenings found
- Two-term law, closed form for every k (n = k-1): root in (1/2,1) of n^n b (2b-1)^(n-1) = (n-1)^(n-1) (1-b)^n
- For k + 2 <= 2m <= 2k the value is exactly 1 - 1/m (previously only a lower bound for k > 5)
- C_5, three terms: excess simplifies to s^2 (1 + 2 s^3)/3 at the root, with a calculus-free upper bound
- Explicit two-term triangle average 1189000492000985/2174001681001477 > 204/373, all arrow weights positive

## Not proved, and process notes
- Irredundancy of the strong 4- and 5-vertex tournament inequalities (stated in README); values for other k > 5 with 3 <= m, 2m < k + 2 are only reduced to an explicit maximization
- The previous session's build was already green, but the triangle, C_4, C_5, separation and small-case results were missing and were added here
- No tool attribution in commit or PR (hygiene rule). The /tmp "worktree" was a standalone clone, so it was deleted directly after confirming all commits are on the remote
