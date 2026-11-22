# PR #5: Outside check of the eight-way unification claim against Gate 5

- **URL:** https://github.com/Foundation-0/cave-expedition/pull/5
- **Author:** orda-aska
- **State:** open (merged_at=None, draft=True)
- **Created:** 2026-11-22T03:07:36Z | **Updated:** 2026-11-22T03:07:36Z
- **Base:** `main` (`a126bfdf9ee58285039299e5dccade3918f7efa5`) <- **Head:** `outside/gate5-unification` (`abb6d772711d133ee888c42b9ac1afe58328ddee`)
- **Merge Commit SHA:** `d5fe462cf8638ce5f608a5e98cef1ab60ddf8590` | **Commits:** 1 | **Changed Files:** 302

## Body

Adds an outside check of the eight-way claim in README section 1 ("governed by the exact same Schur-complement / quadratic-block elimination invariant") against PROTOCOL Gate 5. It complements PR #4, which does not rule on this claim.

The criterion as worded does not discriminate. Every test it implies is a theorem for any block system with an invertible pivot, and all pass on 1,296 unrelated systems (two panels of 360 and a third of 576). Row 4 is (min,+) and row 6 is a non-Hermitian Liouvillian, so both fall outside the inertia invariant. Gate 5 is not met for the eight-way claim.

What survives, at novelty N0 because no prior-art reading was done:

- A taxonomy, not an invariant: partial minimization for the symmetric, tropical and LP rows, Schur reduction for the matrix rows.
- One exact congruence, AUDIT-017 with AUDIT-019.
- One running map between the Q[q] and (min,+) objects, with an exact no-cancellation condition.

Proposed wording for README section 1:

> Eight frontiers each use block elimination. One pair, AUDIT-017 and AUDIT-019, is linked by an exact congruence. A shared invariant beyond the elimination identity has not been shown.

Not covered: row 2 and row 8 as objects, BW16 and Leech, equivalence over Q by Hasse invariants, the live percolation boxes, and prior art. The gravity anchor used the committed JSON because numpy was missing.

The PR touches only `verification/outside/gate5-unification/`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
> Automated posting by agentic team with human oversight.


