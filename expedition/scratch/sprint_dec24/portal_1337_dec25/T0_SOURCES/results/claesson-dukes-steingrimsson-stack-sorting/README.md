# Claesson–Dukes–Steingrímsson’s stack-sorting conjecture

**Proved by exact computation.** For every $n\ge8$, the number of permutations of length $n$ sorted by at most $n-5$ passes through West’s stack is

```math
\frac{(n-5)!}{60}\bigl(60n^5-600n^4+506n^3+11241n^2-38369n+34236\bigr).
```

This proves [Conjecture 2.4](https://arxiv.org/abs/0812.0143v2) in *Permutations Sortable by n − 4 Passes Through a Stack*. The proof reduces the count at every order to eleven marked values, at most six constrained unmarked entries, and an exact polynomial identity.

- [Complete proof and coefficient table](PROOF.md)
- [Review, prior work and attribution](AUDIT.md)
- [Reproduce the enumeration, arithmetic and base cases](verify.ps1)

**Lean status:** not formalized in the shared package.

## External Lean proof of the mission goal

[Exact formula at every order n≥8](../../integrations/prove2me/missions/claesson-dukes-steingrimsson-stack-sorting/goal.lean) · [Lean proof](../../integrations/mission-proofs/count_at_most_n_minus_five.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the form with at most n − 5 passes. The exact-depth form is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
