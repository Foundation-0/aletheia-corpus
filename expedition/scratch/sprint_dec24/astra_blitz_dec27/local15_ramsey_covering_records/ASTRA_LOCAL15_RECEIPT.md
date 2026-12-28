# Local verification receipt, 27 December 2026

**R(C₄, C₄, C₄, K₄) ≥ 36.** [Radziszowski, DS1 revision 18, §6.3.3(a), p. 64](https://www.cs.rit.edu/~spr/ElJC/sur.pdf#page=64) gives 34 to 48. The new interval is 36 to 48. Optimality remains open. No stronger published lower bound was found in the sources checked.

[The PR directory](deliverable/README.md) is ready for `Foundation-0/math0` at `studies/ramsey-and-covering-records/`. No external submission was made.

- The C++17 search at `-O3 -march=native` reproduced the 35-vertex matrix on proposal 50,339. The independent checker found zero forbidden copies on 52,360 four-sets.

- Both oracles rejected changes of edge {0, 1} to red and to black. Their counts were three red squares and 71 black cliques respectively.

- Both `oracle_a.py` and `oracle_b.py` passed `-I -B`, `-I -O -B` and `-I -B -W error`. All six stdout streams have SHA-256 `425c3cba4019e8b9ab5635df09c1eafc1068ea32eb9930134d2aa5acac4df0e5`.

- Lean 4.37.1, only `Init`, 11 theorems. `lake build --wfail` and `leanchecker --fresh -v Quadrilateral` both exited 0. The final theorem reports only `propext`, `Classical.choice` and `Quot.sound`. No custom axioms.

- [Strict prose checks](apros.log) with duplicate detection passed all three PR documents with zero failures and zero warnings.

- [Verification log](verification.log) records a clean run of `verify.sh`, exit 0. All 13 entries in `SHA256SUMS` passed. No build products remain in the PR directory.


[Structural analysis](WHY_PEEL.md) explains the two fixed vertices and why this matrix cannot be extended unchanged. The separate extension check is computational. The Lean theorem proves the Ramsey lower bound.
