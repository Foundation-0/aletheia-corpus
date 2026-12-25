# Dukes’s parity conjectures for signed involutions

**Proposed affirmative solution to [Conjecture 4.1(iv) and (v)](https://arxiv.org/pdf/math/0412222#page=11).**
Let $`w`$ be a signed permutation whose square is the identity. Count
its inversions in the signed window and add the number of pairs with
negative sum. For every $`n\ge4`$ the counts at even values of this
statistic are unimodal, and so are the counts at odd values. This
holds separately for windows with an even and an odd number of
negative entries.

For ordinary type B length on all signed involutions, one adds the
number of negative entries. Here the odd counts are always unimodal.
The even counts fail precisely at rank six, the counterexample
already found by [Hart and Rowley](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).

## Why the two parities can be controlled

Deleting one or two letters gives a recursion with positive coefficients.
Induction controls the tails but leaves an interval around the middle.
The proof groups terms with the same center and uses Fourier inversion
on this interval. A bound on the number of fixed points controls the
error caused by restricting the parity of their signs.

* [Argument](PROOF.md) including the common recurrence, centering,
  all-rank inequalities and induction.
* [Verification and source audit](VERIFICATION.md) with reproduction
  commands, scope, earlier work and actual checks.
* [Exact initial ranks](check_range.py), [direct signed permutations](check_windows.py),
  [rational bounds](check_bounds.py) and [second implementation](check_differences.cpp).
* [Tracking issue #1684](https://github.com/1337isnot1337/solved-conjectures/issues/1684).

This is a computer-assisted written proof with author checks. No
independent mathematical review.

**Lean status:** full for Conjecture 4.1(iv) and (v). [`DukesSignedInvolutions.lean`](../../lean/Conjectures/DukesSignedInvolutions.lean)
and its submodules prove both parity statements for every $`n\ge4`$, with only
the standard axioms and no assumed theorem. The type B statements are not
formalized. See the [formalization scope](FORMALIZATION.md).
[Research commit](https://github.com/1337isnot1337/solved-conjectures/tree/51d26992644bd8358863842c552fab873db53d90/research/dukes-signed-involutions).
