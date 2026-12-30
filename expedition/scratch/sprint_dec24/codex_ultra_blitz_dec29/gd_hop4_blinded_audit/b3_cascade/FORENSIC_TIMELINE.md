# Forensic Timeline

## What happened

A lower-bound construction for randomized first-order nonconvex optimization
claimed a rate of alpha = 2 at dimension d = 6. Exact rational arithmetic
shows the supremum in this LP class is 19508/9849, strictly below 2. The gap
is exactly 2 * 95 / 9849, certified by an 18-price Farkas dual.

## Key events

1. The original construction conditioned on the wrong coordinate on leg 1.
   Two different remaining long lengths produced the same observed center,
   making the gradient estimate ambiguous. The repair conditions first on
   the fresh short coordinate.

2. The rounded-front regularity argument needed explicit slope and curvature
   bounds. These are now stated as exact rational inequalities and checked
   by the verifier.

3. The terminal join between the last block and the terminal tree required
   exact rational level counts. These are formalized in Lean.

4. The necessity direction needed explicit volume, coverage, escape, and
   terminal charging assumptions. These are now stated in the verifier
   rather than left implicit.

## Verification

Two independent Python verifiers run 52882 and 78113 exact rational checks.
The second rejects all 50 adversarial mutations. Twenty-six Lean 4.37.1
theorems formalize the wall certificates with axiom union exactly
{propext, Classical.choice, Quot.sound}.
