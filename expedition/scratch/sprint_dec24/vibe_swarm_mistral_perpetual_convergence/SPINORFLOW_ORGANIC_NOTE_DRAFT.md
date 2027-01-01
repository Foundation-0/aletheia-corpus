# Spinorflow Organic Note Draft

Status: local draft for PI review. Not posted to any third-party repository.

## Purpose

The spinorflow repository carries two source comments that its own issue tracker has falsified with exact counterexamples. This note explains how an exact algebraic stability condition from a separate line of work supplies a principled replacement for those stale heuristic bounds.

## The stale comments

The file ctrl_spec.h states a sphere denominator bound of at least 1/4 at line 56 and a permanent trapping ball below 0.9178 at lines 64 and 2625-2626. The device helper repeats the trapping claim at ctrl_gpu_evaluator.cuh lines 266-273.

Issue 1 in the same repository provides exact counterexamples. The sphere denominator can be 2401/10000, which is below 1/4. The sharp bound is d >= (a - ||p||)^2 >= 1/16. The Poincare recurrence exceeds 0.9178 at step seven.

## The exact stability condition

A separate study of one-way active channel capacity expansion proves an exact algebraic condition for a lower-triangular operator A = [[r_old, 0], [S, r_new]]. The Gram matrix G = I - A^T A is positive definite, which is equivalent to the operator norm staying below one, if and only if three conditions hold: |r_old| < 1, |r_new| < 1, and S^2 < (1 - r_old^2)(1 - r_new^2).

The determinant identity is exact: det(G) = (1 - r_old^2)(1 - r_new^2) - S^2. At equality the determinant vanishes and the matrix is positive semidefinite but not positive definite. The safe set is open.

## Why this matters for spinorflow

The spinorflow counterexamples show that heuristic bounds stated as constants in source comments can fail on exact rational inputs. The stability condition above shows what a principled bound looks like: it is derived from the operator structure, it is tight (equality gives the boundary), and it degrades gracefully (when r_old approaches 1, the allowed shear S must approach 0).

Trap 1 in the same study makes this concrete. When r_old = 1, the ceiling (1 - r_old^2)(1 - r_new^2) = 0, so no nonzero shear is safe. The old block retains its error permanently. When S = 0 the new channel never activates. Either branch stalls co-adaptation.

Trap 5 shows the complementary failure. If the recalibration window closes before the gain sequence crosses its threshold, the new channel never wakes even when the initial shear is order one.

## Proposed action

The spinorflow source comments at ctrl_spec.h lines 56, 64, and 2625-2626, and at ctrl_gpu_evaluator.cuh lines 266-273, should be reviewed against the exact counterexamples in issue 1. Any replacement bound should be derived from the operator structure rather than stated as a constant, following the pattern of the exact stability condition above.

This note is a draft for PI review. No third-party post has been made.
