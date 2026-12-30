# Palomar Entry Draft

## Title

Sharp walls for hiding-platform lower bounds in nonconvex optimization

## Abstract

We prove sharp suprema for the hiding-platform construction of Zhou, Liu,
and Suzuki in dimensions 3 through 6. At beta = 1 the suprema are 5/4, 3/2,
7/4, and 19508/9849 respectively. A universal wall
alpha <= (d+1+beta)/(3+beta) holds for all d >= 3 and beta in (0,1].
At d = 6 the exact supremum 19508/9849 sits strictly below 2, certified by
an exact 95-unit slab deficit identity. All claims are backed by exact
rational arithmetic in two independent verifiers and by 26 theorems
formalized in Lean 4.37.1.

## What is new

The d = 6 supremum 19508/9849 is new. The inclusive value 99/50 = 1.98 is
attained outright, which means the supremum is not just a limit but is
approached by explicit finite schedules. The universal wall formula
(d+1+beta)/(3+beta) unifies the per-dimension results.

## What is not claimed

These are walls for the hiding-platform LP class. They are not minimax upper
bounds against arbitrary lower-bound constructions. The necessity direction
relies on explicit charging assumptions stated in the verifiers.

## Reproducibility

All artifacts are in the linked repository study directory. Two Python
verifiers run 52882 and 78113 exact checks. The Lean formalization uses only
Init and its axiom union is exactly {propext, Classical.choice, Quot.sound}.
