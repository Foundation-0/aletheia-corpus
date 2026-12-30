# AlphaXiv Draft Outline

## 1. Introduction

Randomized first-order methods for nonconvex optimization face lower bounds
that depend on dimension and smoothness. The hiding-platform construction
gives one such family. We compute its exact sharp suprema.

## 2. The LP class and its walls

Define the hiding-platform LP class. State the universal wall
alpha <= (d+1+beta)/(3+beta). Prove it via a two-step Farkas dual with
explicit prices.

## 3. Sharp suprema at beta = 1

- d = 3: supremum 5/4, inclusive 1249/1000
- d = 4: supremum 3/2, inclusive 100/67
- d = 5: supremum 7/4, inclusive 1000/573
- d = 6: supremum 19508/9849, inclusive 99/50

Each supremum is certified by an explicit Farkas dual and matched by an
explicit chain schedule.

## 4. The d = 6 deficit identity

2 - 19508/9849 = (2/9849) * sum (38, 1118, 364, 1040)_i * (3/4)^i / 12
              = 2 * 95 / 9849

This exact identity proves alpha = 2 is impossible at d = 6 in this class.

## 5. Analytical repairs

Conditioning on the fresh short coordinate on leg 1. Rounded-front
regularity with explicit slope and curvature bounds. Terminal join with
exact rational level counts.

## 6. Formalization

26 theorems in Lean 4.37.1 using only Init. Axiom union exactly
{propext, Classical.choice, Quot.sound}. Two independent Python verifiers
with 52882 and 78113 exact rational checks.

## 7. Scope and limitations

LP class wall, not a minimax upper bound. Necessity relies on explicit
charging assumptions.
