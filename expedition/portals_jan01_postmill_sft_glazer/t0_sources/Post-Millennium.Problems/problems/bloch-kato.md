# Bloch–Kato Conjecture

Source: <https://johncarlosbaez.wordpress.com/2026/12/26/post-millennium-problem-2/>

## Statement

For every smooth projective variety $X$ over $\mathbb{Q}$, every $k \ge 0$, and every integer $n$, prove that the $L$-function $L(H^k(X), s)$ has order of vanishing at $s = n$ matching the rank of the corresponding motivic cohomology group, together with the Bloch–Kato leading-coefficient formula (Tamagawa number formula).

## Why It Matters

Successor to the Birch and Swinnerton-Dyer Conjecture, generalising it from elliptic curves to arbitrary smooth projective varieties over $\mathbb{Q}$.

## Current State

**Statement shape formalised** (`BlochKatoModel`, `BlochKatoRankConjecture`, and `BlochKatoLeadingCoeffConjecture` in `BlochKato.lean`, `sorry`-free; core motivic L-function, rank, and Tamagawa data are model parameters).

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts (per Baez's rules), together with any Lean 4 formalization.

## Lean File

[`PostMillenniumProblems/NumberTheory/BlochKato.lean`](../PostMillenniumProblems/NumberTheory/BlochKato.lean)
