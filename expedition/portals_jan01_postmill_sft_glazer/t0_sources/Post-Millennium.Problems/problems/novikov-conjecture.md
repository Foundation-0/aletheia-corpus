# Novikov Conjecture

## Statement

For any closed oriented manifold $M$ and any continuous map $f : M \to B\pi$ into the classifying space of a discrete group $\pi$, the higher signatures
$$\operatorname{sig}_x(M, f) = \langle L(M) \cup f^*(x), [M] \rangle$$
are homotopy invariants of $(M, f)$ for every cohomology class $x \in H^*(B\pi; \mathbb{Q})$.

## Why It Matters

Generalizes the Hirzebruch signature theorem and homotopy invariance of the ordinary signature to non-simply-connected manifolds; central to surgery theory and $K$-theory of group $C^*$-algebras.

## Current State

**Statement shape formalised** (`HigherSignatureModel`, `NovikovConjecture`, and `novikov_implies_signature_homotopy_invariant` in `NovikovConjecture.lean`, with `CohomologyClass`, `ClassifyingMap`, `higherSig`, `isHomotopyEquiv`, and `signature` as model parameters, `sorry`-free).

## What Would Have to Be True to Finish

A formalisation of the statement (and/or Novikov additivity of the signature), plus a refereed, human-readable proof accepted by experts.

## Lean File

[`PostMillenniumProblems/Topology/NovikovConjecture.lean`](../PostMillenniumProblems/Topology/NovikovConjecture.lean)
