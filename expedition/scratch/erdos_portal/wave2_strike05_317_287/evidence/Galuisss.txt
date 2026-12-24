# An explicit bound on the largest denominator of any counterexample to Erdős Problem 287

*Denominator gaps in Egyptian fractions: a finite reduction for Erdős Problem #287*

Suppose the reciprocals of two or more distinct integer denominators greater than one sum to one. Let $M$ be the largest denominator. If $M \ge M_0$, the theorem `Erdos287.erdos_287_large` gives two successive denominators in increasing order whose difference is at least three.

The explicit bound is

$$
k = 145 \cdot 2^{400\,000\,000\,000}, \qquad M_0 = 2^{2^{4096 k^{10}}}.
$$

The entry point is [`Erdos287/ClassicalDI/Main.lean`](Erdos287/ClassicalDI/Main.lean); the statement and threshold are in [`Goal.lean`](Erdos287/ClassicalDI/Goal.lean) and [`Parameters.lean`](Erdos287/ClassicalDI/Parameters.lean). The proof uses classical Deshouillers–Iwaniec estimates and Selberg's 3/16 bound. Its axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

Install [elan](https://github.com/leanprover/elan), then run:

```sh
./build.sh
```

This downloads the mathlib cache, builds the proof, and prints the axiom audit. The pinned toolchain is Lean **4.35.0**. The compact GRH proof is included in [`vendor/grh-compact`](vendor/grh-compact), with its source revision recorded in [`UPSTREAM`](vendor/grh-compact/UPSTREAM). Mathlib is the external dependency; its revision and those of its dependencies are pinned in `lake-manifest.json`. Subsequent builds reuse `.lake`:

```sh
lake build
lake env lean Erdos287/ClassicalDI/FinalAudit.lean
```

The repository contains the transitive source dependencies of the final theorem and its audit. Code is distributed under Apache 2.0; third-party copyright headers, licenses, and notices are retained alongside the relevant sources.
