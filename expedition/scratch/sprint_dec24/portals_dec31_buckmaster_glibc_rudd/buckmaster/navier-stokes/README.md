# Finite-time blow-up for the Navier–Stokes equations

This repository holds the paper *Finite-time blow-up for the Navier–Stokes equations* by L. Alpöge and
T. Buckmaster, the Lean 4 formalization that accompanies it, and the program that verifies the certificate.

## Contents

- `paper/finite-time-blow-up-navier-stokes.pdf`: the paper (89 pages, version of 31 December 2026).
- `lean/`: the Lean package (Lean v4.33.1 with Mathlib, at the revision pinned in `lean/lakefile.toml`).
  - `lean/README.md` explains how the formal statements relate to Theorem 1.1, Theorem 7.1, Corollary 7.2
    and Appendix B of the paper, and where the formal proofs differ from the proofs of the paper.
  - `lean/NOTICE` says in words what each statement file contains and what is proved.
- `certificate/`: the program `nsorbit`, which verifies the certificate with rigorous error bounds (Python and CUDA).
  - `certificate/README.md` explains what the program needs, how to run it and what each stage does.

## The Lean package

The statement files at the top of `lean/` give the definitions and state the theorems with `sorry` in
place of their proofs; `Solution.lean` proves them from the library `lean/Breakdown/`. Each
`comparator*.json` pairs a statement file with `Solution.lean`, names the theorems whose statements must agree,
and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`.

To build, from `lean/`:

```bash
lake exe cache get
```

```bash
lake build
```

The library is large (about 2,270 files and 600,000 lines), and a full build needs a great deal of memory and
time.

## The verification program

The program in `certificate/` checks the inequalities of Appendix B for the certificate of the paper. The SHA-256
of the list of its data files is `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`. The program uses interval arithmetic: double precision and pairs of double precision numbers on graphics cards, and
the Arb library through FLINT, with 200 bits in the final step. A complete run on eight NVIDIA H200 cards ended
with PASS.

The version here is the one of that run. The SHA-256 of the sorted list of the SHA-256 values of its 153 source
files, one per line, is `975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142`. It can be computed in
`certificate/nsorbit`:

```bash
find . -type f \( -name '*.py' -o -name '*.cu' -o -name '*.cuh' \) | xargs shasum -a 256 | cut -c1-64 | LC_ALL=C sort | shasum -a 256
```

`certificate/README.md` also describes a separate audit program in a folder `AUDIT`, which inspects the files of a
finished run. It is not needed to run the verification and is not included.

A function-by-function audit of the program is at
https://github.com/tristanbuckmaster/navier-stokes-certificate-audit.

## What is not here

The formalization contains no data. The data of the certificate (about 1.4 TB) is at
https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate.
The numerical verification is not part of the formalization. The source of the paper is not in this repository.

## State of the Lean text

The package is the one of the paper's working repository, with one patch of 20 November 2026 applied to the
cell-layer statements and to the library proofs that depend on them: the weight of one bound becomes
$(|m|+\tfrac12)^2$ in place of $m^2+\tfrac14$, one constant of a cell may be zero, and the set of the harmonics
of the model in a cell is restricted to those that do not vanish there. Appendix B of the paper states the
conditions in this patched form. The patched package was not rebuilt when this repository was assembled.
