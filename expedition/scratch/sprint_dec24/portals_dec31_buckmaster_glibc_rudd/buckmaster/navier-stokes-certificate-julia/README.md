# A verification of the Navier–Stokes certificate in Julia (work in progress)

> **Work in progress.** This repository does not yet verify the certificate, and no conclusion should be based on it.
>
> <!-- BEGIN summary -->
> State of 31 December 2026: **328 of 866 conditions** (38 %) are proved on the data of the certificate. Stages 1 to 5 are complete. Stage 6 is partly complete. No condition of stages 7 to 14 is proved.
> <!-- END summary -->
>
> The source code is not in the repository yet. It will be added when it is ready. Until then the repository contains only these pages, and the results reported here cannot be reproduced from it.

The paper *Finite-time blow-up for the Navier–Stokes equations* by Levent Alpöge and Tristan Buckmaster rests in part on a certificate: a finite set of data together with inequalities that are verified by computer. For the paper they are verified by the *certificate program*, which is written in Python and CUDA. This repository is intended for a second program, written in Julia, that verifies the certificate again on the same data.

## Progress

The verification is divided into 14 stages. Together they have to prove a fixed list of conditions, which is taken from the formalization of the paper in the proof assistant Lean. The mathematical terms in the table are explained in [STATUS.md](STATUS.md#terms).

<!-- BEGIN stages -->
| stage | content | status | proved / total |
|---|---|---|---:|
| 1 to 3 | [Mesh, parameters and weight functions](STATUS.md#stages-1-to-3-mesh-parameters-and-weight-functions) | complete | 133 / 133 |
| 4 | [Structure of the stored fields](STATUS.md#stage-4-structure-of-the-stored-fields) | complete | 102 / 102 |
| 5 | [Bounds for the second model](STATUS.md#stage-5-bounds-for-the-second-model) | complete | 55 / 55 |
| 6 | [Coefficients of the quadratic form](STATUS.md#stage-6-coefficients-of-the-quadratic-form) | partly complete | 38 / 52 |
| 7 | [Polynomial models on the cells and pointwise estimates](STATUS.md#stage-7-polynomial-models-on-the-cells-and-pointwise-estimates) | computation in progress | 0 / 55 |
| 8 | [Approximation of the forcing fields and generators](STATUS.md#stage-8-approximation-of-the-forcing-fields-and-generators) | computation in progress | 0 / 14 |
| 9 | [Quadratic form of each cell](STATUS.md#stage-9-quadratic-form-of-each-cell) | implemented, not yet run | 0 / 130 |
| 10 | [Row tests, symmetry plane, unresolved labels and exterior](STATUS.md#stage-10-row-tests-symmetry-plane-unresolved-labels-and-exterior) | computation in progress | 0 / 115 |
| 11 | [Forcing fields and generators](STATUS.md#stage-11-forcing-fields-and-generators) | computation in progress | 0 / 45 |
| 12 | [Residual and adjoint fields](STATUS.md#stage-12-residual-and-adjoint-fields) | computation in progress | 0 / 68 |
| 13 | [Elimination and count of negative directions](STATUS.md#stage-13-elimination-and-count-of-negative-directions) | computation in progress | 0 / 64 |
| 14 | [Final inequalities](STATUS.md#stage-14-final-inequalities) | implemented, not yet run | 0 / 33 |
| | **all** | | **328 / 866** |
<!-- END stages -->

- **Proved / total** counts conditions. A condition is counted as proved only if it is established for the data of the certificate by a run that counts, as defined in [STATUS.md](STATUS.md#when-a-condition-counts-as-proved). All conditions counted so far were established with earlier versions of the program and carried over. This rests in part on a comparison of the earlier with the present program text, which no test confirms ([details](STATUS.md#results-of-earlier-versions)).
- **Complete**: all conditions of the stage are proved in this sense. **Partly complete**: some are.
- **Computation in progress**: no condition is proved yet, but trials or preparatory computations have been made on the data of the certificate.
- **Implemented, not yet run**: the programs are written, but none of them has run on the data of the certificate. Tests used constructed data only.
- Stages 1 to 3 are counted together, because their conditions are not recorded separately.

The number of conditions does not measure the amount of work. The largest computations belong to stages 11 to 13, and none of their conditions is proved.

[STATUS.md](STATUS.md) describes for each stage what it verifies, what has been done and what remains.

## What this repository is not

- **It is not a completed verification.** The stages that are complete do not imply the result of the paper, or any part of it, by themselves.
- **It will not be a formal proof.** The Julia programs test the hypotheses of a theorem that is proved in Lean. Lean does not check the programs, nor that a test implies the condition to which it is assigned.
- **It is an independent implementation, not an independent method.** It shares the data, the mathematical design of the certificate and the Lean statement with the original computation. An error in one of the two programs may be found by comparing them. An error in the common design would be found only where a condition of the Lean statement excludes it.

## How it relates to the paper and to the other repositories

| | what it is | relation to this repository |
|---|---|---|
| Paper and Lean formalization | <https://github.com/tristanbuckmaster/navier-stokes> | The Lean theorem `breakdownOnSpace_of_cell_system_condition` in `lean/CellLayerChallenge.lean` has the hypothesis `CellSystemCondition`. The conditions counted above are the fields of this hypothesis and of the structures that it contains, together with 22 conditions on the base point of the elimination (stage 13), which is the zero perturbation. |
| The certificate program | the package `nsorbit`, written in Python and CUDA, which verifies the certificate for the paper; it is in the folder `certificate/` of the same repository | The Julia package is separate code. It does not call the certificate program, and it runs on ordinary processors (CPUs), without a graphics card. Several parts follow the formulas of the certificate program; other parts use a different method. |
| The audit | <https://github.com/tristanbuckmaster/navier-stokes-certificate-audit> | The audit examines the rounding errors of the certificate program function by function. The present repository does not examine that program. It verifies the conditions again with other code. |

**The data.** Both programs read the same data set, which is at <https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate>. The SHA-256 checksum of its list of files is `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`. It contains the approximate profile, a simpler second model of the profile, adjoint fields, forcing fields, weight functions, a mesh and parameters. It also contains error bounds and approximations made by the certificate program. The Julia package does not take these for granted: it uses them as proposals and tests them with its own bounds. The data are not part of this repository.

**The version of the Lean text.** The list of conditions was made from the file `lean/CellLayerChallenge.lean` with SHA-256 `1f62bd1c177a662a96f1a9c642d839c743f0082d58ab51ab0e13439b64244943`. This is the file in the commit `ad53419de0` of 20 November 2026.

## How the verdict is formed

1. A table assigns to every condition of the Lean statement the program, or programs, that must establish it. For three conditions, two of stage 9 and one of stage 13, the program is not yet part of this version.
2. Each program writes a **receipt**. The receipt records the checksums of the data, of the code and of the settings, the results on which the program relied, and for each condition whether it was proved.
3. A final program reads all receipts. It does not count a receipt whose data, code or settings are not the present ones; the only exception, for results of earlier versions, is described in [STATUS.md](STATUS.md#results-of-earlier-versions). It also does not count receipts that disagree about an object that they share.
4. The verdict is one of three words:

| verdict | meaning |
|---|---|
| YES | every condition is proved, and no run that counts still relies on a check that was assumed instead of carried out and that no condition covers |
| NO | a condition or a check failed in a run that counts |
| NOT YET | neither of the two: something is still open |

As long as a condition in the table above is open, the verdict cannot be YES. The final program proves no condition itself. It collects the results of the other programs and tests that they belong together.

A condition is proved in one of three ways: by a test on the data; by the way in which an object is constructed, with the hypotheses of the construction tested; or by a written lemma whose hypotheses are tested. The numerical tests use exact fractions, ball arithmetic (every number is stored with a bound for its error), or floating-point arithmetic with a proved bound for the rounding error.

## Planned contents

The names are provisional.

| part | content |
|---|---|
| Julia package | the arithmetic, the readers of the data and the verification of the conditions, with tests on constructed data |
| programs of the stages | one or more programs for each stage, the table of conditions, and the final program that forms the verdict |
| pages with proofs | the written lemmas on which the programs rest |
| [STATUS.md](STATUS.md) | the progress in detail |
| `status/` | [`stages.toml`](status/stages.toml), the numbers of all tables, and [`make_status.py`](status/make_status.py), which writes them into the pages |

## What will be needed to run it

Nothing can be run at present except the script for the status tables. The complete verification will need:

- Julia 1.12 and the package Arblib 1.7.0, which gives access to the ball arithmetic of the library FLINT;
- the data of the certificate, of which the programs read more than 100 GB;
- for the large stages, a computer cluster. These computations are divided into portions that run separately.

Neither a graphics card nor Lean is needed. Measured times and memory will be given when the stages are finished.

The status tables are written by

```bash
python3 status/make_status.py
```

(Python 3.11 or later, no further packages). The script refuses to write if the numbers of the stages do not agree with the totals.

## Assumptions in short

A positive verdict will rest on the following points, which no program of this repository checks completely.

- **Processor.** Floating-point arithmetic follows the standard IEEE 754, with rounding to nearest and gradual underflow. Memory and storage return what was written.
- **Julia and its compiler** execute the operations as written. For the bounds of stage 5, the elementary functions of Julia (logarithm, powers and others) are assumed to have a relative error of at most 2⁻⁴⁵, and sine and cosine an absolute error of at most 2⁻⁵⁰. These figures have not been checked.
- **Libraries.** The balls computed by FLINT contain the exact results. Matrix products computed by the BLAS library (a standard library for linear algebra) satisfy the classical error bound for a sum of products. Integers and fractions of arbitrary size are exact.
- **Files.** SHA-256 has no collisions in use, and nobody changes data or programs during a run in a way that the checks do not see. Later programs identify the results of earlier runs of this package by their checksums; for some bounds they do not compute them again.
- **Reading of the Lean statement.** The table that assigns programs to conditions was made by hand. The objects in the Lean statement are built from the data by written rules, not inside Lean.
- **Written proofs.** The lemmas behind the programs are not checked by Lean.
- **The Lean theorem.** Lean, its library Mathlib and the standard axioms of Lean.

A full list will accompany the source code.
