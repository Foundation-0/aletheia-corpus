# An audit of the numerics of the certificate program

The paper *Finite-time blow-up for the Navier–Stokes equations* by Levent Alpöge and Tristan Buckmaster rests in part on a certificate: a finite set of data together with inequalities that are verified by computer. This repository audits the numerical part of the program that verifies them.

The program is written in Python and CUDA. It consists of 153 source files, and its package name is `nsorbit`. It is published in the folder `certificate/` of the authors' repository <https://github.com/tristanbuckmaster/navier-stokes>, next to the Lean formalization of the paper. Its source is not part of the present repository.

## What the audit is

The program computes in rounded arithmetic. The audit asks, function by function, whether each computed number is what the next step takes it to be: an enclosure, an upper bound, or a lower bound of an exact quantity, with all rounding included.

- For each source file that computes with rounded numbers, or carries a step on which a bound rests, there is a **page** (`.md`). It states the mathematics, the assumptions on the input, the conclusions on the output, and the rounding analysis.
- Where a function rounds, returns a bound, or carries an identity or inequality on which a bound rests, there is in most cases also a **Lean 4 file** (`.lean`) beside the page. It contains a model of the algorithm and proofs of its error bounds.
- A few arguments belong to no single source file. They have their own pages (for example, that the matrices of the cells lie below the exact quadratic form).

Two notions are kept apart. A **Lean proof** is a theorem checked by Lean. A **proof on the page** is a written argument that no machine has checked.

## What the audit is not

- **It is not an end-to-end formal proof.** It is an additional check of the computation.
- **It does not prove that the final inequalities imply the theorem.** That implication belongs to the paper and to its Lean formalization. How the two fit together is described [below](#from-the-program-to-the-theorem).
- **Lean does not see the Python or CUDA source.** The Lean models were written from the source and compared with it by reading. Lean checks the proofs about the models, not that the models agree with the code.
- **Lean theorems are relative to their hypotheses.** That the program and its data satisfy a hypothesis is shown on a page, unless a further Lean theorem supplies it. For some functions only one step has a Lean proof, and the rest is proved on the page.
- **Glue is outside the audit.** Glue means file handling, naming, scheduling, processes, streams and buffers. What is taken for granted about it is listed with the assumptions.
- **Hardware, compiler and libraries are assumed to behave as stated** in [ASSUMPTIONS.md](ASSUMPTIONS.md). Some of these statements rest on documents, some on library source code, some on tests or measurements. The table says which.
- **It covers one program and one data set.** Several limits that the program does not test itself were checked on the data of the certificate. For other data they must be checked again. The data are not part of this repository.

Two parts of the graphics card software come without a guaranteed error bound: the mathematical functions of CUDA and the matrix library cuBLAS. [CUDA.md](CUDA.md) explains the problem and how it was addressed.

## What a reader can check in ten minutes

1. **One function, from the formula to the theorem.** The [example below](#one-example) needs no installation.
2. **The assumptions.** [ASSUMPTIONS.md](ASSUMPTIONS.md) is one table. Everything the audit takes for granted about machine and libraries is in it.
3. **The limits.** [LIMITS.md](LIMITS.md) lists the conditions that the program does not test, and the steps that have a written proof only.
4. **The state of every function.** Run `./check` (about one minute, Python 3 without further packages). It compares the list of functions, the pages and the Lean files, and writes the tables [FUNCTIONS.md](FUNCTIONS.md) and [LEAN_SCOPE.md](LEAN_SCOPE.md).

The Lean build takes much longer and is not part of the ten minutes.

## One example

The program often needs a number that is certainly not larger than a difference a − b, although it computes in rounded arithmetic. The function `lower_difference` in the source file `nsorbit/cells/budgets.py` (lines 35–37) returns such a number. It subtracts a small margin.

**The source file.** For doubles a and b the function computes

    r = (a − b) − 10⁻¹¹ · (|a| + |b|),

where every operation, and the constant 10⁻¹¹, is rounded to the nearest double.

**The page**, [Audit/cells/budgets.md](Audit/cells/budgets.md), section `lower_difference`. With u = 2⁻⁵³ it states:

- *Assumes.* a and b are doubles, and nothing else.
- *Concludes.* r is never +∞. If r is a number, then r ≤ a − b exactly. If moreover |a| + |b| ≥ 2⁻¹⁰²², then even r ≤ a − b − 90000u·(|a| + |b|).
- *Why.* The rounded difference is wrong by at most u(|a| + |b|), and the last rounding costs at most 2u(|a| + |b|). The margin is about 90071u(|a| + |b|), so it pays for both, with a large margin. The page also treats very small numbers and overflow.
- *Used by.* The lines of the program that rely on this.

**The Lean file**, [Audit/cells/budgets.lean](Audit/cells/budgets.lean). The definition follows the formula step by step:

```lean
noncomputable def lower_difference (M : ArithModel) (a b : Float64Val) : Float64Val :=
  M.sub_rn (M.sub_rn a b) (M.mul_rn (lit M (1 / 10 ^ 11)) (M.add_rn a.abs b.abs))
```

Here `M` is any arithmetic that rounds as the IEEE 754 standard says, `sub_rn` is subtraction rounded to nearest, and `lit` turns a decimal constant into a double. The theorem is the conclusion of the page:

```lean
theorem lower_difference.contract (M : ArithModel) (a b : Float64Val) :
    lower_difference M a b ≠ .posInf ∧
    ((lower_difference M a b).IsFin → a.IsFin ∧ b.IsFin ∧ (lower_difference M a b).val ≤ a.val - b.val ∧
      (2 ^ (-1022 : ℤ) ≤ |a.val| + |b.val| →
        (lower_difference M a b).val ≤ a.val - b.val - 90000 * u * (|a.val| + |b.val|))) ∧
    (a = .nan ∨ b = .nan → lower_difference M a b = .nan)
```

`x.IsFin` says that x is a finite number, and `x.val` is its exact value.

**What is checked by whom.** Lean checks that the theorem follows from the definition. A reader has to check that the definition agrees with the three lines of the source file, that the theorem says what the page says, and that the callers use no more than this.

**A trial.** The following lines evaluate the formula and compare with exact fractions. They print `True`.

```python
from fractions import Fraction
a, b = 1/3, 0.1
r = (a - b) - 1e-11 * (abs(a) + abs(b))
print(Fraction(r) <= Fraction(a) - Fraction(b))
```

## How to read the other entries

Each function that matters has a section on its page with these parts.

- **Assumes**: what the input must satisfy, each item with its supplier (a test in the program, the conclusion of another function, a check of the data, a standing assumption, or a later test).
- **Concludes**: what is then true of the output, with rounding included.
- **Computes** and **Why**: the operations and the argument.
- **In Lean**: the name of the theorem, if there is one, and what it does not cover.
- **Open**: limits of the statement.

Some parts are left out where there is nothing to say. `Audit/Common/Words.md` defines the recurring words (ball, pair, "encloses", loss of very small numbers).

The theorem about a function `f` is called `f.contract`. In Lean the rounded arithmetic is a variable of each theorem, and a library function is "any result that its documentation allows". The library facts are hypotheses, not axioms.

## From the program to the theorem

The audit ends with the statement of what a successful run of the program proves ([RESULTS.md](RESULTS.md)). The paper starts from a certificate: approximate profiles with finitely many parameters, inequalities, and one estimate for all perturbations (Section 7 of the paper; `IsExtendedCertificate` in its Lean formalization). Theorem 7.1 of the paper, and `extended_certificate_orbit` in Lean, lead from there to a solution.

The two sides were compared hypothesis by hypothesis, by reading. For each hypothesis of the certificate a supplier was found.

- **Numerical inequalities.** The hypotheses on the size of the residual, on the distance between the profile and its simpler model, on smallness, and on the parameters and adjoint fields match the last tests of the program term by term, some after an elementary step.
- **The coercive estimate** (7.18) is not a line of the program. The program verifies conditions on matrices, cells and a count of negative directions. Appendix B of the paper derives the estimate from such conditions (Lemmas B.2 and B.7, Propositions B.1, B.4 and B.8). The full proofs of Propositions B.1 and B.4 are not in the paper; they are in its Lean formalization.
- **Symmetry, regularity and decay** come from the class of perturbations in the theorem and from the form of the data, not from a numerical test.

Limits of this comparison:

- The conditions that the program tests differ in form from those of Appendix B: unknowns inside a cell, and their multipliers, are eliminated by a bound for the Schur complement and are not counted on either side. This only lowers the quadratic form, and the derivation of the paper goes through unchanged. But no Lean theorem says that a successful run implies the formal condition `CellSystemCondition`. This link is an argument on paper.
- The error terms in the coefficients of the quadratic form, and the formal conditions on the normalization of the pressure, on the identification of unknowns and on the patches at z = 0, are not printed in the paper. They were not matched one by one with lines of the program.

## Layout

| path | content |
|---|---|
| [RESULTS.md](RESULTS.md) | what the audit establishes, stage by stage |
| [CUDA.md](CUDA.md) | the CUDA functions and the matrix library |
| [ASSUMPTIONS.md](ASSUMPTIONS.md) | the standing assumptions |
| [LIMITS.md](LIMITS.md) | conditions on the data that the program does not test, steps proved on the page only |
| [FUNCTIONS.md](FUNCTIONS.md) | the state of the functions that do numerics, without glue and without those planned without Lean (written by `check`) |
| [LEAN_SCOPE.md](LEAN_SCOPE.md) | which functions get Lean, and what is proved of each (written by `check`) |
| [PROGRAM_FILES.md](PROGRAM_FILES.md) | the 153 source files of the program |
| `Audit/<path>.md`, `Audit/<path>.lean` | page and Lean file for the source file `nsorbit/<path>.py` (or `.cu`, `.cuh`) |
| `Audit/Common/` | shared definitions, shared theorems, the full list of assumptions and their sources |
| `Support/` | supporting Lean lemmas that the files under `Audit/` import |
| `checks/` | [the test of the cuBLAS products](checks/cublas/README.md) on the card with its proof; [the test of the mathematical functions](checks/functions/README.md) with its proofs; [the checker of the products in ball arithmetic](checks/cublas_arb/README.md); `moduli_plans.py` (tables of moduli); `run_numbers.py` (sizes in the data). They need the program, its data, or both |
| `check`, `functions.json`, `shared.json`, `reviewed.json` | the script that compares list, pages and Lean files, and its data |
| `lakefile.toml`, `lean-toolchain` | the Lean package |

Two folders with the name `checks` must not be confused. A path such as `checks/clauses.py` on a page names a source file of the program, `nsorbit/checks/clauses.py`. The folder `checks/` of this repository holds the programs named in the table, their descriptions, and a few records, such as the output of `run_numbers.py` on the data of the certified run (`checks/records/`). The full recorded outputs of the tests on the card and in ball arithmetic are not included.

Comments in the Lean files give some supporting lemmas a label of the form RND-n. The lemma then stands in a file of `Support/` whose name contains the same number. A label without such a file names a lemma that is not used and not included.

## Running the script `check`

```bash
./check
```

It reads text only. It compares `functions.json` with the pages and the Lean files, reports Lean files that contain `sorry`, `axiom` or similar words, and writes `FUNCTIONS.md` and `LEAN_SCOPE.md` anew. It lists what does not fit together and then ends with exit code 1; a planned theorem that does not exist yet is also in this list. It does not run Lean, and it cannot see whether a Lean definition agrees with the program.

With the source of the program at hand,

```bash
./check --program PATH/TO/nsorbit
```

also compares the checksum below, the names and line numbers of all functions, and the lines cited on the pages.

The file `reviewed.json` records which entries had a second reading, in which the Lean definition was compared with the source. Such a mark becomes void as soon as the section of the page or the Lean text changes.

## Building the Lean files

The package uses Lean 4.33.1 and Mathlib at the revision pinned in `lakefile.toml`.

```bash
lake exe cache get
lake build
```

The build needs a machine with enough main memory: the compiler needs more than 8 GB for the largest file, `Audit/holds/covers.lean`, alone.

A successful build checks the Lean proofs. It does not check the pages, and it does not compare the models with the program. The files print the axioms on which their main theorems depend. Only the three standard axioms of Lean should appear: `propext`, `Classical.choice` and `Quot.sound`.

On 31 December 2026 all files compiled without errors (9,512 build steps, most of them Mathlib). No proof is left open with `sorry`, and only the three standard axioms appeared.

## The program that was audited

The checksum of the 153 source files is

    975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142

It is the SHA-256 of the sorted list of the SHA-256 values of the files, one per line. Run inside the folder `nsorbit`:

```bash
find . -type f \( -name '*.py' -o -name '*.cu' -o -name '*.cuh' \) | xargs shasum -a 256 | cut -c1-64 | LC_ALL=C sort | shasum -a 256
```

This is the version in the folder `certificate/`. It is also the program of the computation whose library calls were checked ([CUDA.md](CUDA.md)). That computation used the full data of the certificate and ended with PASS. The pages call it *the certified run*.

The data of the certificate are identified by the digest

    3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5

It is the SHA-256 of the file `SHA256SUMS` of the data folder, which lists the SHA-256 values of all other files of that folder.

## Results

| | whole statement in Lean | one step in Lean, the rest on the page | all |
|---|---|---|---|
| functions chosen for Lean | 274 | 120 | 394 |
| shared theorems (belonging to no source file) | 27 | – | 27 |

The first two columns count entries with a Lean theorem and a second reading. (A second reading is a separate comparison of the page and the Lean statement with the program, made after they were written. It is not a referee report.) Some of these theorems still leave a point outside Lean, or use another function through a placeholder ("any result that its contract allows"); [FUNCTIONS.md](FUNCTIONS.md) marks them, and each page says under *In Lean* what a theorem leaves out. The other functions of the program that matter have a proof on the page, or are exact and need only reading. How the functions were chosen is explained in [LEAN_SCOPE.md](LEAN_SCOPE.md); what is established is described in [RESULTS.md](RESULTS.md).
