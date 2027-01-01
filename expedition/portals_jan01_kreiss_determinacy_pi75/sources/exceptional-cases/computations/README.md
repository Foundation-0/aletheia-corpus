# Computations

Each numbered directory accompanies one [paper](../papers/). Its guide describes the inputs, commands and expected results. The proofs in papers 02, 07 and 08 are independent of the supplementary calculations here.

## First run

From the repository root, use Python 3.12 with the standard library.

```sh
python3 -B computations/check.py
```

This runs one selected check per paper. Add `-v` to see each program’s output. Keep assertions enabled. The comparison for paper 04 writes to a temporary directory. The last line of a successful run reads `All ten selected checks passed.`

| Paper and guide | What the short check does | Further calculations in the guide |
|---|---|---|
| [01 · Calogero–Moser spaces](01/README.md) | Reconstructs the F₄ zero-Euler fibers from the character table | Family comparisons, Adams operations and cuspidal tests |
| [02 · Symplectic resolutions](02/README.md) | Checks the list of 42 groups, character forms and invariant dimensions | The short check runs the entire supplement |
| [03 · Modular Springer](03/README.md) | Evaluates two character relations on 20 elliptic classes | Recompute the character tables and restrictions with CHEVIE |
| [04 · Demazure saturation](04/README.md) | Compares the two recorded searches on 4,617 tuples | Generate both lists and test the 65 differences in E₈ |
| [05 · Tensor saturation](05/README.md) | Checks frame offsets and totals, then hashes the included frame | Verify its 132,157 records, reconstruct the E₆ Hilbert basis or regenerate the E₇ enumeration |
| [06 · Coadjoint varieties](06/README.md) | Compares 138 coefficients with Appendix B and checks 2,661 graphs | Ext groups, generation certificates and periodicity |
| [07 · Fake projective planes](07/README.md) | Checks the partition into 50 conjugate pairs and the character sums for pair 45 | The short check runs the entire supplement |
| [08 · Serre II](08/README.md) | Computes two E₇ restrictions and the root systems perpendicular to three chosen roots | The short check runs the entire supplement |
| [09 · Deligne–Simpson](09/README.md) | Checks centralizer dimensions for the 18 local systems | Search for Levi representatives and compare root lengths |
| [10 · Restricted Q-systems](10/README.md) | Generates the positive roots and checks the highest roots | Verify the interval calculations through level 800 and the uniform estimates above 800 |

## Reproducing a calculation

Run each command below **inside the indicated directory**. The linked guides give the full sequences, software versions and input conventions. Use a working copy when regenerating tables or certificates.

| Directory | Starting command | Requirements beyond Python 3.12 |
|---|---|---|
| [01](01/README.md) | `bash replay.sh` | Bash, NumPy. GAP3 and CHAMP are optional for rebuilding the inputs. |
| [02](02/README.md) | `python3 verify.py` | None |
| [03](03/README.md) | `GAP3=/path/to/gap3 sh verify.sh` | GAP3 with CHEVIE and a configured launcher |
| [04](04/README.md) | `sh verify.sh direct` | GCC with C++17 on Linux. The second search also uses NumPy and python-sat. |
| [05](05/README.md) | `bash replay.sh` | Bash, NumPy, g++ with C++17, gzip and zstd on Linux |
| [06](06/README.md) | `python3 -B subset/forest8.py 8` | None |
| [07](07/README.md) | `python3 verify.py` | None |
| [08](08/README.md) | `python3 verify.py` | None |
| [09](09/README.md) | `python3 verify.py` | The two optional searches use SymPy. |
| [10](10/README.md) | `python3 small.py && python3 large.py` | [python-flint 0.9.0](10/requirements.txt) |

## The E₇ enumeration

For paper 05, [ranges.tsv](05/ranges.tsv) indexes 33,832,326 records. The one indecomposable triple occurs in [frame 1228](05/certificates/chunk.1228.zst). The short check verifies its SHA-256 digest. The command `bash replay.sh` in [05](05/README.md) checks the mathematics of the whole frame and the path for the exceptional triple.

Checking a decomposition and proving that the list is exhaustive are separate tasks. The repository includes the programs and inputs to [regenerate the complete list and certificates](05/README.md#regenerating-the-full-certificates). The full compressed stream and the large intermediate arrays are omitted. Read the hardware and software requirements before starting the enumeration.

## Data sources

The finite reflection group calculations include selected database entries from [CHAMP](01/LICENSE-CHAMP.txt) and character tables from [Chevie.jl](01/coxeter/LICENSE-Chevie.txt). The [source and version notes](01/README.md) describe the extracts and how to regenerate them.
