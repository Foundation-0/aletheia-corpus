# Door 61 staging and replay

From this directory, with CPython 3.12 or newer on a little-endian machine, run

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
search/replay.sh
```

The replay needs Python's standard library, a POSIX shell, `cmp`, `mktemp` and `sha256sum`. It fails on missing or extra files in the proof directories. It compares the complete stdout of the three invocations below with each other and with [R4.txt](R4.txt).

```sh
python -I -B verify_door61_exact.py
python -I -O -B verify_door61_exact.py
python -I -B -W error verify_door61_exact.py
```

The archived stdout is one copy of the identical byte stream. Its SHA-256 is `0445e3e90f03df172aa1680ef19f742fe7c6881672888b28854a918420510490`. The three-mode replay took about two to three minutes on one CPU, using CPython 3.14.8. Each mode performs positive controls, graph and certificate audits, and 34 rejection tests. No solver, network connection, GPU or proof assistant is needed. The checksum manifest covers the staged files except itself and the live session log `astra_ultra_door61.log`.

## File map

* [Scientific report](DOOR61_RAMSEY_TURAN_FLAG_REPORT.md), [upper-bound arguments](turan.md) and [Ramsey searches](ramsey.md).
* [certificates](certificates/) contains 14 rational proofs. [witnesses](witnesses/) contains 10 colorings, 164 simple graphs and a separate probabilistic construction for multiplicity.
* [prior_art](prior_art/) records source locations, dates, comparison values and provenance. The verifier cross-checks the three identifying columns of [turan.csv](prior_art/turan.csv) against the matrices. Historical claims and the analytic upper bounds at orders 37 and 56 are outside the executable proof.
* [verify_door61_exact.py](verify_door61_exact.py) contains the independent checks. The mutation tests use in-memory copies. They require the expected reason for rejection, including a forbidden copy after a symmetric edge change.
* [search](search/) contains discovery code, tests and logs. The verifier never imports these modules.

## Optional regeneration

Keep the environment variables above when running searches. Each job is single-threaded. Run them serially. The archived JSON suffices for verification.

* [search/rebuild.sh](search/rebuild.sh) creates a temporary build tree and prints its path. On x86-64 Linux it uses `uv`, `curl`, `tar`, `make` and GCC to install CPython 3.12.16 dependencies NumPy 2.6.0, SciPy 1.18.1 and the OpenBLAS library bundled with CVXOPT 1.3.3. It verifies the [CSDP 6.2.0 source](https://github.com/coin-or/Csdp/tree/releases/6.2.0) archive before compiling the serial solver. This optional step uses network access. Upstream `user_exit.c` can warn about a missing declaration for `printf` during compilation.
* The script regenerates the 14 SOS files and the weighted witness in the build tree, then reports byte comparisons. Different numerical libraries can produce different rational certificates. Check such candidates by running the independent verifier in a separate copy of this directory with the candidates substituted. The stored stdout and hashes refer only to the archived files.
* Individual generation commands include `python -B search/project.py tetra 6`, `python -B search/seven.py`, `python -B search/ch.py` and `python -B search/k5.py`. Run in a scratch copy with `csdp` on PATH since these write into the current directory. The [seven-vertex log](search/seven_trials.txt) records the zero-based iteration, number of selected constraints, approximate all-host maximum and its gap above the selected maximum.
* [Ramsey replay](ramsey.md#reproduction) and [Turán replay](prior_art/turan.md#replay-and-provenance) give the C11 commands and Python drivers. The generators use GCC or compatible bit-count intrinsics. Negative search results are limited to the stated families and runs.

During validation, the first clean reconstruction stopped at the seven-vertex job because of an import in the generator. After correcting that import, all remaining jobs were run in the same clean build tree. All 14 regenerated certificates and the weighted witness matched the archive byte for byte. Both C11 programs compiled with GCC 16.2.1 and passed their small-instance checks. The independent verifier passed all three modes after the final code formatting.

## Exact format

Each ordinary proof stores `problem`, `n`, `bound`, `hosts`, `blocks` and `slack`. Lexicographic pairs or triples of zero-based vertices, beginning with the least significant bit, encode a graph. Representatives minimize the integer over all relabelings. The root positions of a flag are fixed in order. An oriented graph uses ternary digits, as described in [the directed proof](search/ch.md).

In a block, `s` is the labeled type mask on `t` roots and `m` is the flag order. The integer rows of `basis` act on the sorted `flags` vector, with the identity understood if absent. Multiple blocks may share a type. The matrix is `Q` divided by `scale`. Its lower triangular unit factor `L` is stored by rows through the diagonal, and `D` is the positive diagonal. `denom` counts ordered placements of roots and disjoint tail sets. The oriented case uses all 120 orders, with repeats of equivalent tail placements. `coeff` gives the exact contribution of this block in host order. Fractions are canonical strings. Matrix numerators, positive scales, masks, counts and dimensions are JSON integers. Float literals, nonfinite values and duplicate keys are rejected.
