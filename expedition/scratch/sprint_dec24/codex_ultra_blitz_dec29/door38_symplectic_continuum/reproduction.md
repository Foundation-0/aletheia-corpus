## Reproduction and limits of the evidence

Work in the directory containing this document. The verification run used CPython 3.14.8 with mpmath 1.3.0 in a temporary virtual environment, since the system interpreter lacked mpmath. The two verifiers share no C implementation, generated coefficient data, benchmark output or test routines. They evaluate mathematics independently. The compiled refinement runs test the actual C variants separately. The Python tests are not a bit-level equivalence proof of the executable.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
./replay.sh verify
./replay.sh
```

Each replay writes to a fresh temporary directory. When Python lacks mpmath, the launcher uses uv to install the pinned requirement into an isolated temporary environment. For offline use, set PYTHON to the absolute path of a Python executable with mpmath already installed. The full replay runs verification, all native experiments and fresh numerical tables. Override CPU with a single available logical CPU to serialize everything on that CPU. Recalibration can change step counts. The repeats retain the step counts used in this study. Narrative and summary claims refer only to the sealed run.

The C build needs Linux, GCC, taskset and libm. No FFT library or GPU is needed. The native benchmarks used single-core affinity per process, a virtual memory ceiling no higher than 1,250,000 KiB per main process, and small, fixed state arrays. The replay uses a 1 GiB ceiling and the isolated verifier launcher uses 512 MiB. Stages and arrays are statically bounded. The artifact set omits machine-specific executables. No run approached a problem size requiring 2 GiB. There is no measured whole-host peak RSS claim.

For a short compiled check, use a scratch copy and run

```bash
gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror bench_door38.c -lm -o bench
taskset -c 2 ./bench convergence
taskset -c 2 ./bench pilot
```

The native source includes common.h, kepler.h, lift.h, solar.h, fields.h and convergence.h. The pilot covers 20 nominal periods and is excluded from the results. A separate undefined-behavior sanitizer build completed the pilot and the short convergence grids. The main C modes and output files are as follows.

| Mode or source | Recorded CPU | Data |
|---|---:|---|
| kepler | 3 | [Force ladders and wall runs](kepler.csv) |
| eccentric, repeats | 15 | [High-e pilots and wall runs](eccentric.csv), [repeat trials](repeats.csv) |
| lift, refine | 2, 11 | [Cotangent processor](lift.csv), [additional high-e runs](refine.csv) |
| solar | 15 | [Six-body curves](solar.csv), [longitude reference](solar_reference.txt) |
| fields | 15 | [Spin](spin.csv), [extended precision](spin_extended.csv), [NLS](nls.csv) |
| fields_resolution.sh | 6 | [Grid study](nls_resolution.csv) |
| convergence, avf.c | 2 | [Binary64 slopes](convergence.csv), [wave and KdV](avf.csv) |
| entropy.c | 4 | [FPUT history](entropy.csv), [ensemble](ensemble.csv) |

[The published coefficient receipt](published_receipt.txt) contains the rational centers, radii and bounds. The three independent R4 logs include all root endpoints. Running `python3 -I -B tables.py` prints the data-driven tables. The report is assembled from its Markdown sections, those tables and the SVG figure by `assemble.py`. SHA256SUMS covers the resulting report, the numerical and editorial source files, logs produced by the study and all datasets. It excludes itself and the pre-existing live orchestration log, which continues to change outside this study.

The Markdown is the primary report. The accompanying HTML reader embeds the chart and uses native MathML. To rebuild that view after assembly, run `python3 -I -B reader.py` with Pandoc 3.15 installed. The ZIP contains a separate copy of the manifest for the files inside it. The workspace manifest also covers the ZIP. The packaging script `seal.py` validates record counts, timing units, local links, source syntax and selected invariants before writing both manifests. Check the existing seal before regenerating anything.
