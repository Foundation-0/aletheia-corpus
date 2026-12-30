# Door 62 · Local review and replay

Start with [DOOR62_OBSERVER_FLOCK_REPORT.md](DOOR62_OBSERVER_FLOCK_REPORT.md) and open [explore.html](explore.html) in a browser for offline condition-by-condition comparisons. The three proof appendices are [A](THEOREM_A.md), [B](THEOREM_B.md) and [C](THEOREM_C.md). Keep the directory tree intact. No external write, publication, GPU access or build of the Lean source is part of this package.

## Check the frozen submission

Use the package root as the working directory. The primary replay needs only Python 3.11+ and standard Unix utilities. It was exercised with CPython 3.12.16 and 3.14.8.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
sha256sum -c SHA256SUMS
sha256sum -c PREREGISTRATION.json.sha256
sha256sum -c evidence/observations.sha256
python3 -I -B verify_door62_exact.py
bash check_parity.sh
```

The checker imports neither benchmark. It checks polynomial coefficients over rational numbers, the rational [witness](exact_witness.json), graph examples, gate inputs, row coverage, exact decimal comparisons, energy traces, medians, FLOPs and 34 mutation refusals. It reconstructs the stored binary64 coefficient bytes by integer rounding of decimal strings to verify the control labels. It uses the pinned raw observation digests. Do not replace the original evidence with a new run.

[R4.txt](R4.txt) is the common primary stdout. The [parity log](evidence/parity.txt) includes SHA-256 values for normal, optimized and warnings-as-errors stdout for all three programs. The parity script compares bytes with cmp. With default settings it also compares to the saved references. RECORD=1 was used only for generating the original receipts. Any missing or mismatched required evidence invalidates the audit. A successful verification certifies faithful reporting of KILL outcomes too.

## Numerical audits

For the numerical portion use a CPU Python environment with the packages in [requirements.txt](requirements.txt). The exact checker does not require them. On the originating machine the existing Python interpreter under `$HOME/.venvs/aletheia-gpu/bin/python` was used solely for CPU NumPy and SciPy work. No CUDA or accelerator framework is imported. [Environment record](evidence/graph_environment.json) gives package and thread settings. Set PYTHON to the chosen interpreter before the following commands.

```bash
export PYTHON="${PYTHON:-python3}"
bash check_parity.sh --numerical
```

* [audit_stream.py](audit_stream.py) regenerates the data and the shared front end with the same PRNG and array operations where byte matching requires it. It checks every full, calibration and test state digest. Independently, it computes real-coordinate least squares, applies explicit real pairs, uses separate cosine and KL implementations, and checks six singular spectra after basis changes. See [stream receipt](evidence/stream_audit.txt).
* [audit_graph.py](audit_graph.py) uses incidence Laplacians, a new eigensolver start, a velocity-state update, midpoint energy and a separate asynchronous replay. It checks all [trace](evidence/trace.csv) rows, [stress](evidence/stress.csv) rows and the five-sample medians without timing another trial. See [graph receipt](evidence/graph_audit.txt).

Byte-level floating hashes may vary across BLAS implementations, CPU instruction sets or package versions. The numerical checks compare computed metrics with explicit tolerances. They are distinct from the integer and Fraction replay of recorded quantities. The [sealed plan](PREREGISTRATION.json) fixes the selections and gate thresholds. The [seal record](evidence/seal.txt) predates both benchmark logs. Local hashes establish file identity, without an independent trusted timestamp.

## Rerun the two benchmarks

The bundled [spectra.npy](spectra.npy) fixture makes the trials independent of checkpoint access. Use a fresh directory, with the same single-thread and CPU settings as above. The benchmark programs use exclusive creation. Run the two commands sequentially to avoid contaminating timings.

```bash
set -euo pipefail
work=$(mktemp -d)
"$PYTHON" -I -B benchmark_graph.py "$work"
"$PYTHON" -I -B benchmark_stream.py "$work"
for stem in stream prefit coefficients; do
    cmp "evidence/$stem.csv" "$work/$stem.csv"
done
cut -d, -f1-22,29 evidence/graph.csv > "$work/recorded.csv"
cut -d, -f1-22,29 "$work/graph.csv" > "$work/replayed.csv"
cmp "$work/recorded.csv" "$work/replayed.csv"
```

The two cut commands omit the median and five timing columns. Latency is machine- and load-dependent. Treat new timing results as new measurements. They do not overwrite the registered result. To regenerate only the descriptive means and the offline explorer, run `python3 -I -B summarize.py` in a working copy.

To rebuild the optional input fixture, supply the local model.safetensors file at the exact [checkpoint revision](https://huggingface.co/HuggingFaceTB/SmolLM2-360M/tree/f8027fd0eaeea54caa13c31d31b9fdc459c38b49). The [extraction receipt](evidence/extract.txt) pins both hashes. This command uses the temporary directory above.

```bash
checkpoint="$HOME/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots/f8027fd0eaeea54caa13c31d31b9fdc459c38b49/model.safetensors"
"$PYTHON" -I -B extract_spectra.py "$checkpoint" "$work/spectra.npy"
cmp spectra.npy "$work/spectra.npy"
```

## Files and limits

* The [Lean file](ObserverFlockOperators.lean) is **uncompiled_source**, intended for Lean v4.37.1 with `import Init` only. The algebra uses signed integer identities with denominators cleared. There is no formal compilation receipt.
* [stream.csv](evidence/stream.csv) has one row per layer, receiver and trial. [prefit.csv](evidence/prefit.csv) records raw metrics and state digests before calibration. [coefficients.csv](evidence/coefficients.csv) stores unit derotations, constrained, shuffled and blind pair coefficients at depth 32. [layer_means.csv](evidence/layer_means.csv) includes across-seed sample standard deviations.
* [graph.csv](evidence/graph.csv) records the settling round, possibly longer monitoring horizon, energy bound, operation counts and nanosecond repeats. The eight `edges_*.txt` files contain sorted undirected edges. The uniform dense graph is implicit in its size. [mean.csv](evidence/mean.csv) is the direct mean control.
* Sibling links in the report point to read-only project context in the original workspace and may be unavailable in a standalone copy. They are unnecessary for replay. Raw weights and the externally managed session log are excluded. The manifest covers the package contents except itself and the containing archive.
