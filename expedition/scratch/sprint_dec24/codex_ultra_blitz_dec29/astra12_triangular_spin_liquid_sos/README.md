# ASTRA-12 · Triangular spin-½ Heisenberg certificates

The proof covers **all periodic L × L tori with L ≥ 4 and the infinite plane**. It uses twelve orientations of a 16-site axial rhombus, integer-weighted products of swaps, and eight symmetry blocks per coupling.

| J₂ / J₁ | Lower bound per site at J₁ = 1 |
|---:|---:|
| 0 | −0.574508914 |
| 1/16 | −0.553303382 |
| 1/8 | −0.535964291 |
| 3/16 | −0.538835095 |

The [report](ASTRA12_TRIANGULAR_SPIN_LIQUID_REPORT.md) proves the identities, explains the limits of the calculation, and gives exact affine bounds on the whole interval. [Explore the chords offline](envelope.html).

## Replay

Run at the extracted root on Linux with CPython 3.11 or later. The original verification used CPython 3.14.8. No numerical package, accelerator or network is needed.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4
ulimit -v 4100000
export TMPDIR="$PWD" XDG_CACHE_HOME="$PWD/.cache"
sha256sum -c LIGHTWEIGHT_SHA256SUMS
python3 -I -B verify_handoff.py
# For a source-only copy, regenerate the missing factors with g++ in C++17 mode.
if [ ! -f certificate/g0_s0.bin ]; then python3 -I -B rebuild.py; fi
sha256sum -c CERTIFICATE_SHA256SUMS
python3 -I -B verify_triangular_exact.py
python3 -I -B mutations.py
python3 -I -B test_exact.py
python3 -I -B check_ceilings.py
```

The main verifier uses four worker processes via Linux fork. It checks the literal claims, every displacement, all orbit bases, every integer Cholesky root and division, the full Gram residuals and the chord endpoints. The [report](ASTRA12_TRIANGULAR_SPIN_LIQUID_REPORT.md) also derives a uniform additional margin of seven billionths from the residuals. Verification runs independently of the search and build code. The independent seven-site handoff needs only `verify_handoff.py` and `lean_handoff.json`.

## Files and reproduction

- `certificate/meta.json` holds all weights, sector labels, digests and chords. The 32 `certificate/*.bin` files contain 331,710,592 bytes in total. Keep the directory structure when transferring them.
- `CERTIFICATE_SHA256SUMS` authenticates the dataset against the local manifest. The lightweight source pins the metadata digest. `SHA256SUMS` covers all release files other than itself and the archive, including the binary factors. The lightweight archive has its own `LIGHTWEIGHT_SHA256SUMS` for the files it contains.
- To restore a lightweight copy without downloading a dataset, run `python3 -I -B rebuild.py`. This uses a local little-endian C++17 compiler with 128-bit integer support. The script checks every expected digest and leaves existing matching files in place. `python3 -I -B rebuild.py --test` regenerates and compares all bytes against an existing full copy.
- `python3 -I -B run_r4.py > R4.txt` repeats the six checks and replaces the timing receipt and files under `r4/`. Timings and memory samples vary. Check the shipped manifest before regenerating timing receipts.
- `MUTATIONS.txt`, `EXACT_TESTS.txt`, `CEILINGS.txt`, `REBUILD.txt` and `R4.txt` record the corresponding tests. The optional slider arithmetic test uses Node via `node search/test_envelope.js`.
- [Search notes](search/README.md) describe the optional floating-point discovery step. Its estimates are outside the proof. No publication or Lean build is required.
