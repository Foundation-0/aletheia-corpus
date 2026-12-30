# Proposal generation

The certificate replays using only the root verifier and its standard-library dependencies. The authoritative integer weights and shifts are in `certificate/meta.json`. To reproduce its binary factors exactly use `python3 -I -B rebuild.py` from the root, with g++ and a little-endian Linux host. It authenticates every regenerated block. `--test` rebuilds and compares all 32 blocks in memory against an existing certificate.

## Search design

The optional numerical solver uses NumPy and SciPy. None of those calculations enter the checker. The 16-site family uses D2 symmetry, complement and weight eight. `geometry.py` enumerates the point group and groups matchings by translations and D6. It also supports the exploratory 7, 13, 15 and 19 site shapes. The main verifier reconstructs the 16-site symmetry and the action independently.

- `opt.py` creates sparse projected matrices and a cutting-plane LP for pair redistributions. The initial exchange is uniform within each physical shell. A minimum eigenvector supplies an affine upper plane. An incomplete numerical solve can miss a crossing, so only the final exact check establishes the lower bound.
- `bundle.py` solves the probability-simplex quadratic dual of a proximal step over accumulated planes. Its exploratory solver and `test19.py` were also used for smaller or restricted sets of products.
- `fast.py` and `fast.cpp` evaluate gradients, reconstruct sparse sectors, use warm Lanczos iterations, and accumulate planes with a variable step size. Larger searches add momentum. The script resumes automatically if its candidate file is present.
- `ritz.py` and `ritz.cpp` reuse a common representative action across eight characters. They refine the smooth minimum by L-BFGS-B, refreshing a 16-dimensional trial space per sector by inverse iteration and periodic direct diagonalization. Only the low modes are used in the approximate entropy objective. This is a search heuristic.
- `freeze.py` reads the proposed serialized coefficients as decimal rationals, rounds orbit weights, and fixes a smallest orbit in each class to enforce the exact balance. In search coordinates the single-pair orbit sums total 1 or g, which converts to swap weight by a factor 3/2. Higher-degree terms are in swap units. The script chooses a billionths shift by screening the rounded matrices and leaving 110 additional units below the numerical floor. The shift remains untrusted.
- `assembly.py` and `assemble.cpp` reconstruct the integer lower triangle for generation. `factor.cpp` reserves 2^52 on each diagonal of the target scaled by 2^40, works from the last column back using integer square roots and truncated divisions, and writes little-endian signed 64-bit columns. The strict residual check in Python accounts for the entire difference.
- `export.py` writes blocks for selected frozen cases. `finalize.py` creates the metadata, manifest and claim pins. These scripts write new release files, so run candidate searches in a separate working copy. `handoff.py` generates the seven-site fraction-free decompositions. `ceiling.py` generates separate Rayleigh trial vectors checked by the root quotient script.

The numerical family identifiers are selectors. Family 1 uses pairs, family 2 adds all two-swap placements with nontrivial redistribution, and families 6 and 23 add successively larger sets of three-swap placements. Family 30 expands those sets and includes four-swap products. Family 40 permits three-swap squared diameters up to 13 with a summed squared bond-length cutoff of 24 beyond diameter squared 7. Four-swap words have squared diameter at most 9 and total squared bond length at most 8 for diameter squared up to 7, otherwise at most 6. Only globally redistributable shapes are needed. All family-specific filters are in `geometry.terms`. The exact audit depends on the actual words and their weighted sums, not on the filters.

## Example exploration from a clean copy

Run the commands in sequence in the project root. All temporary and cache directories belong under that root. The optional discovery stage here used Python 3.12 with NumPy 2.5.5 and SciPy 1.18.1. Numerical choices, the initial clipped steps, saved iterates and the timing of restarts can affect results. The procedure illustrates the search path, with no promise of byte-identical floating proposals. The frozen release does reproduce byte for byte with the integer rebuild.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4
export PYTHONDONTWRITEBYTECODE=1
ulimit -v 4100000
mkdir -p work certificate
export TMPDIR="$PWD/work" XDG_CACHE_HOME="$PWD/work/cache"
PY=python3
g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC search/fast.cpp -o work/quad.so
g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC search/ritz.cpp -o work/ritz.so
g++ -std=c++17 -O3 search/assemble.cpp -o work/assemble
g++ -std=c++17 -O3 search/factor.cpp -o work/factor
"$PY" search/opt.py 16 1 0 .125 .0625 .1875
"$PY" search/fast.py 2 650 0 .125
"$PY" search/fast.py 2 450 .0625 .1875
"$PY" search/fast.py 6 550 0
"$PY" search/fast.py 6 320 .125
"$PY" search/fast.py 23 420 0
"$PY" search/fast.py 30 420 0
"$PY" search/ritz.py 30 0 work/fast16_30_0.0
"$PY" search/ritz.py 40 0 work/end30_0.0_1.5e-05
"$PY" search/ritz.py 40 .125 work/fast16_6_0.125
"$PY" search/freeze.py 0,40 1,2 2,40 3,2
python3 search/export.py work/frozen0_40.json work/frozen1_2.json work/frozen2_40.json work/frozen3_2.json
python3 search/finalize.py
python3 -I -B verify_triangular_exact.py
```

The reference runs used the saved endpoint candidates from shorter initial LP searches at 1/16 and 3/16, plus intermediate warm starts on some stages. Family 40 for zero coupling used the first-temperature result from the family 30 refinement. The 19-site exploratory script is unnecessary for the final proposal and should be run alone if attempted.
