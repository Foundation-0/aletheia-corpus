# Reconstructing the search

Only the four Python modules at the root that implement and support the two verifiers enter the arithmetic check. The optimizer shares the basis construction with the verifier. All numerical iterates, eigensolver and factorization library calls, and the C++ programs here are untrusted.

To replay the **verification**, use the root README. To regenerate candidates from scratch, start with the lightweight source in a fresh working directory. The commands below write new candidate files. The original search used a little-endian x86-64 machine with AVX-512F, GCC, Python 3.12 with NumPy 2.5.5 and SciPy 1.18.1, and system Python 3.14.8 for checks. The AVX-512 requirement applies only to the numerical solver.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4
export PYTHONDONTWRITEBYTECODE=1
mkdir -p work certificate
export TMPDIR="$PWD/work"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
g++ -O3 -march=native -ffast-math -fopenmp search/solve.cpp -o work/solve
g++ -O3 -march=native search/factor.cpp -o work/factor
python3 search/assemble.py
"$PY" search/test.py
work/solve .5 -.503815 95 work/half
work/solve 0 -.678873 90 work/square
work/solve .4 -.52975 95 work/left
for key in half square left ; do
    "$PY" search/export.py "$key"
done
cp search/local8.json search/local16.json work/
python3 search/export_local.py
python3 search/handoff.py
python3 search/finalize.py
python3 -I -B verify_j1j2_exact.py
```

The boundary columns make a precomputed sparse operator on spin and symmetry multiplicity spaces. The solver uses a matrix-free conjugate-gradient iteration on \((\mathcal H-36b_g)W=I\), with inner product weighted by the carrier dimensions. Its historical log label `rms` means the unnormalized Hilbert-Schmidt residual norm. The iteration finds a test matrix for a single energy shift. The code performs one last application to the candidate as a numerical diagnostic. The exporter reverses each block, uses numerical Cholesky, reverses it back and rounds each entry times \(2^{34}\). The offline helper computes the exact Gram commitment using 128-bit accumulators. The public verifier reconstructs it independently with Python integers. OpenMP summation order and library variations can change factor bytes.

For a fresh cutting-plane search run the following before `export_local.py`, using the existing frozen weights above for reproducing the reported certificate.

```bash
"$PY" search/local.py 12,1 8,0
"$PY" search/local.py 16,1
"$PY" search/freeze_local.py 8 16
```

For each block minimum a numerical eigenvector provides an affine Rayleigh upper plane for the concave objective. A linear program over all such planes proposes the new vector of orbit weights and mixing coefficient. Mode 1 searches a remainder at 3/5 plus a fraction of the midpoint bound. Mode 0 searches a standalone 1/2 operator. The 12-site exploratory run and an attempted sign-indefinite transfer comparison gave weaker candidates. The final 16-site run used 121 cutting-plane iterations and left numerical room for improvement. No optimality assertion is used. The frozen rational weights are the release inputs. A fresh optimization can give other shifts or weights, which require changing any pinned targets in the wrapper before a new verification.

The small problem is exported by fraction-free elimination. For the 16-site problem, `factor.cpp` starts with the shifted integer target times \(2^{64}\), reserves \(2^{66}\) on every diagonal, then uses a backward integer square root and truncated divisions. Integer comparisons correct the initial root estimate. The verifier accounts for the entire leftover matrix explicitly.

`receipts/` contains the final search output and selected pre-rounding orbit weights. Timings reflect shared CPU load. Scratch intermediates and compiled executables are disposable.
