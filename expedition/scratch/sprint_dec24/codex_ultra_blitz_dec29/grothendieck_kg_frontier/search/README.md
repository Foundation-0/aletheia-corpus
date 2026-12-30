# Exploratory searches

These are optional numerical experiments. The proof and the certificate generator have no dependency on them.

Run in this directory with NumPy and SciPy available. The C++ program reads one candidate per line as five space-separated numbers $n,P,H,k,\theta$. It approximates the maximum in the meridian profile test. The Python driver submits candidates and compares the observed maxima with the available margins. Its scan uses exploratory parameters from before the final concentration refinement. The rational parameters used for the proof are in [build.py](../build.py).

```bash
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
g++ -std=c++17 -O3 -march=native -ffast-math -fopenmp screen.cpp -o screen
python3 profile_search.py
```

The separate `optimize.py` and `weyl.py` experiment screens weighted shifted Gram games. Its best sampled results including the estimated lattice covering allowance were about 1.50133, 1.51598, 1.52973 for orders 6, 7, 8. Those values were used solely to discontinue this line.
