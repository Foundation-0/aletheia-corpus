# Optional CPU search for public-coordinate refinements

The final inputs in [out](out/) are decimal direction strings. The builder reads them as fractions. The verifier has no dependency on this directory. All solver scores in the pass logs are heuristic. A target can fail, and a trial whose loss is positive can still yield a useful point set.

The objective is a sum of squared positive parts. Given seed rows $x_i$, search steps $z_i$, scale $s$ and target $a$, write $u_i=x_i+s z_i$. The dense search minimizes the sum of $[\max(0,\hat u_i\cdot\hat u_j-a)/s]^2/2$ over unordered pairs, using normalized rows. The sparse search instead uses $\max(0,u_i\cdot u_j-a\|u_i\|\|u_j\|)/s$ inside the squared loss. It keeps a band of near contacts. It evaluates the changes in the norms via $(\|u_i\|^2-1)/(\|u_i\|+1)$, reducing cancellation at small steps. Both searches use L-BFGS-B. Full exact checks include the pairs outside that band.

The runs used Python 3.14.8, NumPy 2.6.0 and SciPy 1.18.1. These optional commands belong in a scratch copy. They overwrite search outputs. A CPU-specific binary and solver arithmetic can vary by machine. The original coordinate downloads are pinned in [sources.tsv](../prior_art/seeds/sources.tsv). The fetched subset was still growing during passes 1–3. Each pass log gives the actual dimension, size, stage, target decrease, numerical gain, objective, iteration count and elapsed time. To repeat an individual case use the same numerical arguments for that pass and a range like `23-188-188`. Passes 1–3 take a single iteration count before the ranges.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -O3 -ffast-math -march=native -fPIC -shared search/hinge.cpp -o search/hinge.so
python -B search/polish.py 1200 23-213-230 23-187-189 23-209-212 23-107-117 23-71-93 22-67-83 22-102-118 23-120-157
python -B search/polish.py 3000 23-135-157 23-231-238 22-121-148 23-282-337
python -B search/polish.py 2000 24-80-99 21-51-57 21-119-128 22-172-208 23-54-70
python -B search/refine.py 12000 1.25e-12 23-293-300 23-314-317 23-321-337 23-213-220 23-223-227 23-155-157 23-291-291 23-135-138 22-75-78
python -B search/refine.py 3000 1.5e-12 21-218-227 21-337-358 22-278-293 24-105-124 24-170-195
python -B search/refine.py 7500 1e-10 23-188-189 23-221-222 23-154-154 23-289-290 23-301-301 23-303-303 22-114-114 22-121-121 24-90-90 24-97-98
python -B search/follow.py
```

Pass 7 starts from the saved [restart](restart/) rows for 188, 189 and 334 points, and the public family references for 80 and 103. The two family references did not clear the tested targets. The exact [comparison index](../comparisons.csv) supersedes every provisional gain in these logs.
