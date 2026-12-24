# Strike 3b audit and replay

## Why the obstruction is exact

Use the basis with columns eᵢ−e₅. Its Gram matrix is I+J, where J is all ones. The verifier checks the intertwining equation for every permutation, so the integer action is the usual standard representation. It also constructs an orthonormal basis U over ℚ(√5), verifies UᵀU = I and Uᵀ1 = 0, and checks orthogonality of all 120 matrices UᵀP(g)U. Their determinants coincide with the integer determinants by change of basis. The even restriction gives A₅ in SO(4). No claim of a rational orthonormal basis is needed.

In five coordinates P(g)+(sgn(g)−1)J/5 is standard ⊕ sign. It changes only the action on the all-ones line. The signed permutation sgn(g)P(g) instead gives (standard ⊗ sign) ⊕ sign. Both are faithful and orientation preserving. The verifier checks every product in each representation.

The verifier enumerates conjugacy-class unions and tests closure. It constructs virtual characters from the permutation character, its sign twists, the symmetric square and the exterior square. Integral virtual characters of norm one and positive degree are irreducible by character orthogonality. The degree squares exhaust 120. Complexifying a real four-dimensional action preserves dimension, determinant and kernel. Of its seven possible decompositions, both faithful ones negate orientation on a transposition. The other five kill A₅. Every SO(4) block therefore kills A₅ simultaneously, provided the representation acts blockwise with fixed blocks. This does not constrain arbitrary attention, nonlinear decoding, permutations of blocks or finite-length classifiers in the same way.

## Scan design

The original experiment uses 80 four-dimensional frames shared across four attention layers. The new one-head probe instead multiplies token matrices in input order, newest on the left. Balanced pair reduction gives the last prefix. Recursive reconstruction gives every prefix for training. Each seed has its own optimizer moments, batches and held-out words. The batch and test streams are common across matched arms. The final-only arm masks the other prefixes by selecting just the last loss. The curriculum uses the first 1, 2, 4 and 8 prefixes for 200 steps each, then all 16 for 800 steps. There are no hidden layers.

Each token has a learned ten-vector projected by a fixed orthogonal change of coordinates. The first six or ten entries parameterize skew matrices. O(4) uses the seventh entry for a hard sign on the last row with identity straight-through gradient. SO(5) reads the upper 4×4 block, equivalent to a linear classifier on the flattened matrix with the other nine coefficients fixed to zero. Thus the nominal budget matches but the effective transition degrees of freedom and readout constraints differ. The exploratory full-readout check repeats both SO(5) cells with the nine additional trainable coefficients initialized to zero. Initial classifier weights otherwise match across arms. No answer templates are supplied to the learned head.

In the primary experiment the oracle starts with an exact group action up to FP32 error. It trains a left Cayley residual at a smaller learning rate, because a single finite Cayley chart at identity excludes eigenvalue −1. Those arms combine side information, a different reference point and a rate change. The infeasible S₅→SO(4) control flips the last row on odd tokens. The separate exploratory chart test removes the fixed reference and rate differences. Its squared Cayley map includes half turns at finite parameters. Step zero template counts are a separate algebra and label sanity check. The group-law error is the root mean squared Frobenius norm of R(g)R(h)−R(gh) over all ordered pairs. Gradient norms refer to the token codes before the optimizer. The depth replay keeps the original architecture, length, and initial 400-step training schedule. It adds a second learning-rate cycle with fresh words and retains AdamW state.

## Equilibrium scope

The signed-path generator, model and loss come from Strike 3. The cycle closes the endpoints with the consistent sign. A solution must satisfy every equivalence or disequivalence and the pin. The same inputs are reused for every step size and K. The decoder maps zero to false. Dense inverse products can propagate immediately along the entire path, but a small signal can round to zero. The precision check converts the trained network and signed inputs to double for inference.

The general test plants a satisfying assignment on a random cycle plus 2N extra edges. Each clause chooses one of three satisfying literal patterns uniformly. No pin or planted assignment is given to the solver. With literal row matrix M, a binary ±1 vector x has squared error ‖Mx−1‖² equal to the clause count plus eight times the number violated. The ridge probe solves its continuous relaxation with 0.01 regularization and rounds by sign. It has a positive definite operator. Its rounded solution need not satisfy all clauses. The transfer control feeds the signed multigraph, occurrence counts and net literal signs into the original path-trained Eq model. These tests concern satisfiable instances only. They do not measure UNSAT detection.

## Reproduction

Run from this folder. The two GPU entry points import the original Strike 3 files from the sibling directory. Their source digests are recorded in the JSON results. The wrapper applies K-06 to every mode and checks release after process exit. Replaying overwrites timings and result files, so retain the original receipt separately if comparing runs.

```bash
sha256sum -c SHA256SUMS
bash audit.sh
for mode in scan hard depth chart precision full; do bash run.sh "$mode" || exit 1; done
python3 -I -B receipt.py
```

Meter windows span import of PyTorch through synchronized completion. Raw NVML samples store elapsed nanoseconds, milliwatts and device bytes in use. Counter energy and trapezoidal integration are distinct estimates. The release records time the entire guarded command through the post-exit memory query. Device peak is sampled and PyTorch allocation peak uses the allocator counter. No hardware traffic measurement is inferred from profiler activity.
