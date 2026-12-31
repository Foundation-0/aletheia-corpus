# Frontier Clean-Room Why-Peel, Exact-Operator Verification & Convergence Synthesis (`LPI-440` — `CliffordNet` x VLIW Kernel Scheduling x Soviet Alpha-Perceptron)

## Working Directory & Strict Clean-Room / License Boundary
- CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/astra82_deep_synthesis`
- Input harvested `T^0` artifacts (read-only):
  - `../PORTAL_LPI440_HARVEST.md`
  - `../raw_t0/portal_A_arxiv_2601.06793v2.html` (`CliffordNet: All You Need is Geometric Algebra`, Zhongping Ji, 2026-02-15)
  - `../raw_t0/portal_B_hiddensovietai.html` (`1962 Soviet Alpha Perceptron vs. LeCun`, Valery Manokhin)
  - `../raw_t0/portal_C_justinwetch_kernel.html` (`#1 in the world on Anthropic's kernel optimization challenge`, Justin Wetch, 2026-12-27)
  - `../raw_t0/README_erdos-36-minimum-overlap.md` and `../raw_t0/README_original_performance_takehome.md`
- **STRICT LICENSE & CLEAN-ROOM BOUNDARY:** Neither `ParaMind2025/CAN` nor `anthropics/original_performance_takehome` nor `justinwetch/erdos-36-minimum-overlap` carries an OSI license. **DO NOT copy or adapt any code from those repositories.** All mathematical proofs, verification scripts, and CPU experiments MUST be 100% original clean-room implementations from mathematical first principles.
- **HOST RESOURCE BOUNDARY:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 4` max). Do NOT touch the GPU.

## Core Scientific Objectives (Laws 1-5 + SOP-25 + SOP-27)

### Track 1 — `CliffordNet` (`arxiv:2601.06793v2`) Exact-Operator Tomography & Convergence with Our `weft-loom#98` / `SiliKernels` / `SphereMap`
1. Read `../raw_t0/portal_A_arxiv_2601.06793v2.html` thoroughly (strip marketing labels `Stage A -> B`).
2. Extract the EXACT equations of `CliffordNet`: geometric product `u * v = <u, v> + u ^ v` (inner + wedge product), sparse rolling channel-shift mechanism (exact complexity `O(N)` vs `O(N d^2)` full bivector algebra!), Gated Geometric Residual (`GGR`), `gFFN`, and the reaction-diffusion PDE interpretation.
3. **Exact Algebraic & Structural Audit (Test vs First Principles!):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81/` (our just-shipped `Moissanite-Labs/weft-loom#98` Mobius/Cayley spinor transport + residency study) to make exact, non-smuggled Law-5 comparisons!
   - Prove rigorously:
     (a) **Sparse Rolling Shift Wedge vs Full Clifford Algebra `Cl(d,0)`:** What fraction of the `d(d-1)/2` bivector space `Lambda^2 R^d` does `CliffordNet`'s sparse rolling shift actually span? Specifically, prove exact rank/span/algebraic-closure properties of the shift-indexed wedge operator `(x_i y_{i+s} - x_{i+s} y_i)` across shift sets `S = {s_1, ..., s_k}` (including parity/gcd obstruction when `gcd(S, d) > 1`, exact Lie-bracket generation of `so(d)` via graph connectivity of the Cayley circulant graph `Cay(Z_d, +-S)` — **DIRECT CONVERGENCE WITH OUR `cayley-fabric` & `weft-loom` CIRCULANT/CAYLEY EXPANDER WORK!**).
     (b) **Infinitesimal Lie-Algebra Step (`CliffordNet` `u ^ v`) vs Finite Lie-Group Transport (`weft-loom#98` Cayley/Mobius `Spin(3)`/`PSL(2,C)`):** Prove exact norm-growth/drift vs exact unit-sphere preservation, and exact commutator/non-Abelian composition behavior (`S_3`/`SO(3)` holonomy test)! Specifically: does a single residual step `x + alpha (x ^ c)` preserve `||x||`? Compute exact `||x + alpha B x||^2 = ||x||^2 + alpha^2 ||B x||^2` (strictly expanding `O(alpha^2)` radial drift for any nonzero skew-symmetric `B`!) vs exact Cayley transform `(I - (alpha/2) B)^{-1} (I + (alpha/2) B)` (exact isometry `||x'|| = ||x||`!), and analyze how `CliffordNet`'s Gated Geometric Residual / normalization compensates (or fails to compensate!) at long depth/context.
     (c) **Clean-Room Braiding Proposal (`SOP-22b`):** Can `CliffordNet`'s `O(d |S|)` sparse circulant-shift bivector generator (`Cay(Z_d, +-S)` skew-symmetric operator!) serve as an ultra-fast `O(d |S|)` **generator** inside an exact Cayley / Pade-11 unitary/orthogonal mixer (bridging `CliffordNet` + `weft-loom#98` + `SiliKernels`)? Prove the exact tridiagonal/banded/circulant Cayley solve cost and test cleanly on a tiny deterministic CPU benchmark (pure Python / numpy if available, or exact rational + deterministic float benchmark separated cleanly from the exact-`Q` verifier!).

### Track 2 — Justin Wetch `#1` VLIW Kernel Challenge (`147,734 -> 854 cycles`) Bare Compiler-Operator Distillation
1. Read `../raw_t0/portal_C_justinwetch_kernel.html` thoroughly.
2. Perform an **SOP-27 Recursive "Why?" Peel** separating:
   - **Genuine exact compiler/hardware operators** behind the `173x` speedup (`147,734 -> 854` cycles on 256 independent tree-walk paths): exact VLIW bundle packing / resource-bound lower bound (`max_u ops_u / slots_u`), software pipelining across independent batch lanes, converting control-flow branches into predicated/arithmetic index updates, hoisting top-of-tree nodes into registers/broadcasts (reducing memory loads per round!), and latency-hiding dependency-chain interleaving.
   - **Non-operator narrative** (`RSI Kit` / persona / `assistant-axis` / simulator framing -> audit honestly under Law 5 and classify accurately without smuggling!).
3. Prove an **exact integer VLIW throughput lower-bound & top-k tree-hoisting theorem** in exact arithmetic (computing exact load/ALU/VALU bundle counts and exact theoretical floor as a function of tree height `H`, batch size `B`, vector width `V`, and hoisted top levels `k`, verifying mathematically how close `854` cycles is to the hardware roofline!).
4. Map exact-operator transfer into **`Moissanite-Labs/kernels` (`SiliKernels` / `HoloEmit`)** and **`Moissanite-Labs/weft-loom`** (specifically: hoisting hot upper tree/DAWG/routing levels into registers/SMEM + batch-interleaved latency hiding for speculative-decode DAWG traversal & Cayley collective schedules!).

### Track 3 — Historical & Operator Audit of Portal B (`1962 Soviet Alpha Perceptron vs LeCun`)
1. Read `../raw_t0/portal_B_hiddensovietai.html` thoroughly under `OWN_TERMS_FIRST` (`SOP-16`).
2. Audit EVERY technical and historical claim rigorously:
   - What exact mathematical operator is the 1962 Alpha-Perceptron readout (`W_out = (H^T H + lambda I)^{-1} H^T Y` over fixed random `A`-units)? Prove the exact equivalence/distinction vs Rosenblatt's Mark I Perceptron (1958/1962 — iterative delta rule on fixed random `A`-units vs ridge regression!), Ivakhnenko-Lapa GMDH (1965), Extreme Learning Machines / Rahimi-Recht Random Features (2007), and LeCun's convolutional weight-sharing + backpropagation (1989/1998).
   - Explicitly flag any apples-to-oranges conflation (e.g., comparing ridge regression on 2,000 random global features vs learned convolutional filters with translation equivariance, or attributing closed-form ridge regression retroactively if the 1962 hardware/JPRS source used a different update rule) AND explicitly credit what IS historically and mathematically genuine (fixed random feature projection + linear readout achieves strong tabular/MNIST baselines with zero backprop, directly intersecting our `W_mem` low-rank/ridge memory readout!).

## Mandatory Exact-Q Verification & R4 Artifacts
Build a clean, self-contained, zero-shared-code exact verification suite in CWD:
1. `MANUSCRIPT.md` — Complete mathematical & systems analysis covering Tracks 1, 2, and 3, exact Law-5 convergence/obstruction table, full SOP-27 Recursive "Why?" Peel (T1-T4 sieve), exact proofs for all theorems (Circulant-Shift Lie Algebra Span/Connectivity Theorem, Radial Drift vs Cayley Isometry Theorem, VLIW Tree-Hoisting Roofline Lower Bound Theorem, Random-Feature Ridge vs Convolutional Equivariance Separation), and ranked next-strike recommendations for `Moissanite-Labs/weft-loom` & `Moissanite-Labs/kernels` (and pure-math `erdos-36` follow-up for `Foundation-0/math0`).
2. `verify_lpi440_operators.py` — Pure exact arithmetic (`int`, `fractions.Fraction`; **0 floats**, **0 bare `assert`s**, `--jobs 4` max) verifying:
   - Exact circulant-shift wedge rank, `gcd(S, d) > 1` disconnected-component obstruction, and Lie-bracket closure generating `so(d)` iff `Cay(Z_d, +-S)` is connected!
   - Exact radial norm inflation `||x + alpha B x||^2 = ||x||^2 + alpha^2 ||B x||^2` vs exact rational Cayley isometry `||(I - (alpha/2)B)^{-1}(I + (alpha/2)B) x||^2 == ||x||^2` across skew-symmetric circulant generators!
   - Exact integer VLIW tree-walk roofline / top-`k` register-hoisting cost model & exact optimal hoisting threshold `k*`!
   - Exact rational ridge-readout projection identity (`(H^T H + lambda I)^{-1} H^T Y` normal equations + shift-invariance obstruction for fixed random features vs equivariant convolution)!
3. `mutate_lpi440_operators.py` — Adversarial mutation suite with strict group-local attribution (`0` survivors, `0` misattributed, strict `--jobs` validation returning exit `2` on invalid input like `--jobs ²`).
4. `run_r4.py` — Strict R4 parity runner (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts, zero floats in verifier, zero `__pycache__`, `--write` generating `R4_RECEIPT.json` + `SHA256SUMS.txt`, `--check` exit `0`).
5. `ASTRA82_LPI440_SYNTHESIS_REPORT.md` (`<= 90` lines) — Executive report with exact theorems, obstructions, Law-5 verdicts, ranked next strikes, verifier/mutator totals, `R4 PASS`, and `SHA256SUMS.txt` reference.

## Blinding & Hygiene Hygiene
- Keep `MANUSCRIPT.md`, `verify_lpi440_operators.py`, `mutate_lpi440_operators.py`, `run_r4.py`, and `R4_RECEIPT.json` free of model/vendor/CLI names and `/home/<user>` host paths.
- Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write && python3 -I -B run_r4.py --check && sha256sum -c SHA256SUMS.txt` before exiting, confirming `0` `__pycache__`.
