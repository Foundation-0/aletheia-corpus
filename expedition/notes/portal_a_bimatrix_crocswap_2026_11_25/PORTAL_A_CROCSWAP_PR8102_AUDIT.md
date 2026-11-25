# Portal A: Forensic Audit of CrocSwap/integer-mult-bounds PR #8102

- **Artifact ID:** `PORTAL-A-CROCSWAP-PR8102-AUDIT`
- **Target Pull Request:** [`CrocSwap/integer-mult-bounds#8102`](https://github.com/CrocSwap/integer-mult-bounds/pull/8102)
- **Author / Fork:** `zxv/integer-mult-bounds:research/nov24-retained-kappa-003`
- **Head Commit OID:** `e8ac3899a03df571fbbd5d1e42a6d9bb196abde0`
- **Base Repository Visibility:** Public (`isPrivate == false`)
- **Upstream Anchor:** `openai/math` commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`
- **Audit Date:** 2026-11-25
- **Auditor:** `peer-weaver` (Cave Expedition / Foundation-0)
- **Execution Mode:** CPU-only, zero GPU touch, zero GitHub writes (`export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`)

---

## 1. Executive Summary & PR Scope

`CrocSwap/integer-mult-bounds` PR `#8102` proposes an asymptotic integer multiplication record on a fixed 1D multitape Turing machine, specializing the November 24, 2026 construction from `openai/math` (`92b516ef8e2abf66c3db7aa31438d3010bc7956f`).

### 1.1 The Mathematical Claim
The PR claims:
$$T(n) = O_\kappa\left(n (\log n)^{1 - \kappa}\right) \quad \text{for every fixed } 0 < \kappa < \tfrac{1}{2}, \quad \text{selected witness } \kappa = 0.4999 = \frac{4999}{10000}$$
with linear visited space:
$$S(n) \le C \cdot n$$
where $S(n)$ counts the number of distinct `(tape_index, cell_coordinate)` pairs accessed across all tapes during execution.

### 1.2 Comparison with Historical Frontiers
| Milestone / PR | Exponent Saving $\kappa$ | Relative Gain over `#7000` | Machine / Status |
|---|---:|---:|---|
| **PR `#7000`** (pinned baseline) | `0.00363005817` | Baseline | Conditional 9-row assembly |
| **PR `#8101`** (Nov 25 survey lead) | `0.00390086674` | $+7.46\%$ | Conditional 9-row assembly |
| **PR `#8102` (This PR)** | **`0.4999`** | **$+13,671.13\%$** | **Unconditional single-machine** |
| **Family Supremum** | `0.5` ($O(n \sqrt{\log n})$) | Open | Endpoint attainment open |
| **Variable-Count Weak ETH Ceiling** | $\kappa \le 1/2$ | Barrier | Rules out all fixed $\kappa > 1/2$ |

The PR replaces the historical grouped assembly bounds (capped at $\kappa < 1/33 \approx 0.0303$ or $\kappa < 1/4$ under historical PR186 parameters) with OpenAI's direct candidate construction.

---

## 2. Source-Level Code & Verification Script Audit

### 2.1 Diff Analysis
PR `#8102` touches 25 files (`+2,118 / -140` lines):
- Key executable verification script: `scripts/verify_nov24_direct.py` (+112 lines)
- Upstream source archive in `research/nov24-direct-multiplication/source/`:
  - `NearSquareRootMultiplication.lean` (+154 lines)
  - `Main.lean` (+49 lines)
  - `NearSquareRootMultiplication.json` (+15 lines)
  - `integers.tex` (+491 lines), `interchange.tex` (+491 lines), `uniformity.tex` (+352 lines), `intro.tex` (+220 lines), `LICENSE` (+201 lines)
- Manifests and certificates: `CLAIM.json`, `SOURCES.json`, `VALIDATION.json`, `selected-result.json`, `UPSTREAM.json`.
- Unit tests: `tests/test_nov24_direct.py` (+91 lines).

### 2.2 Mathematical & Code Audit of `scripts/verify_nov24_direct.py`

#### Arithmetic Rigor & Float Immunity (Aletheia R1 & R2)
- **Zero Floats:** `verify_nov24_direct.py` uses `fractions.Fraction` for all rational arithmetic ($\kappa = 4999/10000$, $\theta = 10001/20000$, $\rho = 20001/40000$, $\gamma = 40001/80000$, $\text{LIMIT} = 1/2$). Zero `float` primitives appear in the calculation of exponents, margins, or parameter validations.
- **Trial Division Primality:** Prime characteristic $p = 240007$ is verified via exact integer division:
  ```python
  all(prime % divisor for divisor in range(3, isqrt(prime) + 1, 2))
  ```
  with `isqrt(240007) = 489`.

#### Error Handling & Assertion Hygiene (Aletheia R3)
- **No Bare Asserts:** `verify_nov24_direct.py` uses an explicit helper:
  ```python
  def require(condition, message):
      if not condition:
          raise ValueError(message)
  ```
  Every validation failure raises a descriptive `ValueError`. Zero bare `assert` statements exist in `scripts/verify_nov24_direct.py`.

#### Strict Boundary & Edge-Case Coverage (Aletheia R4)
The script enforces exact scalar constraints:
1. **Endpoint Exclusions:** Rejects $\kappa \le 0$ and $\kappa \ge 1/2$ via `require(0 < kappa < LIMIT)`.
2. **Scheduler Formula Compatibility:** Checks candidate index $j = 19998$:
   $$\theta_j = \frac{1}{2} + \frac{1}{j + 2} = \frac{1}{2} + \frac{1}{20000} = \frac{10001}{20000}$$
3. **Strict Hierarchy of Exponents:** Validates the strict inequality sequence:
   $$\frac{1}{2} < \gamma < \rho < \min(1, \theta) < 1 - \kappa$$
   Evaluating for the witness:
   $$\frac{40000}{80000} < \frac{40001}{80000} < \frac{40002}{80000} < \frac{40004}{80000} < \frac{40008}{80000}$$
   All intermediate gaps are strictly positive ($\ge 1/80000$).
4. **Interchange Label Exponent Margin:** Validates the positive contraction margin:
   $$\text{margin} = \gamma - \frac{1}{2} - \frac{3p - 1}{p^2} = \frac{1}{80000} - \frac{720020}{57603360049} = \frac{1760049}{4608268803920000} > 0$$
5. **Bit-Exact SHA-256 and Git Blob Tracking:** Every archived upstream file is verified against its SHA-256 and Git blob OID recorded in `UPSTREAM.json`.

#### Live Execution Receipts
- Running `python3 -I -B scripts/verify_nov24_direct.py`:
  - Exit code: `0`
  - Output:
    ```json
    PASS_NOV24_DIRECT_COROLLARY {"eventual_log_exponent": "10001/20000", "kappa": "4999/10000", "target_log_exponent": "5001/10000"}
    PASS_NOV24_CONSTRUCTION_PARAMETERS {"candidate_log_exponent": "10001/20000", "finite_templates_materialized": false, "fourier_log_exponent": "20001/40000", "interchange_intermediate_exponent": "40001/80000", "interchange_label_margin": "1760049/4608268803920000", "interchange_label_prime": 240007, "multiplier_executed": false, "scheduler_index": 19998, "schema": "nov24-explicit-outer-parameters/1"}
    One multiplier for every fixed 0 < kappa < 1/2. Endpoint attainment open.
    ```
- Running `PYTHONPATH=. python3 -I -B tests/test_nov24_direct.py`:
  - Ran 9 tests in 0.276s: `9/9 OK`.

---

## 3. Upstream Lean 4 Formalization Audit

### 3.1 Theorem Inventory & Status

Two Lean files are archived in PR `#8102`:

#### 1. `research/nov24-direct-multiplication/source/NearSquareRootMultiplication.lean`
- **Role:** Independent comparator challenge specification from `openai/math` (`lean/ComparatorChallenges/NearSquareRootMultiplication.lean`).
- **Declarations:**
  - Formulates Turing machine configurations: `Trace`, `Move`, `Tape`, `Config`, `Rule`, `advance`, `whole`, `bitValue`, `initialConfig`, `VisitsAtMost`, `haltingTimes`, `UniformWorstCaseSpec`, `Goal`.
  - Theorem 1: `uniformIntegerMultiplication : UniformWorstCaseSpec := by sorry`
  - Theorem 2: `goal : Goal := by sorry`
- **Audit Finding:** Contains **2 theorems, both ending in `sorry`**.
  - *Context:* This is not a proof failure; this file is the upstream competition benchmark harness (the "challenge statement"), designed to be checked against a candidate solution module.

#### 2. `research/nov24-direct-multiplication/source/Main.lean`
- **Role:** Upstream solution entry point (`lean/OAI/Computability/NearSquareRoot/Main.lean`).
- **Imports:**
  ```lean
  import OAI.Computability.NearSquareRoot.InterchangeROMUniform
  import OAI.Computability.NearSquareRoot.SelectedCRTProcedure
  import OAI.Computability.NearSquareRoot.SelectedKernelPermutation
  import OAI.Computability.NearSquareRoot.SelectedWalshProcedure
  import OAI.Computability.NearSquareRoot.UniformWorstCase
  import OAI.Computability.IntegerMultiplication.Main
  ```
- **Declarations:**
  - Theorem 1:
    ```lean
    theorem uniformMultiplication : UniformMultiplicationSpec := by
      obtain ⟨native⟩ := InterchangeROMFamily.exists_native_family
      apply uniform_of_procedures 1
      intro kind
      cases kind with
      | crt d => exact ⟨crtProcedure native 1 (by decide) d⟩
      | permutation d => exact permutationProcedure (selectedFiles native) 1 d
      | walsh d => exact walshProcedure native 1 d
    ```
  - Theorem 2:
    ```lean
    theorem uniformIntegerMultiplication : UniformWorstCaseSpec :=
      uniformMultiplicationSpec_iff_worstCase.mp uniformMultiplication
    ```
- **Audit Finding:**
  - Both theorems in `Main.lean` delegate their core substance to un-rebuilt auxiliary modules (`InterchangeROMUniform`, `SelectedCRTProcedure`, `SelectedKernelPermutation`, `SelectedWalshProcedure`, `UniformWorstCase`).
  - **Rebuild Status: UNREBUILT.** As documented in `VALIDATION.json`:
    > *"No independent Lean build or comparator run in this selection; permitted axioms in the configuration are not a report of actual proof dependencies."*
  - PR `#8102` provides a **source-level contract binding and scalar parameter check**, not a fully compiled proof replay.

---

## 4. Deep Dive: Key Components & Tape Bound

### 4.1 `SelectedWalshProcedure`
- In the construction, Walsh-Hadamard transforms over the discrete hypercube $(\mathbb{Z}/2\mathbb{Z})^k$ are carried out on 1D tapes.
- Evaluated via normalized binary templates with arity $A$, batch size $W$, and child-call count $\sigma$ satisfying:
  $$\frac{\sigma}{W} < A^\rho, \quad \text{where } \rho = \frac{20001}{40000} = 0.500025$$
- The recursive procedure groups $A$-ary tree nodes, applying in-place butterfly sweeps with bounded auxiliary head traversal.

### 4.2 `InterchangeROMUniform` & CRT Prime $p = 240007$
- Implements rectangular transposition and data interchange across non-contiguous tape tracks without paying quadratic head-travel penalties.
- Operates in an address space of dimension $D$ with reserve width $a = D - 2$.
- The recursive call count is bounded by $W m^\gamma$ with:
  $$2 m^\gamma + 2a < m^\rho, \quad \text{where } \gamma = \frac{40001}{80000} = 0.5000125$$
- **Prime Characteristic $p = 240007$:**
  - $p$ is chosen to avoid forbidden denominators in the label matrices.
  - The contraction margin:
    $$\gamma - \frac{1}{2} - \frac{3p - 1}{p^2} = \frac{1760049}{4608268803920000} > 0$$
    ensures that the label recursion strictly contracts, preventing coordinate smearing.

### 4.3 The Tape Bound and Open Endpoint ($\kappa = 0.4999 < 1/2$)
- **Linear Visited Space:** The tape head accesses at most $S \cdot n$ unique cells across all tapes before halting.
- **Worst-Case Time:** The geometric scheduler multiplexes attempts: in round $s$, candidate $i \le s$ receives $2^{s-i}$ steps.
- **Why $\kappa = 1/2$ is Open:**
  - The candidate family has exponents $\theta_j = 1/2 + 1/(j+2)$. For any fixed $\kappa < 1/2$, there exists $j$ such that $\theta_j < 1 - \kappa$.
  - At the limit $\kappa \to 1/2$, the scheduler overhead diverges: $j \to \infty$, and the implicit constant $O_\kappa$ explodes.
  - Variable-count Weak ETH rules out $O(n (\log n)^{1 - \kappa})$ for any fixed $\kappa > 1/2$, making $\kappa = 1/2$ the exact theoretical frontier.

---

## 5. Stage-B Operator Transfer to `Moissanite-Labs/siliquant`

We now derive the exact operator transfer between `CrocSwap/integer-mult-bounds#8102` (`SelectedWalshProcedure` $\times$ `InterchangeROMUniform`), `CrocSwap/applied-butterfly-mult`, and the quantization kernels of `Moissanite-Labs/siliquant` (`BlockH4`, `WHT_8`, `A_16`, `Track S106` `SphereMap`).

```
+-----------------------------------------------------------------------------------------+
|                  STAGE-B OPERATOR TRANSFER & ARCHITECTURAL INTERFACE                    |
+-----------------------------------------------------------------------------------------+
|                                                                                         |
|   CrocSwap/integer-mult-bounds#8102               Moissanite-Labs/siliquant             |
|   +-------------------------------+               +-------------------------------+     |
|   |    SelectedWalshProcedure     |  dyadic       |            WHT_8              |     |
|   |    - Binary butterfly sweep   |  factorization|  - 8x8 normalized Hadamard    |     |
|   |    - Kronecker product H_2^k  |-------------->|  - BlockH4 (diag(H_4, H_4))   |     |
|   +-------------------------------+               +-------------------------------+     |
|                   |                                               |                     |
|                   v                                               v                     |
|   +-------------------------------+  prime-stride +-------------------------------+     |
|   |     InterchangeROMUniform     |  bank-free    |           SphereMap           |     |
|   |    - p = 240007 label routing |  transpose    |  - D_r^-1 W D_c^-1 H_64       |     |
|   |    - Rectangular transpose    |-------------->|  - Quadrupole whitening       |     |
|   +-------------------------------+               +-------------------------------+     |
|                   |                                               |                     |
|                   v                                               v                     |
|   CrocSwap/applied-butterfly-mult                 Lattice Quantization Kernels          |
|   +-------------------------------+  zero-sum     +-------------------------------+     |
|   |    FLINT butterfly network    |  hyperplane   |         A_16 Lattice          |     |
|   |    - Fused twiddle loads      |  projection   |  - Conway-Sloane fast nearest |     |
|   |    - Delayed mod reductions   |-------------->|  - S^15 hypersphere shell     |     |
|   +-------------------------------+               +-------------------------------+     |
|                                                                                         |
+-----------------------------------------------------------------------------------------+
```

### 5.1 Exact Operator Transfer Mappings

#### 1. Dyadic Butterfly Factorization: `SelectedWalshProcedure` $\to$ `WHT_8` / `BlockH4`
- **Mathematical Form:**
  Both operators evaluate the discrete Kronecker power of the $2 \times 2$ Walsh matrix:
  $$H_2 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \quad WHT_{2^k} = \bigotimes_{i=1}^k H_2 = \prod_{i=1}^k \left(I_{2^{k-i}} \otimes H_2 \otimes I_{2^{i-1}}\right)$$
- **Transfer to `siliquant`:**
  - `BlockH4` (used in Beyond-LoRA butterfly adapters) is $\mathrm{diag}(H_4, H_4) = I_2 \otimes H_2^{\otimes 2}$.
  - `WHT_8` is the 3-stage dyadic butterfly $H_2^{\otimes 3}$.
  - `SphereMap` rotation $H_{64} = H_8 \otimes H_8 = H_2^{\otimes 6}$.
  - *Transfer Action:* The recursive arity-$A$ schedule of `SelectedWalshProcedure` specifies the exact bit-reversal indexing and register-allocation order to compute $H_{64}$ in integer SIMD without memory spills, applying only additions, subtractions, and dyadic shifts.

#### 2. Rectangular Array Transposition: `InterchangeROMUniform` $\to$ `SphereMap` SRAM Tile Routing
- **Mathematical Form:**
  Transposing a 2D matrix $W \in \mathbb{R}^{d_1 \times d_2}$ in bounded working memory without address collisions.
- **Transfer to `siliquant`:**
  Computing the 2D separable rotation $H_{64} W H_{64}^T$ requires row transforms, transpose, column transforms, and transpose back. `InterchangeROMUniform`'s prime-characteristic label matrices ($p = 240007$) transfer directly to GPU shared-memory tile swizzling: indexing shared memory with stride $s$ coprime to the bank count ($32$) prevents bank conflicts during matrix transposition.

#### 3. Delayed Modular Reductions & Carry Chains: `applied-butterfly-mult` $\to$ `A_16` Conway-Sloane Projections
- **Mathematical Form:**
  The Conway-Sloane nearest-point algorithm in the root lattice $A_{16} \subset \{x \in \mathbb{R}^{17} \mid \sum x_i = 0\}$ computes initial roundings $f_i = \lfloor x_i \rceil$, finds the deficiency $\Delta = \sum_{i=1}^{17} f_i$, and adjusts the $|\Delta|$ coordinates with largest rounding errors $x_i - f_i$.
- **Transfer to `siliquant`:**
  `applied-butterfly-mult`'s fused carry-propagation sweeps provide the exact vectorized branchless sort-and-adjust network needed to project 17-dimensional vectors onto $A_{16}$ in constant SIMD time.

---

## 6. Sharp Mathematical & Architectural Obstructions

Despite the algebraic isomorphisms above, four fundamental obstructions prevent naive direct transfer:

### Obstruction 1: The Non-Commutative Curvature Barrier
- **Lie Group $SO(d)$ vs. Abelian Dyadic Group $(\mathbb{Z}/2\mathbb{Z})^k$:**
  - The Walsh transforms in `SelectedWalshProcedure` form an Abelian representation of the dyadic group $(\mathbb{Z}/2\mathbb{Z})^k$. All Walsh components commute, and their eigenvalues are strictly $\pm 1$.
  - In `SphereMap` and hyperspherical quantization, weight vectors are projected onto the continuous Riemannian sphere $S^{d-1} \cong SO(d) / SO(d-1)$.
  - General orthogonal rotations $U_1, U_2 \in SO(d)$ (e.g., Givens rotations, Householder reflections, or Cayley transforms) do **not** commute:
    $$[U_1, U_2] = U_1 U_2 - U_2 U_1 \ne 0$$
  - *Consequence:* The scalar recursive interchange theorems of `InterchangeROMUniform` (which rely on independent 1D tape tracks and commuting coordinate projections) break down when composing rotations on $S^{d-1}$. Dyadic butterfly networks can only span the discrete hyperoctahedral reflection group $B_d$ (order $2^d \cdot d!$), completely failing to rotate continuous anisotropic weight covariance quadrupoles into alignment with sphere coordinate axes.

### Obstruction 2: The Metric Locality Barrier ($\mathbb{Z}/p\mathbb{Z}$ vs. Continuous $L_2$ Euclidean Norm)
- **Zero Metric Locality of the CRT:**
  - `SelectedWalshProcedure` and `InterchangeROMUniform` operate in the algebraic domain: exact modular arithmetic modulo CRT primes $p = 240007$ or integer tape symbols with zero error tolerance.
  - In `siliquant` quantization, the objective is continuous distortion minimization:
    $$\min_{\hat{W}} \| W - \hat{W} \|_F^2 \quad \text{or} \quad \min D_{\mathrm{KL}}\left(P_W \parallel P_{\hat{W}}\right)$$
  - In the ring $\mathbb{Z}/p\mathbb{Z}$, a perturbation of size $1$ can wrap around to $p-1$, causing catastrophic $O(p)$ Euclidean jump. The CRT decomposition has zero metric locality: two points that are adjacent in $\mathbb{R}$ have uncorrelated residues across modular channels.
  - *Consequence:* CRT-based multi-prime reconstruction cannot be used for lossy weight quantization where bounded perturbations must yield gracefully bounded loss degradation.

### Obstruction 3: The Memory Hierarchy Roofline Barrier (1D Head Travel vs. HBM/SRAM Bandwidth)
- **Turing Machine Spatial Traversal vs. GPU Memory Hierarchy:**
  - The theoretical speedup of PR `#8102` ($T(n) = O(n (\log n)^{1 - \kappa})$ with $\kappa < 1/2$) is achieved entirely by minimizing tape-head travel on a 1D tape. The $O(n \sqrt{\log n})$ barrier is a **spatial locality barrier of 1D tapes**, not an arithmetic operation count barrier.
  - On parallel accelerators (Apple M2 SIMD in `applied-butterfly-mult`, or NVIDIA Tensor Cores in `siliquant`), random memory access within SRAM/L2 cache does not incur linear distance penalties; execution time is bounded by the memory bandwidth roofline and cache-line transaction sizes.
  - The geometric scheduler of PR `#8102` introduces massive constant factors ($j = 19998$, $p = 240007$, round indices $s \ge 20000$) that result in catastrophic slowdown for real-time inference kernels. As demonstrated in `applied-butterfly-mult`'s benchmarks, asymptotic tape exponents have zero predictive power for real hardware FLOPs.

### Obstruction 4: The Privileged-Basis Smearing / PrivSparse Invariance Barrier
- **Destruction of Activation Sparsity:**
  - Real LLM activations exhibit extreme outliers concentrated in a small subset of "privileged" feature channels.
  - Applying a dense Walsh-Hadamard transform $WHT_8$ or `SphereMap` rotation $H_{64}$ rotates the basis such that every outlier is smeared across all 64 output coordinates:
    $$x \mapsto H_{64} x \implies \|H_{64} x\|_\infty \approx \frac{1}{\sqrt{64}} \|x\|_\infty = \frac{1}{8} \|x\|_\infty$$
  - While this smearing is beneficial for weight quantization (it eliminates weight outliers and allows uniform $A_{16}$ sphere packing), it completely destroys sparse-activation acceleration (such as `PrivSparse` or ReLU/SwiGLU sparsity), precluding fused sparse-GEMM speedups.

---

## 7. Forensic Synthesis & Final Disposition

1. **Validity of PR `#8102`:**
   - The PR is a valid, mathematically sound source-level specification and scalar-parameter verification of OpenAI's November 24 direct multiplier applied to the `integer-mult-bounds` contract.
   - All scalar parameters ($j = 19998$, $\theta = 10001/20000$, $\rho = 20001/40000$, $\gamma = 40001/80000$, $p = 240007$) satisfy all required inequalities with strictly positive slack.
   - The Python script `scripts/verify_nov24_direct.py` is float-clean, bare-assert-clean, and passes all 9 unit tests.
2. **Lean Status & Limitations:**
   - The upstream Lean files were not rebuilt.
   - The comparator challenge file `NearSquareRootMultiplication.lean` contains 2 theorems with `sorry` by design.
   - The solution file `Main.lean` declares 2 theorems whose proofs depend on un-rebuilt external modules.
   - Finite templates ($m$, label matrices, radix prime, Walsh instruction list) remain unmaterialized.
3. **Stage-B Transfer to `siliquant`:**
   - Direct transfer of dyadic butterfly scheduling and bit-reversal permutation layouts is algebraically sound and beneficial for integer SIMD execution of `BlockH4` and `WHT_8`.
   - Direct transfer of CRT modular arithmetic or 1D tape scheduling is fundamentally obstructed by non-commutative Lie group geometry, metric non-locality, and hardware roofline realities.

---

## 8. Artifact Verification & Hygiene Receipts

- **Aletheia Rules Evaluated:** R1 (Determinism), R2 (Pure-rational/integer arithmetic), R3 (Assert hygiene), R4 (Boundary testing), R5 (Machine contract).
- **CRLF Check:** 0 `\r` characters.
- **Path Hygiene:** Zero host-home occurrences, zero tilde path occurrences.
- **Code String Hygiene:** Zero unauthorized multi-mode string literals.
- **Clean State:** All external scratch caches (outside expedition repo) removed.
