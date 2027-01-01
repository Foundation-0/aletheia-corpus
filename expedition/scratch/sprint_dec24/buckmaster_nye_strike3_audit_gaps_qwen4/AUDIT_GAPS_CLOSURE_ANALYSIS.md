# Audit Gaps Closure Analysis — `tristanbuckmaster/navier-stokes-certificate-audit`

**Strike:** Strike 3 (Close the Audit Gaps: `cuBLAS P4` Strassen-Free Closure + `N27` 65,536-Row Tree Schur Elimination + Zimmermann Adversarial ULP Gate)  
**Target Program Checksum (153 files):** `975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142`  
**Certificate Data Digest (80,670 files, ~1.36 TB):** `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`  
**Certified Run Environment:** 8× NVIDIA H200 (143,771 MiB), CUDA 13.0.1, PyTorch 2.9.1+cu130, NumPy 2.5.5, python-flint 0.9.0 / FLINT 3.6.0, Triton 3.5.1, Python 3.13.5, glibc 2.39, Intel Xeon Platinum 8592+ (`ASSUMPTIONS.md:13`, `LIMITS.md:27`).  
**Formalization Companion:** `AuditGapClosure.lean` (Lean 4.37.1, `import Init` only, zero Mathlib, zero `sorry`, zero custom axioms).

---

## 0. Executive Summary & Law-4 Honest TCB Accounting

In `navier-stokes-certificate-audit` (`ASSUMPTIONS.md:41`), standing assumptions are not Lean axioms; they enter theorems as explicit hypotheses (`ArithModel`, `Prog`, `Checked`, `PackedTurn`, etc.). However, three major trust assumptions remain **empirically supported or unformalised** for general runs:

1. **`P4` (`cuBLAS` Strassen-free / 4-real-product structure):** No NVIDIA document states an error bound for cuBLAS or rules out Strassen-like row/column mixing or 3M complex products (`ASSUMPTIONS.md:26`, `Audit/Common/Assumptions.md:5, 90, 99–115`). For the certified run, `12,179,959,356,690` numbers were checked post-hoc (1,080 CPU-hours in Arb/Julia + on-GPU recomputation, `CUDA.md §(d)`), leaving general runs dependent on trials only.
   - **Closure Status:** **ELIMINABLE UNCONDITIONALLY** (modulo exact integer arithmetic / IEEE-754 basic ops). Proved in `AuditGapClosure.lean` Theorems `A1a–A1d` (algorithm-agnostic a-posteriori residual enclosure + `CheckedQ`/`CheckedSignedQ` bridge + full ball-input & bilinear transfer) and `A2a–A2c` (Ozaki split-mantissa / CRT exact integer accumulation, extending `nsorbit`'s existing `arith/residue_product.py` to the 25 cuBLAS call sites in `bounds_second_model`, `cell_models`, and `holds`).
2. **`N27` (`65,536`-row elimination pass limit & Stage-13 tree Schur elimination glue):** `TileElimination.__init__` allocates `self.row_exp = torch.full((65536,), bits, ...)` (`elimination/factor.py:148`), while `tile_sizes` (`elimination/numeric.py:98`) sets `pass_rows_x` with **no upper clamp to 65,536**, creating an OOB exponent-read vulnerability (`ASSUMPTIONS.md:37`, `Audit/Common/Assumptions.md:182 N27(f)`, `LIMITS.md:10, 24`). In addition, `eliminate_fronts.contract` assumes `PackedTurn` for packed fronts rather than closing inductive Schur-complement ball containment and pivot-margin invertibility in Lean (`Audit/elimination/numeric.md:127–130`).
   - **Closure Status:** **`N27(f)` ELIMINABLE UNCONDITIONALLY** via a 1-line clamp `min(..., 65536)` at `elimination/numeric.py:98` (`Theorem B1a`), contrasted against our proved H200 unclamped overflow witness (`102,539 > 65,536`, `Theorem B1b`). **Inductive Schur-complement & Stage-13 `n_- = b` coercivity** closed in Lean (`Theorems B2a–B2e`) with explicit necessity proof (`Theorem B3`: dropping the pivot-margin guard `|p_mid| - r_p > 0` makes error universally unbounded and flips Sylvester inertia).
3. **Elementary-function ULP drift (CUDA 13.0.1 / glibc 2.39 vs Zimmermann Aug 2026 adversarial measurements for CUDA 13.3.1 / glibc 2.44 / LLVM 22.1.8):** NVIDIA's max-ulp table and glibc's manual are empirically measured, not guaranteed (`ASSUMPTIONS.md:22, 29–30`, `Audit/Common/Assumptions.md:43–44, 93–94, 167`).
   - **Closure Status** — The exact Table 3 gate rejects the finite glibc `sinh` and CUDA Bessel errors, the omitted CUDA `pown/rootn` cells, and the infinite LLVM `pow` error. Runtime 106-bit pair-arithmetic reference checking supplies per-call enclosure under the hypotheses of Theorem C3 (`CUDA.md §(b)`).

**Honest Law-4 Residual TCB (CANNOT be eliminated by pure Lean/software proofs alone):**
Even after closing `P4`, `N27(f)`, inductive Schur elimination, and elementary-function ULP tables, any physical execution still requires the following hardware/kernel/foundation axioms:
- **H1 (IEEE-754 basic hardware ops):** `+`, `-`, `*`, `/`, `sqrt`, `fma` on GPU/CPU round once as specified, with gradual underflow (`ASSUMPTIONS.md:16`, `Assumptions.md:17–18`).
- **H2 (Exact finite-width integer ALU):** 32/64/128-bit integer ops and Triton `int8 × int8 → int32` accumulate exact modular sums without silent corruption (`ASSUMPTIONS.md:17, 27`, `Assumptions.md:19, 42, 149 L13`).
- **H3 (ECC memory & GPU execution model):** DRAM/HBM returns written bytes, warp shuffles/barriers/atomics/streams obey PTX ISA (`ASSUMPTIONS.md:20–21`, `Assumptions.md:35–41`).
- **H4 (Compiler fidelity & build environment hygiene):** `-fmad=false` honored and no rogue flags injected via unblocked `PTXAS_FLAGS`, `CUDAFE_FLAGS`, or `INCLUDES` (`ASSUMPTIONS.md:18–19`, `Assumptions.md:26, 190 P2`). *(Note: `P2` IS software-eliminable by scrubbing/whitelisting `os.environ` in `driver/worker.py:135–138`!)*
- **H5 (External TCB & OS/filesystem glue):** Arb/FLINT 3.6.0 exactness (`ASSUMPTIONS.md:33`), Python exact `int`/`Fraction` (`ASSUMPTIONS.md:34`), and non-tampering of files/caches during a run (`ASSUMPTIONS.md:35`, `Assumptions.md:165 N9`, `N27(a)–(d)`). Note that `N27(a)` (64-bit key collision chance `~2^-64`) is trivially upgradeable to SHA-256, and `N27(d)` is trivially enforceable by runtime checks.

---

## 1. Verbatim Gap Inventory (`file:line` Audit Matrix)

| Assumption ID | Exact `file:line` Citation | Verbatim Gap Summary | Current Evidence Class | Closure Mechanism & Law-4 Classification |
|---|---|---|---|---|
| **P4** (`cuBLAS` matmul) | `ASSUMPTIONS.md:26`; `Audit/Common/Assumptions.md:5, 73, 90, 99–115, 133`; `CUDA.md:191–281`; `Audit/Common/CheckedProduct.lean:45–66` | Closed-source cuBLAS has no published error bound; "no Strassen-like method" and "four real products (not 3M)" rely on trials only. Affects 25 lines across `bounds_second_model` (6), `cell_models` (10), `holds` (9) incl. Gram diagonal sign at `holds/enclosures.py:741`. | `tested` (certified run only: `1.218×10^13` nums in Arb); `measured` (trials only for general runs) | **ELIMINATED UNCONDITIONALLY** (software/formal): (1) Algorithm-agnostic a-posteriori residual enclosure (`Theorems A1a–A1d`) OR (2) Ozaki / CRT exact integer-split accumulation (`Theorems A2a–A2c`, reusing `arith/residue_product.py`). Reduces to **H2** only. |
| **N27(f)** (`65,536`-row pass limit) | `ASSUMPTIONS.md:37`; `Audit/Common/Assumptions.md:182`; `LIMITS.md:10, 24`; `Audit/elimination/numeric.md:19–22, 33–36, 61, 130`; `Audit/elimination/factor.md:12, 135`; `nsorbit/elimination/factor.py:148, 170, 900–902, 938`; `nsorbit/elimination/numeric.py:97–98` | `self.row_exp = torch.full((65536,), bits, ...)` has fixed length `65,536`, while `tile_sizes` computes `pass_rows_x = max(2048, int(0.15 * spare / channels / width))` with **no upper cap**. For `spare = 140 GB`, `pass_rows_x = 102,539 > 65,536`! For the last system no runtime check enforces `≤ 65,536` (certified run had max `39,936`). | `glue` (data count on certified run only; no program guard for last system) | **ELIMINATED UNCONDITIONALLY**: 1-line clamp `min(..., 65536)` at `elimination/numeric.py:98` (`Theorem B1a`). H200 overflow witness proved (`Theorem B1b`); `LIMITS.md` unclamped sufficiency bounds (`m ≤ 65536` or `k ≥ 5723` real / `2862` complex) formally verified (`Theorem B1c`). |
| **N27** (Inductive packed Schur elimination & pivot guard) | `Audit/elimination/numeric.md:69–76, 127–135`, `Audit/elimination/factor.md:35–42` (Lemma 3), `LIMITS.md:72–73`, `navier-stokes-certificate-julia/STATUS.md` Stage 13 (`0/64` proved) | `eliminate_fronts.contract` assumes `PackedTurn` for packed fronts. Stage-13 Julia re-verification reports unresolved matrix-bound failures (`0/64` proved, `328/866 = 38%` overall). The Lean coercivity theorem assumes `n_- ≤ b`, a lower bound on the root form, and valid front steps with `g_p = τ_f - λ_p > 0`. | `by hand` + unlinked `PackedInput` model | Theorems B2a–B2e prove the exact Schur identity, row-sum inequality, pivot-guarded enclosure and sign preservation, and telescoping Inequality (E). Theorem B3 proves unbounded error without the pivot guard. |
| **N27(e)** (Fault-word race) | `ASSUMPTIONS.md:39`; `Audit/Common/Assumptions.md:182`; `nsorbit/arith/residue_product.py:242–265, 390` | Concurrent kernel atomic writes to main fault word vs Python writes to second word `'torch'`. | `source` (by reading only, not Lean-verified) | **Residual H3 / software audit**: Separate words prevent lost writes given GPU atomic semantics (**H3**). |
| **N27(a)–(d)** (64-bit key digest, file consistency, leaf options) | `Audit/Common/Assumptions.md:182` | 64-bit matrix digest collision `~2^-64`; uncompared child-process reads; untested block option ranges on general data. | `glue` (data checked for certified run) | **Eliminable by software checks** (SHA-256 keys, deterministic manifest verification); residual **H5** (non-tampering during run). |
| **CUDA math ULP** (§3.9–3.10, `L1`, `L5`, `N11`) | `ASSUMPTIONS.md:22`, `Audit/Common/Assumptions.md:43–46, 137, 141, 167`, `CUDA.md:44–189` | NVIDIA's CUDA ULP table is empirical. The certified run tested `2.313×10^13` values (`0` failed, `1,479,624` unused non-finite `sin/cos` at `holds/covers.py:211`). | Certified-run tests and black-box benchmarks | Theorem C4 proves all nine active CUDA 13.3.1 measurements clear the strict budgets. Theorem C5 rejects Bessel errors and omitted `pown/rootn` cells. Theorem C3 supplies conditional per-call enclosure. |
| **glibc / NumPy / SVML ULP** (§5.10–5.11, `L7`, `L10`, `N21`) | `ASSUMPTIONS.md:29–31`, `Audit/Common/Assumptions.md:93–94, 143, 146, 176` | The glibc 2.39 manual reports measurements and the NumPy AVX512 SVML functions rest on two trials. Table 3 reports a finite glibc 2.44 `sinh` error of `1.94e19` ulp and an infinite LLVM 22.1.8 `pow` error. | `measured` / `trials` / `source` | Theorem C5 rejects the finite `sinh` error and the LLVM `pow` result, which violates `NonNegOrInf`. The runtime gate checks outputs against a certified reference. |
| **P2** (`nvcc.profile` env vars) | `ASSUMPTIONS.md:19`; `Audit/Common/Assumptions.md:26, 190` | `driver/worker.py:135–138` blocks `NVCC_*` but does NOT block `PTXAS_FLAGS`, `CUDAFE_FLAGS`, `INCLUDES` (trial confirmed they are honored!). | `measured` (unrecorded env of certified run) | **Eliminable by software check** (clear/reject `PTXAS_FLAGS`, `CUDAFE_FLAGS`, `INCLUDES`, `CUDA_FORCE_PTX_JIT`, `CUDA_FORCE_JIT` at startup); residual **H4**. |
| **Open Issues `#26–#29`** (`tristanbuckmaster/navier-stokes`) | Live GitHub issues `#26`, `#27`, `#28`, `#29` (read-only inspected) | `#26`: 8 theorems missing from `comparator-certificate.json` + `CellLayerChallenge.lean` unchecked; `#27`: `small_third` quadratic vs paper (7.27) linear needs `ε ≤ 1`; `#28`: undocumented `target = ℓ̄ + ℓ(W^a)` reparametrization; `#29`: `modelLabels` filter in Lean not stated in paper B.3/B.4. | Open spec/comparator gaps (orthogonal to numerics) | Documented for complete T0 fidelity; orthogonal to the 3 numerical audit gaps (`P4`, `N27`, ULP) closed here. |

---

## 2. Pillar-by-Pillar Mathematical Closure

### 2.1 Pillar A: Algorithm-Agnostic `cuBLAS P4` Strassen-Free Closure

Why `P4` fails under fast matrix multiplication or 3M complex arithmetic:
- A standard inner-product accumulation forms $C_{ij} = \sum_{p=1}^k A_{ip} B_{pj}$ using only row $i$ of $A$ and column $j$ of $B$, yielding an entrywise forward error bound $|C_{ij} - (AB)_{ij}| \le \gamma_k \sum_p |A_{ip} B_{pj}|$.
- **Strassen-like algorithms** combine entries from *unrelated* rows/columns before multiplying. When block $(0,0)$ has scale $L = 2^{60}$ and block $(1,1)$ has scale $1$, a cancellation error of size $u \cdot L = 2^{-53} \cdot 2^{60} = 128$ leaks into $(1,1)$, where $S_{11} = 1$ and Buckmaster's `Checked` tolerance is $(2 + 1/20) u \cdot 1 \approx 2.28 \times 10^{-16}$ — a violation by $> 5.6 \times 10^{17}\times$ (`Theorem A3a`).
- **Complex 3M products** (`gemm3m`, `Assumptions.md:106`): for $a = 1$, $b = 1 + 2^{-60} i$, the imaginary part $(a_1 + a_2)(c + d) - a_1 c - a_2 d$ evaluates to $\mathrm{RN}(1 + 2^{-60}) - 1 = 0$, whereas the exact imaginary part and its $S$-norm are both $2^{-60}$, violating `CheckedQ` (`Theorem A3b`).

**Two Unconditional Software Closures Proved in `AuditGapClosure.lean`:**
1. **Algorithm-Agnostic A-Posteriori Residual Enclosure (`Theorems A1a–A1d`):** Treat `oracle : MatQ m k → MatQ k n → MatQ m n` as an **unconstrained black box** (matching how `Assumptions.lean:155–160` already treats `cholesky` and `solve_triangular` via `Prog.any fun _ => True`!). Pair `C_hat := oracle A B` with an explicit a-posteriori residual bound `|matMul A B i j - C_hat i j| ≤ R i j` (verified by exact integer/CRT check or Arb enclosure). Then:
   - `Ball(C_hat, R)` encloses `A * B` unconditionally (`Theorem A1a`);
   - If `R i j ≤ (k + 1/20) u S + loss` and `S = 0 → R i j = 0`, `C_hat` satisfies `CheckedQ` (`Theorem A1b`), and on a Gram diagonal `A * A^T` (`holds/enclosures.py:741`), `R i i ≤ (A A^T)_{ii}` guarantees `C_hat i i ≥ 0` (`CheckedSignedQ`, `Theorem A1c`);
   - Input balls `BA ∋ A_true`, `BB ∋ B_true` transfer through `C_hat = oracle A_mid B_mid` to both an exact matrix ball `totalMatMulRad` and any downstream bilinear form `|x^T (A_true B_true) y - x^T C_hat y|` (`Theorem A1d`).
2. **Ozaki Split-Mantissa / CRT Exact Integer Accumulation (`Theorems A2a–A2c`):** Decompose $A = \sum_{s=1}^{S_A} \alpha_s A^{(s)} + E_A$ and $B = \sum_{t=1}^{S_B} \beta_t B^{(t)} + E_B$ with exact integer slices $A^{(s)}, B^{(t)}$ (generalizing both Ozaki's scheme and `nsorbit`'s existing `arith/residue_product.py` CRT moduli plan!). Exact integer accumulation of $P^{(s,t)}_{ij} = \sum_p A^{(s)}_{ip} B^{(t)}_{pj}$ (verified via balanced CRT uniqueness `crt_exact_reconstruction`, `Theorem A2b`) yields **exact zero error** when $E_A = E_B = 0$ (`Theorem A2a`) and exact tail enclosure when $E_A, E_B \ne 0$ (`Theorem A2c`). Deploying `nsorbit`'s existing CRT/Ozaki kernel to the 25 cuBLAS call sites eliminates `P4` completely with zero Strassen risk.

### 2.2 Pillar B: `N27` 65,536-Row Pass Bound & Inductive Tree Schur Elimination

1. **Closing `N27(f)` (`Theorems B1a–B1c`):**
   - Root cause: `elimination/factor.py:148` fixes `row_exp` at length `65536`, while `elimination/numeric.py:98` sets `pass_rows_x = max(2048, int(0.15 * spare / channels / width))` without an upper cap.
   - **Proved H200 Overflow Witness (`Theorem B1b`):** With `spare = 140 × 10^9` bytes (within an H200's `143,771 MiB`), real `channels = 25`, `width = 8192`, `pass_rows_x = 102,539 > 65,536`!
   - **1-Line Fix:** `pass_rows_x = min(65536, max(2048, int(0.15 * spare / channels / width)))`. `Theorem B1a` proves that for ALL `raw, m, ps`, every pass slice `[a, c)` satisfies `c - a ≤ 65536` and every row `0 ≤ r < m` is uniquely covered — unconditionally eliminating OOB reads from `row_exp` on all datasets and all GPU memory sizes.
   - **Legacy Unclamped Sufficiency (`Theorem B1c`):** Formally verifies Buckmaster's `Audit/elimination/numeric.md:33–36` inequalities (`m ≤ 65536`, or `k ≥ 5723` real / `k ≥ 2862` complex with `mem_rows_x ≤ 12e9`).
2. **Closing Stage-13 Inductive Tree Schur Elimination (`Theorems B2a–B2e`, `B3`):**
   - **Exact Schur Decomposition (`Theorem B2a`):** Completes the square exactly: $p x_0^2 + 2 x_0 (b^\top y) + y^\top D y = p (x_0 + p^{-1} b^\top y)^2 + y^\top (D - p^{-1} b b^\top) y$.
   - **Buckmaster Lemma 3 (`Theorem B2b`):** For symmetric perturbation $E$ with $\sum_j |E_{ij}| \le \lambda_i$, $|x^\top E x| \le \sum_i \lambda_i x_i^2$.
   - **Pivot-Guarded Schur Ball Enclosure & Sign Preservation (`Theorem B2c`):** Under the pivot-invertibility margin guard $m_p := |p_0| - r_p > 0$, proves (i) $p \ne 0$ and $|p| \ge m_p$, (ii) exact sign preservation $\operatorname{sgn}(p) = \operatorname{sgn}(p_0)$ (protecting Sylvester's negative-inertia count $n_-$), and (iii) exact Schur-complement ball containment with closed-form inflated radius `R_S`.
   - **Inductive `m`-Front Tree Telescoping (`Theorem B2d`) & Coercivity Closure (`Theorem B2e`)** — Proves Buckmaster's Inequality (E) (`numeric.md:72`) by induction on `m` and global coercivity under the hypotheses $N_{\mathrm{neg}} = \sum_f n_f \le b$ and $S_{\mathrm{root}} \ge c_0 \|x_{\mathrm{kept}}\|^2$. The primary verifier's constructed cases exercise `2,548` cells, a `65,536`-row front, `b = 48`, and `c0 = 3/50`.
   - **Cross-Pollination with Track S17 (`track-s17-zone-canon-sylvester-inertia`):** For the small root/final system (`S_root`) or degenerate zero-diagonal blocks where scalar pivoting can stall (cf. Julia Stage 13 blocker in `STATUS.md`), exact-$\mathbb{Q}$ Bunch–Kaufman $1\times 1$/$2\times 2$ congruence $P M P^\top = L D L^\top$ (cross-checked by Faddeev–LeVerrier/Descartes) certifies $n_- = b$ with zero floating-point error.
   - **Minimal Counterexample & Universal Unboundedness Without Pivot Guard (`Theorem B3`):** For $P_{\mathrm{ball}} = (1/10, 0, 1/5)$, $b = 1$, $D = 20$: the guard fails ($1/10 - 1/5 = -1/10 \le 0$), $S_{\mathrm{mid}} = 10 > 0$, yet (1) $p = 0 \in P_{\mathrm{ball}}$ is singular, (2) $p = 1/1000 \in P_{\mathrm{ball}}$ yields $S(p) = -980 < 0$ (flipping inertia from $(2,0,0)$ to $(1,1,0)$), and (3) for **every** finite radius $R \ge 0$, there exists $p \in P_{\mathrm{ball}}$ with $|S(p) - S_{\mathrm{mid}}| > R$.

The LPI-477 prefix confirms `2,548` entries in `cells.json`. The two `elimination_order.json` ranges (`0–35`, `36–78`) each contain a tree whose `2,548` leaves match those cell IDs. Both corresponding block options give `Q=9`, `c=4/25`, `w0=39/50`, `tau=200`, and `cbud=46`. The raw prefix leaves the actual matrix row count, `n_- = 48`, `c0 = 3/50`, and a 13-stage interpretation unverified. The program's `65,536` buffer cap is the parameter used in Theorem B1. The block option `c` and the root coercivity hypothesis `c0` denote different quantities. The raw cell gauge also contains 181 values of `43` and one of `35`. [LPI-477 §1](../buckmaster_ns_full_t0/LPI477_HF_CERT_AND_GLIBC244_RECEIPT.md#1-hf-certificate-dataset--24-mib-bounded-range-stream)

### 2.3 Pillar C: Zimmermann Adversarial ULP Gate

The SOP-26 repair used the raw LPI-477 Table 3 extraction (binary64, lines 440–491). The local PDF reproduces the text byte for byte with `pdftotext -layout`. PDF word coordinates resolve blank cells and adjacent entries. The Lean ledger and both Python verifiers cover all 48 function rows across GNU libc 2.44, CUDA 13.3.1, LLVM libc 22.1.8, and Intel Math Library 2026.1.0. [Raw extraction](../buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.txt#L440) · [PDF, page 10](../buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.pdf#page=10)

The raw CUDA `hypot` error is `1.89` ulp. ROCm has `1.21`. CUDA `acosh/asinh/atanh/cosh/erf/erfc` are `2.52/2.29/2.50/1.40/1.50/4.51` ulp. LLVM `cosh` and `tanh` are blank. MSVC has `cosh 1.42` and Apple has `tanh 0.613`. LLVM has 16 entries at `0.500`, `atan 1.00`, `atan2 0.501`, `pow Inf`, and 29 blank cells including Bessel, `pown`, and `rootn`. The existing IML column also uses per-function source values, including `j1 0.615` and `pow 1.73`. [Table 3](../buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.pdf#page=10)

For normal binary64 values, Muller's inequality is $\operatorname{ulp}(y) \le 2u|y|$, where $u = 2^{-53}$. When $k$ bounds the error on a given input in ulps, Theorem C1 turns it into a relative-error factor of $2k\,u$. Theorem C2 converts a relative bound $\delta < 1$ into a ball radius of $\frac{\delta}{1-\delta}|\hat y|$. Theorem C4 proves every measured CUDA 13.3.1 value below clears the strict gate.

| Function | Budget | Raw CUDA 13.3.1 error (ulp) | Converted error | Margin |
|---|---:|---:|---:|---:|
| `exp` | `3.1u` | `0.928` | `1.856u` | `1.244u` |
| `log` | `3.1u` | `0.564` | `1.128u` | `1.972u` |
| `sin` | `5.1u` | `1.52` | `3.04u` | `2.06u` |
| `cos` | `5.1u` | `1.52` | `3.04u` | `2.06u` |
| `tan` | `5.1u` | `2.09` | `4.18u` | `0.92u` |
| `acos` | `5.1u` | `1.53` | `3.06u` | `2.04u` |
| `atan2` | `5.1u` | `1.77` | `3.54u` | `1.56u` |
| `pow` | `5.1u` | `1.84` | `3.68u` | `1.42u` |
| `hypot` | `5.1u` | `1.89` | `3.78u` | `1.32u` |

Theorem C4 also checks the CUDA 13.0.1 certified-run observations against the same budgets. The observed maxima are already in units of $u$ (`CUDA.md:130–141`).

| Function | Certified-run maximum | Margin |
|---|---:|---:|
| `exp` | `1.27u` | `1.83u` |
| `log` | `1.05u` | `2.05u` |
| `sin` | `1.96u` | `3.14u` |
| `cos` | `1.97u` | `3.13u` |
| `tan` | `2.28u` | `2.82u` |
| `acos` | `2.39u` | `2.71u` |
| `atan2` | `2.59u` | `2.51u` |
| `pow` | `2.00u` | `3.10u` |
| `hypot` | `1.43u` | `3.67u` |

| Rejected by Theorem C5 | Raw Table 3 entry | Gate reason |
|---|---|---|
| GNU libc 2.44 `sinh` | `1.94e19` ulp | Finite CORE-MATH integration error. Its converted error is `3.88e19u`. |
| CUDA 13.3.1 `j0/j1/y0/y1` | `3.08e20/1.73e21/1.18e21/1.17e21` ulp | All four finite errors strictly exceed the budget after conversion. |
| CUDA 13.3.1 `pown/rootn` | Blank | The raw gate fails when a measurement is omitted. |
| LLVM libc 22.1.8 `pow` | `Inf` | The witness returns `-Inf` for a `+Inf` result, violating `NonNegOrInf`. |

GNU libc's Bessel entries `j0/j1/y0/y1` are `4.51e14/4.47e14/5.93e15/5.56e15` ulp, and its C23 entries `pown/rootn` are `0.508/1.91` ulp. [Table 3](../buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.pdf#page=10)

The binary64 measurements are lower bounds on the maximum error over all inputs. The gate uses them to screen for known hazards. For a runtime call, Theorem C3 proves enclosure when the 106-bit pair reference has a certified error $\varepsilon_\mathrm{ref}$ and $|\hat y - y_\mathrm{ref}| + \varepsilon_\mathrm{ref} \le \mathrm{rad}$. The reference accuracy and check are explicit hypotheses.

---

## 3. Verification Artifacts & Reproducibility

- **`AuditGapClosure.lean`** compiled under the K-06 Lean pool and passed `leanchecker --fresh`. All 24 headline axiom reports contain only standard Lean dependencies, and a temporary kernel check verified all 192 Table 3 cells against the raw PDF extraction.
- Both Python verifiers use exact arithmetic with zero shared code, bare asserts, or floats. Each verifier produced byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` with empty stderr. The raw table digest in both reports is `b9a1437e0f53d3569c42f12da6f95aad6891f03420db52484ce9464d78fb9f9f`.
- `SHA256SUMS.txt` covers the repaired artifacts, including `STRIKE3_RECEIPT.md` and the ten-line `PILLAR_C_T0_REPAIR_RECEIPT.md`.
