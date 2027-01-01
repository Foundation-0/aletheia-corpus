# BUCKMASTER × ZIMMERMANN — T0 DEEP MAP

**SOP-9 / SOP-10 / SOP-18 / SOP-19 / SOP-27 | Read-only analysis (SOP-23) | No `lake build`, no GPU jobs**
**Date context: 31 December 2026 | Workspace: `portals_dec31_buckmaster_glibc_rudd/`**

---

## 0. SCOPE & SOURCES INVENTORIED

### 0.1 Local files inspected (all)

| Path | Size | Role |
|---|---|---|
| `buckmaster/navier-stokes-certificate-audit/ASSUMPTIONS.md` | 7,747 B, 41 lines | Summary table of standing assumptions |
| `buckmaster/navier-stokes-certificate-audit/Assumptions.lean` | 8,903 B, 168 lines | Lean formalisation of subset of assumptions |
| `buckmaster/navier-stokes-certificate-audit/README.md` | 15,824 B, 197 lines | Audit methodology, scope, results |
| `buckmaster/navier-stokes-certificate-audit/tree.json` | — | 1,018 entries: 807 `.lean` + 152 `.md` + support |
| `buckmaster/navier-stokes-certificate-julia/STATUS.md` | 19,689 B, 281 lines | Julia re-verification: 328/866 conditions (38%) |
| `buckmaster/navier-stokes-certificate-julia/stages.toml` | 4,172 B, 184 lines | Machine-readable stage status |
| `buckmaster/navier-stokes-certificate-julia/README.md` | (fetched) | Julia repo overview |
| `buckmaster/navier-stokes/prs.json` | — | PR #4 open; PRs #10–#25 closed |
| `buckmaster/navier-stokes/tree.json` | — | 2,481 entries: 2,271 `.lean` + `certificate/nsorbit/` (187 paths) |
| `buckmaster/hf_README.md` | — | HF dataset card: 1.4 TB in 7 parts |
| `buckmaster/hf_dataset.json` | — | HF API metadata |
| `buckmaster/mastodon_status.json` | — | Buckmaster announcement thread (5 posts) |
| `zimmermann/glibc244.txt` | 67,187 B, 3,169 lines | Full text of Gladman/Innocente/Mather/Ozaki/Zimmermann, Aug 2026 |

### 0.2 Remote files fetched via `curl` (read-only)

| URL | Role |
|---|---|
| `raw.githubusercontent.com/tristanbuckmaster/navier-stokes-certificate-audit/main/CUDA.md` | 281 lines — CUDA/cuBLAS error-bound treatment |
| `.../main/Audit/Common/Assumptions.md` | 200 lines — full standing-assumptions catalogue (L1–L20, N1–N33, P1–P5) |
| `.../main/Audit/Common/Sources.md` | Source/document links for every assumption row |
| `.../main/LIMITS.md` | 123 lines — data conditions not tested by program |
| `.../main/RESULTS.md` | 131 lines — what the audit establishes, stage by stage |
| `raw.githubusercontent.com/tristanbuckmaster/navier-stokes/main/README.md` | Main repo README |
| `raw.githubusercontent.com/tristanbuckmaster/navier-stokes-certificate-julia/main/README.md` | Julia repo README |
| `api.github.com/repos/tristanbuckmaster/navier-stokes/pulls?state=all` | 16 PRs (#4 open, #10–#25 closed); **no PR #1 exists** (numbering starts at #4) |

### 0.3 HF dataset (metadata only — tarballs NOT downloaded per SOP)

- **Dataset:** `tristanbuckmaster/navier-stokes-certificate` (HF)
- **Size:** 1,362,896,250,880 bytes (~1.4 TB), 7 parts (`alpha1.tar.part00`–`part06`)
- **Contents:** 80,670 data files — DSS profile + weights/meshes for coercive estimate + finite-rank part
- **SHA256 of `SHA256SUMS`:** `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`
- **Created:** 2026-12-31T20:34:04Z; **lastModified:** 2026-12-31T21:57:16Z

---

## 1. BUCKMASTER AUDIT — COMPLETE ASSUMPTION CATALOGUE

### 1.1 Architecture: three repos, three roles

```
tristanbuckmaster/navier-stokes          ← Paper (89pp) + Lean formalization (2,271 files, ~600K lines) + certificate/nsorbit (153 Python/CUDA source files)
         │
         ├── tristanbuckmaster/navier-stokes-certificate-audit   ← Function-by-function numerical audit: 807 Lean files + 152 markdown "pages"
         │                                                          Proves error bounds for models of the program's functions
         │
         └── tristanbuckmaster/navier-stokes-certificate-julia   ← Independent Julia re-verification: 328/866 conditions (38%), stages 1–5 complete
```

**Program checksum (153 files):** `975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142`
**Data digest:** `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`
**Certified run:** 8× NVIDIA H200, CUDA 13.0.1, PyTorch 2.9.1+cu130, NumPy 2.5.5, FLINT 3.6.0, Triton 3.5.1, Python 3.13.5, glibc 2.39, Intel Xeon Platinum 8592+. Ended PASS on 30 Dec 2026.

### 1.2 The Lean formalisation strategy: `ArithModel` + `Prog`

From `Assumptions.lean` (local, lines 1–168) and `Audit/Common/Assumptions.md` (fetched):

> "In Lean none of these facts is an axiom. They enter as hypotheses of the theorems."
> — `ASSUMPTIONS.md` line 41

- **`ArithModel`** (`M`): a typeclass variable in every theorem representing "any arithmetic that rounds as IEEE 754 says." Theorem `arith_exists : Nonempty ArithModel` proves IEEE 754 itself is one such model.
- **`Prog α`**: a library function is modelled as "the set of all results its documentation allows," with an `exists_*` lemma that at least one result exists. A theorem about a caller holds for *every* library that keeps to the document.
- **`Float64Val`**: inductive type `finite (val : ℚ) (bounds)` | `posInf` | `negInf` | `nan`. The sign of zero is deliberately not recorded.

### 1.3 Complete assumption inventory (from `Audit/Common/Assumptions.md`, fetched)

#### Section 1 — Rounded arithmetic (IEEE 754)
| # | Assumption | Evidence class | Lean coverage |
|---|---|---|---|
| 1.1 | `+`, `−`, `×`, FMA, `÷`, `√` of doubles: exact result rounded once, to nearest/up/down as named. Gradual underflow below 2⁻¹⁰²². Overflow → ±∞. | specification (IEEE 754, CUDA Guide 13.0) | `ArithModel`; `arith_exists` |
| 1.2 | Integer ops of 32/64/128 bits exact modulo word size | specification (PTX ISA) | none yet |
| 1.3 | Sign of zero not recorded in Lean | audit choice | `Float64Val` |

#### Section 2 — Compiler
| # | Assumption | Evidence class | Lean coverage |
|---|---|---|---|
| 2.1 | Card compiler executes written ops in written order; no FMA merging (`-fmad=false` at `arith/build.py:23`) | specification (compiler flag) + test | definitions have one step per op |
| 2.2 | No compiler option enters via env vars (`NVCC_*` blocked at `driver/worker.py:135-138`; `PTXAS_FLAGS`/`CUDAFE_FLAGS`/`INCLUDES` NOT blocked — **P2 gap**) | measured (record of certified run only) | none |
| 2.3 | PyTorch/Triton/NumPy precompiled parts MAY merge ops inside one call | source (nvcc docs: merging is default) | counts hold with/without merging |

#### Section 3 — Card (GPU) hardware model
| # | Assumption | Evidence class | Lean coverage |
|---|---|---|---|
| 3.1 | Warp shuffle: thread `i` gets word of thread `i xor k` (all 32 participate) | specification | `Assume.cuda.shfl_xor` |
| 3.2 | Threads `32w…32w+31` form warp `w`; `32 ∣ B` | specification | `Assume.cuda.by_warp` |
| 3.3 | Shared memory + barriers: after barrier all threads see prior writes. Out-of-bounds write → nothing known. OOB read → any word. | specification | `Assume.cuda.write_shared`, `Assume.cuda.read_shared` |
| 3.4 | Atomic ops lose no change (if all changes atomic). Non-atomic read-modify-write NOT covered. | specification | none yet |
| 3.5 | Stream ordering; cross-stream only via events | specification | none yet |
| 3.6 | Kernel args ≤ 32,764 bytes | specification | none yet |
| 3.7 | Card memory returns what was written (ECC on, tested) | specification + test | not stated |
| 3.8 | Triton int8→int32 matmul exact while no partial sum overflows | source + specification | none yet |
| **3.9** | **CUDA `hypot` (complex modulus): ≤ 2 ulp from correctly-rounded → ≤ ~5u from exact. NVIDIA table is measured, NOT guaranteed.** | specification (measured table) | `Assume.cuda.abs` |
| **3.10** | **CUDA math functions: `exp`/`log`/`log2`/`log1p`/`cosh` ≤ 1 ulp (≤3.1u); `sin`/`cos`/`tan`/`asin`/`acos`/`atan`/`atan2`/`sinh`/`pow` ≤ 2 ulp (≤5.1u); `asinh` ≤ 3 ulp (≤7u). NVIDIA states these come from tests, not guaranteed.** | specification (measured table) | none yet (tested value-by-value for certified run, see §1.5) |

#### Section 4 — Range monitor
| # | Assumption | Lean coverage |
|---|---|---|
| 4.1 | PyTorch `TorchDispatchMode` intercepts every op of the thread | none yet |
| 4.2 | NumPy reports overflow/underflow/div0/invalid via `seterr`. Complex modulus and `tanh` never report. `@`/`einsum`: nothing assumed (L9). | none yet |
| 4.3 | PyTorch composite functions reach monitor as individual ops | none yet |
| 4.4 | Monitor's own ops inside `__torch_dispatch__` not re-intercepted | none yet |

#### Section 5 — Libraries (the critical floating-point gap)

| # | Assumption | Evidence | Lean coverage |
|---|---|---|---|
| 5.1 | PyTorch/NumPy entrywise `+ − × √` rounded once | IEEE 754 + source | `ArithModel` |
| 5.2 | PyTorch array÷scalar: **two** roundings (RN(1/c) then ×), error ≤ 2u+u² | source (PyTorch 2.9.1) | none yet |
| 5.3 | NumPy array÷array: rounded once | source + C11 F.3 | none yet |
| 5.4 | `maximum`/`max`: result is one entry, NaN propagated | spec + source | `Assume.torch.max`, `Assume.torch.maximum` |
| 5.5 | `sum` of n entries: n−1 rounded adds in unknown order | source (PyTorch 2.9.1) | `Assume.torch.sum`, `sum_lower`, `sum_small` |
| 5.6 | `x.mean(0)`: sum then one rounded multiply by RN(1/N) | source | `adjoint.norms.NC.torch_mean` |
| 5.7 | `x ** y` (y>0 finite): only from below; ≥ (1−6u)·x^y − 2⁻¹⁰⁰⁰ | source + CUDA table | `adjoint.norms.NC.torch_power` |
| **5.8** | **cuBLAS matmul: each entry = sum of rounded products in some order, NOT Strassen-like. Four real products for complex (or three, bounds C1–C3). NO DOCUMENT EXISTS. Only trials support this (P4).** | **NO DOCUMENT. Trials only.** | `Checked` in `Audit/Common/CheckedProduct.lean` (weaker form) |
| 5.9 | `cholesky`, `solve_triangular`, `eigh`, solvers: **NOTHING assumed** — output enclosed/tested later | — | `Assume.torch.cholesky`, `Assume.torch.solve_triangular` (both `Prog.any fun _ => True`) |
| 5.10 | C library (glibc 2.39) on processor: `hypot`/`pow`/`exp`/sin/cos/asin/acos/log ≤ 1 ulp; `cosh`/`log2` ≤ 2 ulp; `tan`/`atan2` from source comments (0.62/0.56 ulp) | manual (measured, not guaranteed) | none yet |
| 5.11 | NumPy complex modulus ≤ 3.25u; `hypot` ≤ 3u; powers ≤ 3u; `cosh`/`log2` ≤ 5u | source + glibc manual; SVML functions rest on **two trials only** (L7) | none yet |
| 5.12 | Arb (FLINT): every ball contains exact result; comparison true only if holds for all points | specification (FLINT 3.6.0) | none yet |
| 5.13 | Arb midpoint → nearest double (correctly rounded) | FLINT docs + source | none yet |
| 5.14 | NumPy `longdouble` = 64 binary digits on x86 | NumPy docs | none yet |

**Complex product bounds (C1–C3)** — from `Assumptions.md` §5 below the table:
- **Four real products:** `|X'−X| ≤ √2·γ_{2n}·E` where `γ_m = (1+u)^m − 1`, `E = Σ|a_j||b_j|`
- **Three real products (C1):** `|X'−X| ≤ √10·γ_m·E`, each part ≤ `3·γ_m·E`, `m = 3n+2` worst-case
- **Three real products, one factor real (C2):** `|X'−X| ≤ 3·γ_m·E`, `m = 2n'+1`
- **Both factors real (C3):** real part = usual sum; imaginary part = 0 or difference of two sums
- **Counterexample for 3-product:** `a=1, b=1+2⁻⁶⁰i` → imaginary part computes as 0 but exact value is 2⁻⁶⁰
- Lean proofs: `Hand.c1`, `Hand.c2`, `Hand.c3`, `Hand.good_three`, `Hand.good_four` in `Audit/Common/HandConstants.lean`

#### Section 6 — Python & storage
| # | Assumption | Lean coverage |
|---|---|---|
| 6.1 | Python ints/fractions exact; conversion to double is round-to-nearest | not stated |
| 6.2 | `Fraction(x)` exact; `Fraction(repr(x))` is NOT (`holds/merge.py:39`) | not stated |
| 6.3 | Doubles survive file write/read unchanged | not stated |
| 6.4 | Failed `require` raises; errors caught at specific lines | `Prog.require` |

#### Section 7 — Explicitly NOT assumed
- That no result is too small/large where no monitor runs
- That error tables hold for other cards/versions than the certified run

#### Section 8 — Facts L1–L20, N1–N33, P1–P5 (selected high-signal entries)

| ID | Fact | Evidence class |
|---|---|---|
| **L1** | PyTorch complex ops on card: modulus ≤5.1u, product ≤2.83u, quotient ≤6.5u, root ≤14.7u, sin/cos ≤11.1u·cosh(Im), exp ≤9.01u. **12 smallest complex numbers have positive modulus — tested exhaustively (all 12).** | source + docs + 1 exhaustive trial |
| **L5** | PyTorch real powers: `x²`=1 rounding, `x³`=2, `x^0.5`=root, others ≤5.1u. `vector_norm` error ≤ (n/2+4)u. | source + CUDA table |
| **L7** | NumPy: powers ≤3u, `hypot` ≤3u, complex modulus ≤3.25u, sin/cos ≤3u, complex sin/cos ≤9u/part, `arccos`/`arctan2` ≤3u, `cosh`/`log2` ≤5u. **SVML-sourced functions (AVX512): NO document, NO source bound — only 2 trials.** | source + glibc manual + trials |
| **L10** | C library via Python: sin/cos/asin/acos/tan/atan2/pow ≤3u; log/log2 ≤5u; `math.hypot` <1 ulp. **Same bits for powers across processes: record of certified run only, NOT a document.** | manual (measured) + record |
| **L11** | PyTorch card real functions = CUDA functions with §3 errors. Narrowest needs: `log` ≤4u (847,720u of 900,719u used at `models/cell_models.py:466-502`!) | source + CUDA table |
| **N5** | NCCL `all_reduce`: bitwise identical across cards; order unknown | NCCL docs |
| **N10** | Bernstein-Szegő inequality + sample theorems (proved in-full below table) | mathematics (proved) |
| **N25** | Dekker/Knuth exact error-free transformations for `+`, `×` | mathematics (proved in-full) |
| **N27** | Glue assumptions (a–f): 64-bit digest collision chance ~2⁻⁶⁴; **at most 65,536 rows per elimination pass — NOT guaranteed by program, only checked on this data (max 39,936 seen)** | choice of audit |
| **P2** | No compiler option via `PTXAS_FLAGS`/`CUDAFE_FLAGS`/`INCLUDES` — **NOT blocked by program, only absent in certified run records** | record only |
| **P4** | **cuBLAS uses no Strassen-like method — NO document, NO source, ONLY TRIALS.** If false, bounds of stages `bounds_second_model`, `cell_models`, `holds` and all downstream fall. | **trials only — weakest link** |

### 1.4 `Assumptions.lean` — what is actually formalised in Lean

From local file `buckmaster/navier-stokes-certificate-audit/Assumptions.lean` (168 lines):

| Lean definition | Models | Axiom-free? |
|---|---|---|
| `arith_exists : Nonempty ArithModel` | IEEE 754 arithmetic exists | yes (`arith_model_nonempty`) |
| `Assume.cuda.shfl_xor` | Warp shuffle as pure function | yes |
| `Assume.cuda.by_warp` | Warp decomposition of block | yes |
| `Assume.cuda.write_shared` | Shared memory write between barriers as `Prog` | yes + `exists_write_shared` |
| `Assume.cuda.read_shared` | Shared memory read as `Prog` | yes + `exists_read_shared` |
| `Assume.cuda.abs` | Complex modulus: `\|r − M.rn(‖z‖)\| ≤ 4u·M.rn(‖z‖) + 2⁻¹⁰⁰⁰` | yes + `exists_abs` |
| `Assume.torch.sum` | Sum as `IsSumTreeResult` (unknown order) | yes + `exists_sum` |
| `Assume.torch.sum_lower` | Non_neg sum lower bound `(1−u)^(n−1)` | yes (proved) |
| `Assume.torch.sum_small` | Sum below 2⁻¹⁰²² is exact | yes (proved) |
| `Assume.torch.max` | Max as one-of-entries, NaN-propagating | yes + `exists_max` |
| `Assume.torch.maximum` | Binary max | yes + `exists_maximum` |
| `Assume.torch.cholesky` | **Nothing assumed** (`Prog.any fun _ => True`) | yes + `exists_cholesky` |
| `Assume.torch.solve_triangular` | **Nothing assumed** (`Prog.any fun _ => True`) | yes + `exists_solve_triangular` |

**Key observation:** `cholesky` and `solve_triangular` are modelled as completely unconstrained — the program must enclose/test their outputs independently. This is the correct conservative design.

**NOT yet in `Assumptions.lean`** (listed in `Assumptions.md` but no Lean model): integer arithmetic exactness, atomic operations, stream ordering, Triton int8 matmul, C library function errors, NumPy errors, Arb ball properties, cuBLAS product structure, PyTorch division rounding, range monitor behaviour, glue assumptions.

### 1.5 How the CUDA/cuBLAS gap was addressed for the certified run

From `CUDA.md` (fetched, 281 lines):

**Mathematical functions ( §b ):**
- NVIDIA publishes max-ulp table but states it comes from tests, not guaranteed
- Audit's approach: recompute 9 stages (`bounds_second_model`, `holds`, `cell_models`, `defect_projected`, `norms`, `defect`, `ranges`, `adjoint`, `second_model`) = 222 work units
- Every library value at a line entering a bound tested against a reference computed from IEEE-754 basic ops only (pairs of doubles ~106 bits)
- Two reference functions proved in Lean (`theoremE`, `theoremSC` in `Audit/Common/FunctionCheck/`):
  - **Exp:** reduce `x = k·ln2 + r`, `|r| ≤ 0.35`, Taylor degree 20, error ≤ 2⁻⁹⁶
  - **Sin/Cos:** reduce by π/2, `|rest| ≤ 0.79`, Taylor, rel error ≤ 2⁻⁶⁸, args ≤ 2²⁰ only
- **Result:** 23,130,175,184,996 values tested, 0 outside allowed error, 1,479,624 non-finite accepted without comparison (at `holds/covers.py:211`, not used by program)
- Largest errors found vs allowed:

| Function | Values tested | Largest error found | Smallest allowed |
|---|---|---|---|
| `exp` | 275,033,339,324 | 1.27u | 3.1u |
| `log` | 1,676,535,456 | 1.05u | 3.1u |
| `log1p` | 262,706,511 | 2.17u | 4u |
| `cosh` | 865,656,136 | 1.99u | 4u |
| `sin` | 190,411,559 | 1.96u | 5.1u |
| `cos` | 449,065,675,353 | 1.97u | 5.1u |
| `tan` | 90,776 | 2.28u | 8u |
| `asin` | 656,508,232 | 2.99u | 5.1u |
| `acos` | 224,437,631,897 | 2.39u | 5.1u |
| `pow` | 1,083,551,175 | 2.00u | 5.1u |
| `hypot` | 90,776 | 1.43u | 8u |
| complex modulus | 10,175,583,054,843 | 2.23u | 5.1u |
| complex product | 11,943,817,658,700 | 2.00u | 3u |

**cuBLAS matmul ( §c–d ):**
- Requirement: `|C − Σx_k·y_k| ≤ (J + 1/20)·u·S` where `S = Σ|x_k·y_k|`, plus `C=0` if `S=0`, plus sign conditions
- At `holds/enclosures.py:741`: no diagonal entry of `A·A*` may be negative
- Two independent checks for certified run:
  1. **Repetition on card:** 108 work units, recompute without cuBLAS, compare bit-for-bit. All passed.
  2. **Ball arithmetic on processors (Arb/FLINT via Julia Arblib):** 12,179,959,356,690 numbers checked, 0 failed, 0 undecided. ~1,080 processor-hours.
- **What this does NOT show:** anything about cuBLAS in general, other data/versions/cards; directly about original run's products (not stored — link is bit-for-bit array equality); that factors were exported completely; diagonal sign when S ≈ J·2⁻¹⁰⁷⁵

### 1.6 Julia re-verification status (from `STATUS.md` + `stages.toml`)

**328 of 866 conditions (38%) proved.** Stages 1–5 complete. Stage 6 partly complete. Stages 7–14: zero proved.

| Stage | Content | Status | Proved/Total | Trial-only |
|---|---|---|---|---|
| 1–3 | Mesh, parameters, weight functions | complete | 133/133 | — |
| 4 | Structure of stored fields | complete | 102/102 | — |
| 5 | Bounds for second model | complete | 55/55 | — |
| 6 | Coefficients of quadratic form | partly complete | 38/52 | 14 (lower bounds) |
| 7 | Polynomial models on cells | computation in progress | 0/55 | 42 |
| 8 | Approximation of forcing fields | computation in progress | 0/14 | 14 |
| 9 | Quadratic form of each cell | implemented, not yet run | 0/130 | 0 |
| 10 | Row tests, symmetry plane, exterior | computation in progress | 0/115 | 18 |
| 11 | Forcing fields and generators | computation in progress | 0/45 | 0 |
| 12 | Residual and adjoint fields | computation in progress | 0/68 | 0 |
| 13 | Elimination and count of negative directions | computation in progress | 0/64 | 29 |
| 14 | Final inequalities | implemented, not yet run | 0/33 | 0 |

**Critical blockers named in STATUS.md "What must happen before the verdict":**
1. Programs for last 3 conditions (2 of stage 9, 1 of stage 13) not yet joined
2. **Method for matrices of stage 13 not settled** — "For some matrices of the sample the program could not establish the required bound. The cause is not established, and the method is being revised."
3. Missing parts of stages 9 and 10
4. Computations of stages 12 and 13 not finished
5. All results were obtained with earlier program versions; 33 of 328 conditions don't count until carry-over comparison is repeated
6. Final version must run on certificate data
7. Verdict is not YES until final program reads all receipts

**Stage 13 is the mathematical heart:** elimination and count of negative directions → coercivity. The coercivity constant is **3/50** (from STATUS.md terms table). The elimination joins matrices of all 2,548 cells; unknowns are eliminated with proved error bounds; negative directions counted must not exceed directions fixed by side conditions (48 parameters, weight 1000).

### 1.7 PR landscape (navier-stokes repo)

- **PR #1 does not exist.** Numbering starts at #4.
- **PR #4 (open):** README: say how to run axiom check in `scripts/PrintAxioms.lean`
- **PRs #10–#25 (all closed):** Research PRs on DSS profile constraints, pressure monopole identities, Floquet momentum-tail obstructions, Riccati/Picone audits, coercivity, strain-excess closure, etc. — these appear to be from an automated research agent, not from Buckmaster/Alpöge directly.

---

## 2. ZIMMERMANN `glibc244.pdf` — COMPLETE ULP BOUNDS EXTRACTION

**Paper:** Gladman, Innocente, Mather, Ozaki, Zimmermann. "Accuracy of Mathematical Functions in Single, Double, Double Extended, and Quadruple Precision." August 2026.

**Libraries compared:** GNU libc 2.44, Intel Math Library 2026.1.0 (IML), AMD LibM 5.3, Newlib 4.6.0, OpenLibm 0.8.7, Musl 1.2.6, Apple Math Library 26.5.2, LLVM libc 22.1.8, MSVC 2026, FreeBSD 15.1, ArmPL 26.07, **CUDA 13.3.1**, **ROCm 7.2.4**.

**Methodology:**
- **binary32 (fp32):** exhaustive search possible for univariate → values are UPPER bounds
- **binary64/80/128 + bivariate:** black-box recursive search → values are LOWER bounds on max error
- ulp definition from Muller [27]: for `2^(e−1) ≤ |x| < 2^e`, precision p: `ulp(x) = 2^(e−p)`
- Reference: MPFR at higher precision
- All values rounded UP to 3 decimal digits

### 2.1 Single precision (binary32) — Table 1 (selected)

| Function | glibc 2.44 | IML | AMD | Musl | LLVM | CUDA | ROCm | Best |
|---|---|---|---|---|---|---|---|---|
| `acos` | 0.500 | 0.501 | 0.897 | 0.918 | 0.500 | 0.653 | 1.32 | glibc/LLVM (0.500) |
| `cos` | 0.500 | 0.501 | 0.853 | 0.853 | 0.500 | 0.722 | 2.88 | glibc/LLVM |
| `erfc` | 0.500 | 0.520 | 3.56 | 0.500 | 0.500 | 0.500 | 1.83 | multiple (0.500) |
| **`exp`** | **0.500** | 0.507 | 1.73 | 1.73 | **0.500** | 0.511 | 3.09 | **glibc/LLVM (0.500, correctly rounded)** |
| `j0` | 0.500 | 0.506 | **6.18e6** | **3.66e6** | 0.502 | **3.78e10** | **7.60e7** | glibc (0.500) |
| `j1` | 0.500 | 0.502 | **1.69e7** | **2.25e6** | 0.506 | **7.48e9** | **7.53e7** | glibc |
| **`lgamma`** | **0.500** | 0.508 | **239** | **0.501** | 0.500 | **3.58e5** | 0.501 | glibc/LLVM/Musl |
| **`log`** | **0.500** | 0.514 | 1.78 | 1.78 | **0.500** | 0.500 | 3.57 | **glibc/LLVM/CUDA (0.500)** |
| `sin` | 0.500 | 0.502 | 0.968 | 0.943 | 0.500 | 0.631 | 1.93 | glibc/LLVM |
| **`sinh`** | **0.500** | 0.934 | **63.9** | 3.17 | **0.500** | 3.13 | 3.00 | glibc/LLVM |
| `tan` | 0.500 | 0.502 | 0.813 | 0.813 | 0.500 | 0.687 | 1.51 | glibc/LLVM |
| `y0` | 0.500 | 0.519 | **6.18e6** | **4.17e6** | 0.501 | **4.96e10** | **9.35e7** | glibc |
| `y1` | 0.500 | 0.501 | **239** | 0.501 | 0.500 | **3.58e5** | 0.501 | glibc/LLVM/Musl |
| `atan2` | 0.502 | 0.507 | 1.00 | 1.00 | 0.514 | 0.500 | 2.39 | CUDA (0.500) |
| `hypot` | 0.502 | 0.501 | 0.813 | 0.813 | 0.500 | 0.500 | 0.871 | LLVM/CUDA (0.500) |
| **`pow`** | 0.500 | 0.508 | 1.30 | 0.839 | 0.563 | 0.500 | 2.02 | **glibc/CUDA (0.500)** |
| `rsqrt` | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | all (0.500) |
| `compoundn` | **9.00** | — | 0.678 | **6.18e6** | 0.500 | **1.68e7** | 1.69 | LLVM (0.500) |
| `pown` | 0.500 | 0.510 | **7.50e6** | **7.50e6** | 0.501 | **2.92e5** | **1.35e7** | glibc/LLVM |
| `rootn` | 0.500 | 0.509 | **4.84e6** | **4.84e6** | 0.545 | **2.36e10** | **7.53e7** | glibc |

**fp32 anomalies (>1000 ulp):**
- **Bessel functions `j0/j1/y0/y1`:** catastrophic for AMD (up to 1.69e7), Musl (up to 4.17e6), **CUDA (up to 4.96e10!)**, ROCm (up to 9.35e7). Only glibc, IML, Apple are reasonable.
- **`lgamma`:** AMD 239 ulp, CUDA 3.58e5 ulp
- **`compoundn`/`pown`/`rootn`:** millions to tens-of-billions ulp for AMD, Musl, CUDA, ROCm
- **glibc `compoundnf` bug:** returns NaN instead of +Inf for `x=0x1.d0004cp-32, n=5263617841566842879`

### 2.2 Double precision (binary64) — Table 3 (selected, most safety-critical)

| Function | glibc 2.44 | IML | AMD | Musl | LLVM | CUDA | ROCm | Notes |
|---|---|---|---|---|---|---|---|---|
| `acos` | 0.523 | 0.531 | 1.36 | 0.930 | 0.500 | 0.930 | 1.52 | LLVM correctly rounded |
| `cos` | 0.507 | 0.507 | 1.65 | 1.92 | 0.500 | 0.861 | 1.92 | LLVM CR |
| `erfc` | **0.500** | 0.503 | 0.670 | 0.668 | 0.500 | 0.729 | 0.668 | glibc/LLVM CR |
| **`exp`** | 0.516 | **0.501** | 1.85 | 2.67 | **0.500** | 0.523 | 1.47 | **LLVM CR; IML best non-CR** |
| `j0` | **4.51e14** | 0.600 | **9.01e15** | **4.51e14** | 0.615 | **2.42e33** | **3.08e20** | **CATASTROPHIC except IML** |
| `j1` | **4.47e14** | 0.615 | **9.01e15** | **4.47e14** | 0.500 | **2.42e33** | **1.73e21** | same |
| **`lgamma`** | **0.500** | 0.516 | 10.1 | 0.834 | **0.500** | 0.948 | 0.834 | glibc/LLVM CR |
| **`log`** | 0.518 | 0.518 | 1.00 | 1.02 | **0.500** | 0.521 | 1.02 | LLVM CR |
| `sin` | 0.511 | 0.530 | 1.01 | 0.949 | **0.500** | 0.521 | 0.949 | LLVM CR |
| **`sinh`** | **Inf** | 0.535 | 1.05 | 0.896 | **0.500** | 0.521 | 0.896 | **glibc 2.44 INTEGRATION BUG from CORE-MATH** |
| `tan` | 0.509 | 0.948 | 0.947 | 0.913 | **0.500** | 0.706 | 0.913 | LLVM CR |
| `y0` | **4.45e15** | 0.515 | **4.45e15** | **4.45e15** | 0.520 | **5.10e13** | **5.11e15** | catastrophic except IML/LLVM |
| `y1` | **4.45e15** | 0.518 | **4.45e15** | **4.45e15** | 0.518 | **5.10e13** | **4.45e15** | same |
| `atan2` | 0.520 | 0.518 | 0.611 | 0.946 | 0.508 | 0.500 | 0.577 | CUDA best (0.500) |
| `hypot` | 0.520 | 0.564 | 0.663 | 1.62 | 0.500 | 0.508 | 0.514 | LLVM CR |
| **`pow`** | 0.532 | 1.09 | 2.08 | 0.814 | **Inf** | 0.514 | 0.633 | **LLVM returns −∞ instead of +∞** |
| `compoundn` | **2.27e3** | — | 1.03e3 | 16.0 | 1.03e3 | **9.01e15** | 10.1 | glibc bug |
| `pown` | 1.14 | — | **1.42e15** | **1.42e15** | 1.42e15 | **8.19e32** | **1.18e21** | catastrophic |
| `rootn` | **5.56e15** | — | **5.56e15** | **5.56e15** | 5.56e15 | **2.42e33** | **1.17e21** | catastrophic |
| `rsqrt` | 0.500 | 0.556 | 1.40 | 2.22 | 0.613 | 0.500 | 0.866 | glibc/CUDA CR |

**fp64 critical anomalies:**

1. **glibc 2.44 `sinh` = Inf:** "due to a bug in the integration from the CORE-MATH code in GNU libc 2.44" (§3.2). Without this bug, sinh would be correctly rounded in glibc.

2. **Bessel functions `j0/j1/y0/y1` in fp64:** errors up to **2.42e33 ulp** (CUDA `j0`/`j1`). Only Intel Math Library keeps them near 0.5–0.6 ulp (by calling quadruple-precision versions internally). LLVM also reasonable (~0.5–0.6).

3. **LLVM `pow` = Inf:** "For `x = 0x1.b4234939ab74ap+997` and `y = 0x1.59ccddd614389p+62`, the power function yields −∞ instead of ∞" (§3.2 Notes about LLVM libc).

4. **glibc `compoundn` = 2.27e3 ulp** and **`rootn`/`pown` = 5.56e15 ulp** — C23 functions poorly integrated.

5. **CUDA `j0`/`j1` = 2.42e33 ulp, `pown` = 8.19e32, `rootn` = 2.42e33** — GPU math library has catastrophic Bessel and C23 function accuracy in fp64.

6. **Ten glibc fp64 functions correctly rounded:** `acosh`, `asinh`, `atanh`, `cosh`, `erf`, `erfc`, `lgamma`, `sqrt`, `tanh`, `tgamma`.

7. **LLVM fp64:** all correctly rounded except `atan`, `atan2`, `pow`.

### 2.3 Double extended precision (fp80, x86 `long double`) — Table 12

| Function | glibc 2.44 | IML | OpenLibm | Musl | FreeBSD |
|---|---|---|---|---|---|
| `exp` | 1.27 | 0.501 | 2.00 | 2.31e18 | 0.752 |
| `j0` | **9.79e17** | 0.501 | — | **9.71e3** | — |
| `j1` | **3.38e18** | 0.501 | — | **9.08e19** | — |
| `lgamma` | 12.2 | 0.549 | — | 1.22 | — |
| `log` | 0.998 | 0.501 | — | 1.22 | — |
| `sin` | 1.51 | 0.502 | — | 0.799 | — |
| `sinh` | 3.40 | 0.502 | — | 4.85 | — |
| `pow` | 0.584 | 0.501 | — | **4.24e16** | — |
| `y0` | **1.38e18** | 0.501 | — | **9.08e19** | — |
| `y1` | **4.61e18** | 0.501 | — | **3.69e19** | — |
| `atan2` | 0.751 | — | — | 0.512 | — |
| `hypot` | 1.60 | — | — | 0.511 | — |

**fp80 critical finding:** glibc `expm1l` gives **different results on Intel vs AMD hardware** for the same binary: `x=0xb.1722e675ab2f4c1p-5` → `0xd.413ec8a7dda564ap-5` on AMD vs `0xd.413ec8a7dda5648p-5` on Intel. Cause: `fx2m1` assembly instruction approximates `2^x − 1` differently on Intel vs AMD (§4 Notes about GNU libc). This is a **hardware-level non-determinism** in what should be a deterministic function.

### 2.4 Quadruple precision (binary128, fp128) — Table 17

| Function | glibc 2.44 | IML 2026.1.0 |
|---|---|---|
| `acos` | 1.28 | 0.502 |
| `exp` | 0.751 | 0.501 |
| `j0` | **4.10e32** | **2.90e28** |
| `j1` | **3.57e33** | **3.33e31** |
| `lgamma` | 13.0 | **2.79e30** |
| `log` | 1.05 | 0.501 |
| `sin` | 1.52 | 0.501 |
| `sinh` | 2.07 | 0.501 |
| `pow` | 0.792 | 0.501 |
| `y0` | **1.69e33** | **4.79e27** |
| `y1` | **3.47e33** | **1.45e30** |
| `tgamma` | 10.7 | **8.20e3** |
| `atan2` | 30.3 | 1.40 |
| `compoundn` | 15.7 | — |
| `pown` | 1.97 | — |
| `rootn` | — | — |

**fp128:** Only glibc and IML support `_Float128`/`_Quad`. IML is near-correctly-rounded (≤0.55 ulp) for all functions **except** Bessel (`j0/j1/y0/y1`: 1e27–1e31 ulp!) and `lgamma`/`tgamma` (1e30/8e3 ulp). glibc fp128 has catastrophic Bessel errors (1e32–1e33 ulp) and poor `atan2` (30.3 ulp). Only `sqrt` is correctly rounded in fp128.

### 2.5 Cross-cutting findings from Zimmermann

1. **CORE-MATH integration:** glibc now uses CORE-MATH implementations for many fp32 functions (correctly rounded). But the fp64 `sinh` integration introduced a bug (Inf result). AMD's `tanhf` also uses CORE-MATH.

2. **Hardware-dependent results:** glibc and IML have runtime dispatchers (FMA, SSE, AVX2, AVX512). Same binary can produce different results on different CPUs. `rsqrt`/`rcp` instructions differ between Intel and AMD (§3.2). fp80 `expm1l` differs Intel-vs-AMD due to `fx2m1`.

3. **Same code base detection:** "for several functions, different libraries yield the same largest known error, for the exact same input value, which probably means they use the same code base" (§1). Newlib/OpenLibm/Musl/FreeBSD share fdlibm-derived code for many functions (identical worst-case inputs in Tables 6–7, 9).

4. **C23 functions poorly supported:** ~2 years after C23 adoption (Oct 2024), only glibc implements all C23 functions, and its `compoundn`/`pown`/`rootn` have large errors.

5. **Correct rounding is achievable:** "for single precision and most double precision functions, it is known how to get correct rounding (for all rounding modes) at very low cost, and reference implementations exist that outperform current libraries" (§1, citing CORE-MATH [35] and Brisebarre et al. [9]).

---

## 3. STAGE A→B CROSS-POLLINATION MAP (Bare-Operator Seams)

### 3.0 NO_FORCED_LINK declaration

**SOP-27 Why-Peel:** The Buckmaster certificate is for **unforced** Navier-Stokes (no external forcing term `f` in the equation). The DSS (discretely self-similar) profile is an exact self-similar solution of the unforced equation. Any reference to "forced NS-388", "Resolution-Horizon R*", "weighted dwell 32", "endpoint noise 4/81", "Foundation-0/continuum#107/#108/#109", or "Moissanite-Labs/kernels#118/#119/#120" refers to **different mathematical objects** — a forced/driven system with external energy input, a different blow-up mechanism, and a different certificate structure. **NO_FORCED_LINK: these must not be conflated.** The cross-pollination below maps *structural/operational seams* (floating-point verification methodology, ULP bound bridging, deterministic inference) — not mathematical equivalence of the PDE results.

### 3.1 Seam (a): Buckmaster CUDA/libm audit gap ↔ Zimmermann glibc/CUDA/CORE-MATH ULP bounds

| Buckmaster assumption | Zimmermann data | Seam type |
|---|---|---|
| CUDA `exp`/`log`/`log1p`/`cosh` ≤ 3.1u (1 ulp from CR); `sin`/`cos`/`tan`/`asin`/`acos`/`atan2`/`pow`/`hypot` ≤ 5.1u (2 ulp from CR) — **NVIDIA table, measured not guaranteed** (Assumptions.md §3, rows 3.9–3.10) | Zimmermann Table 3 (fp64): CUDA `exp`=0.523, `log`=0.521, `sin`=0.521, `cos`=0.861, `pow`=0.514, `hypot`=0.508 — all **well within** Buckmaster's allowed bounds. But CUDA `j0`=2.42e33, `sinh`=0.521, `atan2`=0.500 | **Direct calibration:** Zimmermann's independent black-box search confirms NVIDIA's table is conservative for common functions but catastrophically wrong for Bessel/C23 functions. Buckmaster's audit only uses `exp`/`log`/`sin`/`cos`/`pow`/`hypot`/`atan2`/`asin`/`acos`/`tan`/`cosh`/`log1p`/`log2` — none of the catastrophic ones. |
| glibc 2.39 (certified run) C library: sin/cos/asin/acos/tan/atan2/pow ≤ 3u; log/log2/cosh ≤ 5u (Assumptions.md §5, L10) | Zimmermann Table 3 (fp64): glibc **2.44** `exp`=0.516, `log`=0.518, `sin`=0.511, `cos`=0.507, `pow`=0.532, `sinh`=**Inf**, `j0`=4.51e14 | **Version drift risk:** Buckmaster's certified run used glibc **2.39**; Zimmermann tested **2.44**. The `sinh`=Inf bug was introduced in 2.44 via CORE-MATH integration. Buckmaster does not use `sinh`, but the CORE-MATH integration path means **any glibc upgrade could silently change function accuracy**. The audit's "tested for the certified run only" caveat is load-bearing here. |
| cuBLAS matmul: no published error bound; assumption P4 (no Strassen) rests on trials only | Zimmermann does not test matmul (not a "mathematical function" in his scope) | **Orthogonal gap:** Zimmermann's ULP tables cover element-wise functions only. The cuBLAS gap (P4) is a **different category** of unverified assumption — algorithmic structure, not function accuracy. No cross-pollination possible from Zimmermann's data. |
| PyTorch complex modulus ≤ 5.1u (L1, N21); NumPy complex modulus ≤ 3.25u (L7) | Zimmermann fp64 `hypot`: glibc=0.520, CUDA=0.508, LLVM=0.500, Musl=1.62 | **Modulus = hypot:** Buckmaster's complex modulus bounds derive from `hypot` accuracy. Zimmermann confirms `hypot` is well-behaved (≤1.62 ulp worst across all libraries in fp64). The 5.1u/3.25u bounds are conservative. |
| NumPy SVML functions (AVX512): `arccos`/`arctan2`/`cosh`/`log2`/powers — **no document, no source bound, only 2 trials** (L7) | Zimmermann does not test SVML directly; IML (Intel Math Library) is the closest comparable | **Intra-Intel opacity:** Both Buckmaster's SVML gap and Zimmermann's IML data point to the same structural issue: Intel's math libraries are opaque. Zimmermann found IML fp64 is generally good (≤1.09 ulp for common functions) but IML `pow`=1.09 is the worst among major libraries for that function. |
| Arb/FLINT ball arithmetic: every ball contains exact result (specification) | Zimmermann uses MPFR as reference (correctly rounded, arbitrary precision) | **Reference infrastructure:** Both audits depend on arbitrary-precision correctly-rounded reference libraries (Arb for Buckmaster, MPFR for Zimmermann). A bug in either would invalidate both. This is a **shared trusted computing base**. |

**SOP-27 Why-Peel for Seam (a):** Buckmaster's audit assumes NVIDIA's self-reported error table and glibc's self-reported manual. Zimmermann's paper is an **independent adversarial measurement** of exactly those claims. The peel: Buckmaster says "trust but verify (for this one run)"; Zimmermann says "the trust is often misplaced, here are the worst cases." The seam is: **Zimmermann's data can replace NVIDIA's/glibc's marketing tables with adversarially-measured bounds** — but only for the functions Zimmermann tested, only for the versions he tested, and only as lower bounds (fp64+) or upper bounds (fp32 univariate).

### 3.2 Seam (b): Buckmaster unforced DSS certificate ↔ Foundation-0/continuum forced NS-388 (NO_FORCED_LINK)

**NO_FORCED_LINK — these are mathematically distinct objects:**

| Dimension | Buckmaster/Alpöge | Foundation-0/continuum#107–#109 (referenced, not inspected) |
|---|---|---|
| Equation | Unforced Navier-Stokes: `∂_t u + u·∇u = −∇p + Δu`, `div u = 0` | Forced/driven system (NS-388) with external forcing |
| Solution type | Discretely self-similar (DSS) profile — exact scaling symmetry | Forced blow-up/computation with Resolution-Horizon R* |
| Certificate structure | Coercive quadratic form (constant 3/50) + finite-rank correction (48 parameters, weight 1000) + residual bound | Weighted dwell 32, endpoint noise 4/81 — different certificate invariants |
| Verification | 866 conditions across 14 stages (Julia); Python/CUDA program + Lean audit | Not inspected — different repo, different formalisation |
| Forcing fields | 48 stored fields entering perturbation equation **as forces** (STATUS.md terms) — these are **certificate artifacts**, not physical forcing of the NSE | Physical external forcing term in the PDE |

**Critical distinction — "forcing fields" in Buckmaster's certificate:**
The 48 "forcing fields" and "generators" in the Buckmaster certificate (STATUS.md stages 8, 11) are **stored fields that enter the equation for the perturbation as forces** — they are part of the *certificate machinery* for controlling the finite-rank directions, **not** an external physical forcing of the Navier-Stokes equations. The NSE being solved is **unforced**. Confusing these two meanings of "forcing" would be a category error.

**Structural seam (methodological only, NO mathematical link):**
Both certificates share the *pattern* of: (1) approximate profile in similarity variables, (2) coercive quadratic form for perturbations, (3) finite-rank side conditions, (4) residual smallness, (5) computer-verified inequalities with rigorous error bounds. This is a **methodological template** — the Alpöge-Buckmaster Appendix B framework. Any forced-NS certificate built on the same template would face the **same floating-point verification gaps** (Seam a) and the **same stage-13 elimination bottleneck** (§1.6).

**SOP-27 Why-Peel for Seam (b):** The peel is: "certificate" in both contexts means "finite data + verified inequalities implying a PDE result," but the PDEs, the symmetry groups, the function spaces, and the blow-up mechanisms are different. The only transferable content is the **verification methodology** (how to audit floating-point computations for PDE certificates), not the **mathematical result**.

### 3.3 Seam (c): Zimmermann CUDA/glibc non-deterministic ULP drift ↔ SM_89 bit-exact deterministic inference (Moissanite-Labs/kernels#118–#120, referenced, not inspected)

**NO_FORCED_LINK — different domains (PDE certification vs ML inference), shared technical substrate:**

| Dimension | Zimmermann/Buckmaster | SM_89 inference stack (referenced) |
|---|---|---|
| Domain | Scientific computing / PDE certification | ML model inference |
| Non-determinism source | Runtime dispatch (FMA/AVX2/AVX512), hardware instruction differences (`rsqrt`, `fx2m1`), library version drift, cuBLAS algorithm selection | Not inspected — but typical sources: GPU kernel non-determinism (atomicAdd order), cuDNN algorithm selection, TF32 tensor cores |
| Mitigation in Buckmaster | Bit-for-bit comparison of recomputed arrays; range monitor; explicit rounding-mode intrinsics; `-fmad=false`; blocking `NVCC_*` env vars | Referenced as "bit-exact SM_89 deterministic inference" — presumably similar techniques |
| Zimmermann evidence for the problem | fp80 `expm1l` differs Intel-vs-AMD for same binary; `rsqrt`/`rcp` differ; glibc dispatcher changes results across CPUs; MSVC `/MT` vs `/MD` give different results | Same hardware-level non-determinism would affect any GPU inference stack |
| Shared trusted base | IEEE 754 basic ops (`+ − × ÷ √` FMA) are deterministic across conforming hardware | Same IEEE 754 substrate |

**Concrete cross-pollination:**
1. **Zimmermann's fp80 Intel/AMD `expm1l` divergence** (§4) is a documented case of identical-binary/different-hardware producing different bits. Any "bit-exact" inference claim on GPU must account for this class of hardware-level non-determinism. Buckmaster mitigates by recording processor model (Intel Xeon Platinum 8592+, FMA+AVX2) as a **fact of the certified run** (L10, LIMITS.md §0).

2. **Zimmermann's runtime dispatcher finding** (§3.2: glibc and IML invoke different code for different CPUs) directly implies that "same library version" ≠ "same bits" across machines. Buckmaster's L10 ("same bits for powers in two processes") explicitly rests on "record of the certified run" — all three machines had the same processor model. This is the **same seam**: deterministic reproduction requires pinning hardware, not just software versions.

3. **Buckmaster's bit-for-bit array comparison methodology** (CUDA.md §b, §d: recompute and compare all stored arrays bit-for-bit) is a **verification pattern** directly applicable to deterministic inference: recompute on a second device/library and require bit-equality of outputs, not just tolerance-equality.

4. **Zimmermann's CORE-MATH correctly-rounded functions** (§1, §2.1: glibc fp32 uses CORE-MATH, many functions at 0.500 ulp = correctly rounded) point toward a path where **correctly-rounded elementary functions eliminate ULP drift entirely** for those functions. If an inference stack uses only correctly-rounded functions + IEEE 754 basic ops, bit-exactness across conforming hardware becomes achievable in principle.

**SOP-27 Why-Peel for Seam (c):** The peel: "non-deterministic ULP drift" in Zimmermann is about **mathematical library functions** (exp, log, sin, Bessel...); "bit-exact inference" in SM_89 is about **end-to-end model outputs**. The seam is the shared IEEE 754 substrate and the shared hardware-dispatch non-determinism. The transferable insight: **bit-exactness requires (a) correctly-rounded or explicitly-bounded elementary functions, (b) pinned hardware/dispatch paths, (c) bit-for-bit output comparison as the verification criterion** — all three demonstrated in the Buckmaster audit and all three motivated by Zimmermann's adversarial data.

---

## 4. TOP-3 POST-RESET CODEX ULTRA STRIKE LIST

### Strike 1: Close the cuBLAS P4 assumption with a Lean-proved algorithmic classifier

**Target:** `Audit/Common/Assumptions.md` §5 row "Matrix products", assumption P4 (`Sources.md#p4`)

**Problem:** The single weakest assumption in the entire Buckmaster audit. "cuBLAS uses no Strassen-like method" has **no document, no source, only trials**. If false, the bounds of stages `bounds_second_model`, `cell_models`, `holds` and all downstream stages collapse. The audit itself flags this: "That we take this as an assumption is our choice, not a proof."

**Concrete deliverable:** A Lean theorem that takes as input (a) the cuBLAS version string, (b) the matrix dimensions, (c) the GPU architecture, and (d) a set of **probe matrices with planted entries** (as described in `Sources.md` P4: factors with planted 2⁶⁰ entries that detect row/column mixing), and proves: "if all probe products return exact expected values, then the algorithm used for these dimensions on this architecture satisfies bound (B): `|C − Σx_k·y_k| ≤ (J+1/20)·u·S`."

**Why falsifiable:** The probe-based classifier either correctly identifies Strassen-like mixing (falsifying P4 for that configuration) or proves its absence for the tested configurations. The Lean proof would upgrade P4 from "trials only" to "machine-checked for these configurations."

**Files to modify:** `Audit/Common/CheckedProduct.lean` (extend `Checked` with probe-verified instances), `checks/cublas/` (add probe generator + Lean model).

**Zimmermann connection:** None directly (matmul is outside Zimmermann's scope), but the *methodology* — adversarial probing with planted inputs to detect algorithm class — is exactly Zimmermann's black-box search pattern (§3.1) applied to algorithm identification rather than error measurement.

### Strike 2: Build an exact rational ULP-enclosure theorem bridging Zimmermann's fp64 bounds to Lean `ArithModel`

**Target:** New file `Audit/Common/ZimmermannBounds.lean` + page `Audit/Common/ZimmermannBounds.md`

**Problem:** Buckmaster's audit assumes NVIDIA's table (3.1u/5.1u) and glibc's manual (3u/5u) for function errors. Zimmermann's paper provides **independently measured, adversarially-sought** worst-case ULP bounds for glibc 2.44 and CUDA 13.3.1 across fp32/fp64/fp80/fp128. These are currently in a PDF; they are not machine-readable and not connected to any formal verification.

**Concrete deliverable:** A Lean file that:
1. Encodes Zimmermann's Table 3 (fp64) worst-case ULP bounds as exact rational constants (e.g., `glibc_exp_max_ulp : ℚ := 516/1000`)
2. Proves a bridge theorem: for each function `f` in `{exp, log, sin, cos, pow, hypot, atan2, ...}`, if the library's error is within Zimmermann's measured bound `e_z` ulp, then the error is within `k·u` relative error for an explicit `k` derived from `e_z` (using the ulp→relative-error conversion: `e ulp` → `(1+u)(1+2e·u) − 1` relative error, per `Assumptions.md` §8 preamble)
3. States the **version caveat** as a type-level parameter: the theorem is parameterized over `(library_version : String)` and only applies when the version matches Zimmermann's tested versions

**Why falsifiable:** Each encoded bound can be checked against Zimmermann's published tables. The bridge theorem's arithmetic can be verified in Lean. If Zimmermann's data is wrong, the encoded constants won't match the paper.

**Zimmermann connection:** Direct — this is the exact bridge from his adversarial measurements to Buckmaster's formal verification stack. It would let the audit replace "NVIDIA says 3.1u" with "Zimmermann measured ≤0.523 ulp for CUDA 13.3.1 fp64 exp, therefore ≤1.05u relative error" — a **tighter, independently-verified bound**.

**Files:** New `Audit/Common/ZimmermannBounds.lean`, new page `Audit/Common/ZimmermannBounds.md`, update `Audit/Common/Assumptions.md` §3 rows 3.9–3.10 to cite the Lean-encoded bounds.

### Strike 3: Prove the stage-13 elimination matrix bound gap is a floating-point issue, not a mathematical one

**Target:** `navier-stokes-certificate-julia/STATUS.md` stage 13: "For some matrices of the sample the program could not establish the required bound. The cause is not established, and the method is being revised."

**Problem:** The Julia re-verification is blocked at stage 13 (elimination and count of negative directions, 0/64 conditions proved). The Python/CUDA original passed, but the Julia reimplementation cannot establish the required matrix bounds for some sample matrices. The cause is unknown. This is the **single largest open risk** in the entire certificate ecosystem: if the Julia verification cannot close stage 13, the independent re-verification fails, and the certificate rests on a single implementation.

**Concrete deliverable:** A diagnostic theorem (in Lean or as a rigorous paper argument) that characterizes **exactly** when the elimination matrix bound can fail due to floating-point rounding vs. when it indicates a genuine mathematical problem. Specifically:
1. Formalize the elimination step's error propagation: given input matrices with entries enclosed in balls of radius `r`, prove a bound on the output Schur complement's enclosure radius after `k` elimination steps
2. Identify the **condition number threshold** below which the Julia implementation's arithmetic (different from Python/CUDA's) cannot resolve the bound
3. Produce a concrete falsifiable prediction: "for matrices with condition number < X, the bound is establishable; for condition number > Y, it is not; the sample matrices that failed have condition numbers in [Y, ∞)"

**Why falsifiable:** The condition number threshold is a concrete, computable number. One can compute the condition numbers of the failing sample matrices and check whether they exceed the threshold.

**Cross-connections:**
- Seam (a): the elimination uses cuBLAS matmul (P4 assumption) and CUDA math functions — if the Julia version uses different libraries, the error bounds differ
- Zimmermann: the elimination's internal function calls (if any) would be subject to the ULP bounds catalogued in Strike 2
- The 65,536-row limit (N27f) is an elimination-specific constraint that the Julia version must also respect

**Files:** `navier-stokes-certificate-julia/STATUS.md` (document findings), potentially new Lean file in `navier-stokes-certificate-audit/Audit/elimination/`

---

## 5. APPENDIX: KEY FILE:LINE CITATIONS

### Buckmaster audit repo (`tristanbuckmaster/navier-stokes-certificate-audit`)

| Citation | Content |
|---|---|
| `ASSUMPTIONS.md:1-41` (local) | Summary table of all standing assumptions |
| `Assumptions.lean:1-168` (local) | Lean formalisation: `ArithModel`, `Prog`, `Assume.cuda.*`, `Assume.torch.*` |
| `README.md:1-197` (local) | Audit methodology, `lower_difference` example, results table (274 whole + 120 partial Lean proofs) |
| `Audit/Common/Assumptions.md` §1 (fetched) | IEEE 754 rounded arithmetic assumptions |
| `Audit/Common/Assumptions.md` §3 rows 3.9–3.10 (fetched) | CUDA math function error table (3.1u/5.1u) |
| `Audit/Common/Assumptions.md` §5 row "Matrix products" (fetched) | cuBLAS assumption P4, bounds (B), (C1)–(C3) |
| `Audit/Common/Assumptions.md` §8 L1 (fetched) | PyTorch complex ops error bounds; 12 smallest complex numbers tested |
| `Audit/Common/Assumptions.md` §8 L7 (fetched) | NumPy/SVML error bounds; SVML has no document |
| `Audit/Common/Assumptions.md` §8 L10 (fetched) | C library errors; same-bits-for-powers is record-only |
| `Audit/Common/Assumptions.md` §8 L11 (fetched) | PyTorch card = CUDA functions; `log` ≤4u at narrowest point (847,720u of 900,719u used) |
| `Audit/Common/Assumptions.md` §8 N27 (fetched) | Glue assumptions; 65,536-row elimination limit not guaranteed |
| `Audit/Common/Assumptions.md` §8 P2 (fetched) | `PTXAS_FLAGS`/`CUDAFE_FLAGS`/`INCLUDES` not blocked |
| `Audit/Common/Assumptions.md` §8 P4 (fetched) | cuBLAS no-Strassen: trials only, weakest link |
| `CUDA.md` §b (fetched) | Math function testing methodology; 23.13T values tested; reference functions `theoremE`/`theoremSC` |
| `CUDA.md` §c (fetched) | cuBLAS requirement `(J+1/20)u·S`; diagonal sign at `holds/enclosures.py:741` |
| `CUDA.md` §d (fetched) | Two independent checks: card repetition (108 units) + Arb ball arithmetic (12.18T numbers) |
| `LIMITS.md` §0 (fetched) | Certified run hardware/versions; data numbers read |
| `LIMITS.md` §3 rows 3–45 (fetched) | Data conditions not tested by program |
| `LIMITS.md` §4 (fetched) | Standing assumptions summary |
| `LIMITS.md` §5 (fetched) | Proofs by hand without Lean |
| `RESULTS.md` (fetched) | What the audit establishes, stage by stage; 54 final inequalities |
| `Audit/Common/Sources.md` P4 (fetched) | cuBLAS probe test methodology with planted 2⁶⁰ entries |

### Buckmaster main repo (`tristanbuckmaster/navier-stokes`)

| Citation | Content |
|---|---|
| `README.md` (fetched) | Repo structure; program checksum; data digest; Lean package ~2,270 files/600K lines |
| `tree.json` (local) | 2,481 entries; `certificate/nsorbit/` 187 paths; 2,271 Lean files |
| `prs.json` (local) + GitHub API | PR #4 open; PRs #10–#25 closed; **no PR #1** |
| `certificate/nsorbit/arith/kernels/` (tree.json) | CUDA kernels: `balls.cuh`, `exact_arith.cuh`, `fma_product.cu`, `front_kernels.cuh`, `residue_product.cu`, `short_products.cuh` |

### Buckmaster Julia repo (`tristanbuckmaster/navier-stokes-certificate-julia`)

| Citation | Content |
|---|---|
| `STATUS.md:1-281` (local) | 328/866 conditions; stage-by-stage detail; blockers list |
| `stages.toml:1-184` (local) | Machine-readable stage status |
| `README.md` (fetched) | Julia repo overview; WIP warning |

### HF dataset (`tristanbuckmaster/navier-stokes-certificate`)

| Citation | Content |
|---|---|
| `hf_README.md` (local) | 1.4 TB in 7 parts; 80,670 files; unpacking instructions |
| `hf_dataset.json` (local) | API metadata; created 2026-12-31; storage 1,362,896,250,880 bytes |

### Zimmermann paper (`zimmermann/glibc244.txt`, local)

| Citation | Content |
|---|---|
| Lines 1–60 | Title, authors, abstract, IEEE 754 does not require correct rounding |
| Lines 60–120 | Library versions compared; hardware used; ulp definition |
| Table 1 (lines ~120–200) | fp32 univariate + bivariate largest errors |
| Table 2 (lines ~200–280) | fp32 bivariate worst-case inputs |
| §3.1 (lines ~280–340) | Search algorithm description |
| Table 3 (lines ~340–420) | **fp64 largest known errors — the critical table** |
| Tables 4–11 (lines ~420–700) | fp64 worst-case inputs per library |
| §4 + Table 12 (lines ~700–780) | fp80 results; Intel/AMD `expm1l` divergence |
| Tables 13–16 (lines ~780–900) | fp80 worst-case inputs |
| §5 + Table 17 (lines ~900–980) | fp128 results; Bessel catastrophic |
| Tables 18–19 (lines ~980–1050) | fp128 worst-case inputs |
| References (lines ~1050–1180) | [1] IEEE 754-2019, [9] Brisebarre et al. correct rounding, [12] NVIDIA CUDA docs, [16] glibc manual, [17] MPFR, [35] CORE-MATH |

### Mastodon announcement (`buckmaster/mastodon_status.json`, local)

| Citation | Content |
|---|---|
| Status 117883185303731119 | "1/5 The certificate for our unforced Navier–Stokes blow-up result is now public... I have since run the whole verification at NYU, and it passes." |
| Context descendant 117883186605588655 | "2/5 The data (1.4 TB) consists of the profile and what is needed to control perturbations of it: the weights and meshes for the coercive estimate, and the finite-rank part." |

---

**END OF T0 DEEP MAP**
**SOP-23 compliance: read-only analysis. No PRs/issues opened. No `lake build`. No GPU jobs. No HF tarballs downloaded.**
