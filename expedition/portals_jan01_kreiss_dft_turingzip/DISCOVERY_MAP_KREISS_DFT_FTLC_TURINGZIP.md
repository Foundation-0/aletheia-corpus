# Phase-1 Discovery Map: Exact Fast-Algebra & Compute-Geometry Cluster

**Portals Audited (T0 Primary Sources):**
1. **Portal 1:** `Zer0codestuff/fast-matrix-multiplication` (`results/deterministic-mm-rate-determinant/PAPER.md`, `results/exact-hilbert-kreiss-exponent/PROOF.md`, `verify.py`; pushed `2027-01-01T16:46:10Z`)
2. **Portal 2:** `bigospeedrun.com/exact-dft` (`bigospeedrun/verifier` commit `76cb19c486eb`, Josh Alman PR #454 `submissions/dft/jalman-sharp/Submission/Sharp/{Sizes,Tower,CBound,CRate,CRational,CShare,ExactTarget}.lean`)
3. **Portal 3:** `rysana-os/ftlc` (`2,316` stars, pushed `2027-01-01T17:25:12Z`; **100% BRAND NEW, zero prior rings** — `docs/cuda-benchmarks.md`, `docs/cuda.md`, `src/cuda/driver/{link,nvcc,device_pass}.cpp`, `src/cuda/ptx/{floats,ranges,quotients,emit_arithmetic}.cpp`, `src/cuda/rt/runtime.cpp`)
4. **Portal 4:** `anar-bastanov/turing-zip` (`turingzip/gz/compiler.py`, `turingzip/zip/compiler.py`, `experiments/program_size.py`, `experiments/README.md`)

**Execution Regime:** Strict `LPI-479` Phase-1 Discovery Ring ONLY (zero Lean boilerplate, zero Mathlib, zero PR staging, zero `git push`/`gh`, strict `SOP-23` hold on 3rd-party repositories).

---

## 1. Executive Summary & Per-Portal Dispositions

| Portal | Primary Delta (Zero Duplication vs `lpi505`/`lpi510`) | Novelty Grade | Verdict |
| --- | --- | --- | --- |
| **Portal 3: `rysana-os/ftlc`** | **TWO SM_86-hardware-reproduced, exact-`Fraction`-proven IEEE-754 bugs in strict exact mode (`!ftz && !fast_math`)**: (1) `ReciprocalSharer::divide_straight` (`floats.cpp:266-311`) omits `checked_reciprocal`'s `(upper_bits(d) & 0xfffff) != 0xfffff` guard, producing 1-ULP `F64` rounding errors across `29,040` positive / `58,080` signed power-of-2 pairs in `apart() x tame()` (minimal witness `1.0 / (2.0 - 2^-52)` returns `0.5` instead of `0.5 + 2^-53`); (2) `ReciprocalSharer::is_positive` (`floats.cpp:195-202,275,401`) conflates "not negative" with "not `NaN`" on `FMax(FSqrt, -2.0)`, silently flipping IEEE-754 `-0.0` to `+0.0` in **both `F32` and `F64`** for `(+0.0) / fmax(sqrt(-1.0), -2.0)`. Plus `T1` build-vs-JIT amortization crossover (`Kimi MXFP4`: `631,573` tok / `52.11 min` at `E_jit = 0`) and clean SM_86 certification (`0` errors across `16,777,216` F32 mantissas for `spell_roots` & `reciprocal`). | **N2** (both bugs) + **N1** (steelman & JIT law) | **`ESCALATE_TO_PROVER`** (pure-`Init` Lean 4 IEEE-754 counterexample + amortization theorems; **strict `SOP-23` hold** on 3rd-party PR) |
| **Portal 1A: `deterministic-mm-rate-determinant`** | 100% untouched by `lpi505`. Full standalone exact-integer implementation of BLS reduced 2-massager + `F_2` PLU unimodular lift + `N`-cycle shift + Dixon 2-adic Hankel lifting + Newton right inverse + exact centered moment recovery before every halving, verified `16/16` against Bareiss & closed-form Cauchy determinants on `definition#77` scaled Hilbert matrices `n = 2..6` (exact `sum_e == v_2(det)` and `H mod 2 == J` at every level). | **N2** (positive bit-width conservation archetype + exact `definition#77` stress bridge) | **`ESCALATE_TO_PROVER`** (pure-`Init` Lean 4 `H mod 2 = J` cyclic Hankel invertibility & centered-moment exactness theorem) |
| **Portal 1B: `exact-hilbert-kreiss-exponent`** | Beyond `lpi505`: (1) `1,384` exact `Fraction` polynomial minors `P_i(s) in Q_{>=0}[s]` certified (`864` damped across 8 Pythagorean `(d,K)` up to `d=180/181, N<=48` + `520` undamped `rho=1`, `0` negative coeffs); (2) exact Cauchy-Schwarz anatomy `2(1+1/q) = 3 - gamma` pinpointing the open `(1+log L)^{3-beta(K)}` factor; (3) explicit **`N0` razor** blocking false Hilbert-matrix equivalence (`H_N / pi` is Hermitian PSD normal -> `K=1, beta=0`). | **N1** (poly-minor target + log anatomy) + **N0** (Hilbert-matrix kill) | **`RE_ENTER_PORTAL`** (inductive pure-`Init` proof of `P_i(s) in Q_{>=0}[s]` & `L^1`-resolvent log-factor check) |
| **Portal 2: `bigospeedrun.com/exact-dft`** | Beyond `lpi505`: verbatim extraction from `bigospeedrun/verifier` commit `76cb19c486eb` proving PR #454 attains `O(N sqrt(log N))` arithmetic ops ONLY by allowing `CWeak` scalar bit-height and `CPrice` flag dimension to grow as **literal tetration `tower H (m + 2)`** (`tower(2, 6) = 2^64` bits), plus exact factorial-denominator collisions breaking `FP32` (`k=11`), `FP64` (`k=19`), `kernels#128` 9-ch RNS (`k=22`), and 54-ch Chebyshev RNS (`k=75`). | **N1** (exact formal inversion + RNS ceiling table) | **`HOLD_NO_PR`** (upstream arithmetic problem closed; feeds our RNS / `kernels#128` bit-complexity bounds) |
| **Portal 4: `anar-bastanov/turing-zip`** | Beyond `lpi510`: exact closed-form rule-capacity & format-boundary conservation equations (`gz` `FEXTRA <= 65,535`, `WINDOW = 32,768`, `universal.tm` 57 rules = `30,127 / 32,768` = `91.94%`; `zip` `ZIP32 < 2^32 - 1` -> `n_max = 173,182` cells at `24,800 B`/cell with 2-cell overhead; raw `.deflate` forced `+1` cell/round), plus exact `32/32` `F_2` controllability rank of coupled 2-position CRC-32 patches up to primitive period `2^32 - 1`. | **N1** (capacity equations + 4-portal unification) | **`HOLD_NO_PR`** (core Lean & CRC algebra already closed by `lpi510`) |

---

## 2. Step-0 Anti-Duplication & RAG Collision Ledger

Prior artifacts and `epistemic_rag.sqlite` (`2,088` nodes, `30,650` edges) were audited via direct SQLite FTS5 before touching primary sources:

| Prior Artifact / Index | Already Covered (EXCLUDED from claims here) | Zero-Overlap New Delta in This Map |
| --- | --- | --- |
| `portals_jan01_lpi505/` (`DISCOVERY_MAP_N2_KREISS_EXACTDFT_PI.md`, `M4_FLASH_ALMAN_SFT_RUDD.md`) | Strong-Kreiss blow-up of weighted shift `S e_j = sqrt(1+b/j) e_{j+1}`; Morgenstern scalar bound `M >= 2^{Omega(sqrt(log N))}`; `F_p` `u(a) >= p` factorial `1/k!` wall on Walsh `H_n`. | (1) Entire `deterministic-mm-rate-determinant` paper & zero-float exact oracle; (2) `1,384` exact `Fraction` polynomial minors `P_i(s) in Q_{>=0}[s]` + `2(1+1/q)=3-gamma` Cauchy-Schwarz anatomy + `N0` kill of `H_N/pi`; (3) Verbatim Alman PR #454 `Sizes.lean`/`Tower.lean`/`CRational.lean` **tetration `tower H (m+2)`** extraction & exact `kernels#128` RNS bit-ceiling table. |
| `portals_jan01_lpi510/` (`DISCOVERY_MAP_LPI510_TURING_ZIP.md`, `M6_FLASH_LPI510_TURING_ZIP.md`) | `F_{2^{32}}` CRC-32 linear algebra; Lean `4.37.1` `CollectAxioms` cache bug on 4 decls; exact size law; mod-5 neutral atoms; `~76,700x` tape-bloat rate. | Exact `.gz` (`FEXTRA`/`WINDOW` `91.94%` saturation on `universal.tm`) vs `.zip` (`ZIP32` `n_max = 173,182`) vs raw `.deflate` (`+1` cell/round) capacity equations, plus `32/32` coupled 2-position CRC-32 rank across primitive period `2^32 - 1`. |
| `epistemic_rag.sqlite` (`2,088` nodes, `30,650` edges) | **ZERO hits** for `rysana-os/ftlc`, `ftlc-cuda`, `ReciprocalSharer`, `divide_straight`, `is_positive`, or `deterministic-mm-rate-determinant`. | **100% net-new portal discovery (`rysana-os/ftlc`)** with two hardware-reproduced IEEE-754 compiler bugs and exact build-vs-JIT amortization law. |

---

## 3. Stage A -> Stage B Bare-Operator Unification

### The Unifying Principle: Representation-Compression vs Precision/Overhead Conservation
Across all four portals, stripping away surface syntax (CUDA PTX compilers, rational linear DFT circuits, Hankel-compressed matrix determinants, and self-extracting LZ77/DEFLATE archives) reveals a single bare-operator conservation law:

> **Compressing an operator's surface work metric** (build time `E_build`, arithmetic gate count `W(N)`, ring-homotopy depth, or archive self-reproduction rounds) **never destroys complexity unconditionally; it shifts the conserved cost into representation width, precision guards, deferred execution latency, or state-window capacity — UNLESS an explicit exact recentering projection restores bounded representation width at every recursive halving.**

| Portal | Compressed Surface Metric | Where Conserved Cost Migrates | Exact Quantitative Cliff / Invariant | Mechanism Restoring Exactness |
| --- | --- | --- | --- | --- |
| **Portal 3 (`ftlc`)** | CUDA clean-build time (`27.48x` geomean, `6x` `llama.cpp`) + PTX `div.rn` latency (`ReciprocalSharer`) | (a) Deferred runtime driver JIT `E_jit` (`cuModuleLoadDataEx`/`cuLibraryLoadData`); (b) Exact IEEE-754 guard complexity (`mantissa != 0xfffff`, `NaN`-aware sign of zero) | (a) Crossover at `631,573` tok (`52.11 min`) on `Kimi MXFP4` even at `E_jit = 0`; (b) Omitted `0xfffff` guard in `divide_straight` breaks `58,080` signed power-of-2 pairs by 1 ULP; `is_positive(FMax(FSqrt,-2))` flips `-0.0` to `+0.0` | Add `mantissa != 0xfffff` guard (or reject `F64` from `divide_straight`) + make `is_positive` 3-valued (`nonneg_and_not_nan`) before `FMax` |
| **Portal 2 (`exact-dft` PR #454)** | Linear-circuit arithmetic ops `W(N) = O(N sqrt(log N))` | Rational scalar bit-height `tau` (`CWeak`) & auxiliary flag dimension `a` (`CPrice`) | Literal tetration `tower H (m + 2)` (`tower(2,6) = 2^64` bits); even minimal `k!` Walsh denominators break `FP32` at `k=11`, `FP64` at `k=19`, `kernels#128` 9-ch RNS (`68b`) at `k=22`, 54-ch Chebyshev RNS (`362b`) at `k=75` | Fixed-bit-width Cooley-Tukey (`O(N log N)` ops x `O(log N)` bits = `O(N log^2 N)` bit-ops) wins total bit-work |
| **Portal 1A (`deterministic-mm-rate-det`)** | Exact signed integer determinant in `O~(n^a (B+1))` bit-time | 2-adic lifting precision `s = 4db + 4` across nested Hankel levels `m = N -> 1` | **POSITIVE ARCHETYPE:** Unconditional `H mod 2 = J` (`J^2 = I`) via BLS 2-massager + `F_2` PLU lift + `N`-cycle shift `L = B_3 M` | **Exact centered signed integer moment recovery** in `(-2^{s-1}, 2^{s-1})` BEFORE every projection halving `m -> m/2` eliminates Villard's symbolic homotopy height blow-up |
| **Portal 1B (`exact-hilbert-kreiss`)** | Hilbert-space power-growth bound `||T^L||` from resolvent constant `K` | Log factor `(1+log L)^{3 - beta(K)}` from `L^2` Cauchy-Schwarz squaring `B = C_K Delta^{-1-1/q}` | `2(1 + 1/q) = 3 - gamma` at `gamma = 1 - 2/q`; exact polynomial minor positivity `P_i(s) in Q_{>=0}[s]` certifies all radii `s >= 0` simultaneously | Replace `L^2` Cauchy-Schwarz with direct `L^1` resolvent / Carleson estimate (open); for finite `N`, algebraic `P_i(s) >= 0` eliminates analytic roots |
| **Portal 4 (`turing-zip`)** | Self-extracting Turing-universal `.gz`/`.zip`/`.deflate` quine | LZ77 back-reference window (`32,768 B`), `FEXTRA` jump (`65,535 B`), `ZIP32` size (`2^32 - 1`), and CRC-32 patch rank (`32/32`) | `universal.tm` (57 rules) saturates `30,127 / 32,768` (`91.94%`) of LZ77 window; `ZIP32` caps tape at `n_max = 173,182` cells (`24,800 B`/cell); raw `.deflate` without `FEXTRA` forced to grow `+1` cell/round | Primitive degree-32 CRC-32 polynomial guarantees `32/32` `F_2` patch controllability for all coupled offsets `< 2^32 - 1` bits |

---

## 4. Portal-by-Portal T0 Primary-Source Analysis & Receipts

### 4.1 Portal 3: `rysana-os/ftlc` (`2,316` stars — 100% NEW!)

#### A. N2 Breakthrough #1 — Hardware-Reproduced 1-ULP `F64` Rounding Bug in `ReciprocalSharer::divide_straight` (`src/cuda/ptx/floats.cpp:266-311`)
In strict IEEE-754 default mode (`!ftz && !fast_math`, `is_exact() == true`), `ReciprocalSharer::is_wanted()` (`floats.cpp:124`) rewrites **every** non-constant-divisor `F64` division (`i->ty == Ty::F64`).
- In the branched path (`checked_reciprocal()`, `floats.cpp:271-282`), the author explicitly rejects `F64` divisors whose top 20 mantissa bits are all ones:
  ```cpp
  Inst *ones = ib.constant(Ty::I32, 0xfffff), *high = upper_bits(ib, d);
  Inst* mantissa = ib.make(Op::And, Ty::I32, {high, ones});
  good = ib.make(Op::And, Ty::I32, {good, ib.cmp(Op::Ne, mantissa, ones)});
  ```
- In the branchless path (`divide_straight()`, `floats.cpp:285-311`), however, `straight_reciprocal()` (`floats.cpp:266-270`) calls `make_reciprocal(F64, d)` **without any `mantissa != 0xfffff` check**, and fires unconditionally whenever `is_tame(x)` and `is_apart(d)` hold (`floats.cpp:290-297`).
- **Standard CUDA C++ Reachability:** Because `float_range` (`src/cuda/ptx/ranges.cpp:259-261, 315-360`) proves `apart()` for any bounded range inside `[2^-60, 2^60]` (e.g. `double d = 2.0 - double(i & 1) * 0x1p-52;`) and `was_int()` (`floats.cpp:178`) proves `tame()` for any constant `|a| in [2^-60, 2^60]` or `double(int32_t)`, a single division `1.0 / d` (outside any loop!) triggers `divide_straight()` directly.
- **Exact Algebraic Proof of the Double Tie-to-Even Trap:**
  Let $d = 2 - 2^{-52} = \texttt{0x3fffffffffffffff}$ and $a = 2^k$ (e.g. $a = 1.0 = \texttt{0x3ff0000000000000}$).
  1. Exact quotient: $1/d = \frac{1}{2}(1 + 2^{-53} + 2^{-106} + \dots) > 0.5 + 2^{-54}$ (strictly above midpoint between `0.5` and `0.5 + 2^-53`) $\implies$ IEEE-754 `div.rn.f64` MUST return **`0x3fe0000000000001`**.
  2. On NVIDIA SM_86 hardware, `rcp.approx.ftz.f64(d)` returns `first = 0.5` (`0x3fe0000000000000`).
  3. In `make_reciprocal()` (`floats.cpp:256-264`):
     - $e_0 = \mathrm{fma.rn}(-d, 0.5, 1.0) = 2^{-53}$ (exact).
     - $e_0^2 + e_0 = \mathrm{fma.rn}(2^{-53}, 2^{-53}, 2^{-53}) = 2^{-53}$ (since $2^{-106} < \frac{1}{2}\mathrm{ulp}(2^{-53})$).
     - $r_1 = \mathrm{fma.rn}(0.5, 2^{-53}, 0.5) = 0.5 + 2^{-54}$ = **exact tie to EVEN** $\implies$ rounds DOWN to `0.5` (`0x3fe0000000000000`)!
     - Final Newton step repeats the exact same tie $\implies r_2 = 0.5$ (`0x3fe0000000000000`, 1 ULP low!).
  4. In `divide_straight()` (`floats.cpp:305-309`):
     - $q = \mathrm{mul.rn}(a, 0.5) = 2^{k-1}$ (exact).
     - $\text{rest} = \mathrm{fma.rn}(-d, 2^{k-1}, 2^k) = 2^{k-53}$ (exact).
     - $\text{ans} = \mathrm{fma.rn}(0.5, 2^{k-53}, 2^{k-1}) = 2^{k-1} + 2^{k-54}$ = **exact tie to EVEN AGAIN** $\implies$ rounds DOWN to $2^{k-1}$ (**1 ULP WRONG!**).
- **SM_86 Hardware + Exact `Fraction` Witnesses (`task-1596` & `task-1616`):**
  - `1.0 / 0x3fffffffffffffff`: exact `0x3fe0000000000001`, FTLC `0x3fe0000000000000` (1 ULP error)
  - `8.0 / 0x3fffffffffffffff`: exact `0x4010000000000001`, FTLC `0x4010000000000000` (1 ULP error)
  - Exact failure count across power-of-2 pairs in `apart() x tame()` (`[2^-60, 2^60]`): **`29,040`** positive-dividend pairs (`240` signed divisors x `121` positive powers of 2) and **`58,080`** signed-dividend pairs!

#### B. N2 Breakthrough #2 — Hardware-Reproduced 3-Valued IEEE-754 `NaN` Sign-of-Zero Bug in `is_positive` + `checked_reciprocal` + `divide_group` (`src/cuda/ptx/floats.cpp:195-202, 275, 401`)
- `ReciprocalSharer::is_positive()` (`floats.cpp:189-203`) returns `true` unconditionally for `Op::FSqrt`, `Op::FAbs`, `Op::UIToF` (and `a * a`), and returns `operand(0) || operand(1)` for `Op::FMax`.
- For `d = fmax(sqrt(u), -2.0)` with `u = -1.0` (loaded from memory):
  1. `sqrt(-1.0) = NaN`.
  2. Both IEEE-754 `fmax`/`max.f32`/`max.f64` and FTLC's own `Emitter::float_extreme()` (`emit_arithmetic.cpp:133`: `setp.leu` + `selp`) evaluate `fmax(NaN, -2.0) = -2.0 < 0`!
  3. Yet `is_positive(d)` returns `true`!
  4. In `checked_reciprocal()` (`floats.cpp:275`), `is_positive(d) == true` sets `zero = +0.0f` (`F32`) / `zero = 0` (`F64`), bypassing the negative-divisor sign guard (`floats.cpp:276`) inside `near_one(x, zero)`!
  5. When `x = +0.0` takes the fast path in `divide_group()` (`floats.cpp:399-403`) with `d = -2.0, r = -0.5`:
     - `q = (+0.0) * (-0.5) = -0.0`
     - `rest = fma.rm(+2.0, -0.0, +0.0) = -0.0` (under round-toward-`-inf`, `(-0.0) + (+0.0) = -0.0`)
     - `ans = fma.rn(-0.5, -0.0, -0.0) = (+0.0) + (-0.0) = +0.0`!
- **SM_86 Hardware + Exact Oracle Witnesses (`task-1616`):**
  - `F32`: `d = 0xc0000000 (-2.0f)`, exact IEEE-754 = `0x80000000 (-0.0f)`, FTLC fast path = `0x00000000 (+0.0f)`!
  - `F64`: `d = 0xc000000000000000 (-2.0)`, exact IEEE-754 = `0x8000000000000000 (-0.0)`, FTLC fast path = `0x0000000000000000 (+0.0)`!
  - Same reachability applies to `fmax(fabs(NaN), -2.0)` and `fmax(a * a, -2.0)` for `a = NaN`, and fires in `divide_with_branches()` (`gains()` threshold: `>= 3` divisions for F32 in a block, `>= 2` for F64 in a block, or `>= 1` F64 division inside a loop!).

#### C. N1 Honest Steelman Certifications (Preventing Overclaims)
Our SM_86 hardware sweeps (`task-1596`, `task-1616`) also **positively certified** FTLC's other exact-mode lowering paths:
- `floats.cpp::spell_roots()` (`rsqrt.approx.ftz.f32` + 1 Newton FMA): **`0` errors** across all `16,777,216` binary32 mantissas on `[1, 2)` and `[2, 4)`!
- `emit_arithmetic.cpp::reciprocal()` (`rcp.approx.ftz.f32` + 1 Newton FMA): **`0` errors** across all `16,777,216` binary32 mantissas on `[1, 2)` and `[2, 4)`!
- `emit_arithmetic.cpp::divide_by_constant()` & `divide_straight()` (`F32`, 8 divisors x `2^23` dividends): **`0` errors**! (And `divide_by_constant()` in `F64` uses exact `rn(1/c) = 0x3fe0000000000001`, so it does NOT fail on `8.0 / (2 - 2^-52)`!)
- `divide_straight()` (`F64`) across all `4,096` `uint32_t` divisors in `[2^32 - 4096, 2^32 - 1]` (every 32-bit unsigned integer whose F64 top-20 mantissa bits are `0xfffff`) x `2,048` integer dividends (`8,388,608` pairs): **`0` errors** (Bug #1 requires 53-bit mantissa `0xfffffffffffff`, reachable via `is_apart(i)`, NOT 32-bit integers).

#### D. T1 Build-vs-First-Launch Amortization Law (`nvcc.cpp:21`, `link.cpp:333-403`, `runtime.cpp:402-545`, `docs/cuda-benchmarks.md`)
- `ftlc-cuda` never runs `ptxas` or `fatbinary` at build time; it embeds raw PTX (`__ftl_cuda_ptx[]`) and defers SASS compilation to first runtime launch (`cuModuleLoadDataEx` / multi-threaded `PtxParts` `cuLibraryLoadData`, up to 16 host threads).
- Verified geometric mean across the 12 microbenchmark rows: **`27.48x`** clean-build speedup, **`1.074x`** runtime speedup (`docs/cuda-benchmarks.md` omits `E_jit` from the table, noting it only in prose).
- On regressing large-model rows (`llama.cpp` `176s -> 30.2s`, saving `145.8 s`), total lifecycle time $T(N_{\text{tok}}) = E_{\text{build}} + E_{\text{jit}} + N_{\text{tok}} / r$ crosses over in favor of AOT `nvcc` **even at `E_jit = 0`**:
  - `Kimi K3.1 Pro MXFP4` (prompt 512, `202` vs `193 tok/s`, `0.95x`): **`631,573` tokens** (**`52.11` minutes**)!
  - `DeepSeek V4.1 Flash` generation (`8xB300`, `69.5` vs `68.9 tok/s`, `0.99x`): **`1,163,617` tokens** (**`4.65` hours**)! Any nonzero driver JIT time `E_jit > 0` shifts both crossovers strictly earlier.

---

### 4.2 Portal 1: `Zer0codestuff/fast-matrix-multiplication`

#### A. Portal 1A (`results/deterministic-mm-rate-determinant/PAPER.md` — 100% Untouched by `lpi505`)
- **Algorithmic Mechanism:** Replaces Villard's (Nov 2026) formal symbolic homotopy (whose bivariate coefficients can inflate in integer bit-length) with a 4-stage literal-integer 2-adic pipeline:
  1. Deterministic BLS (2019) reduced 2-massager $U = A P_1 M_1 S^{-1}$ ($S = \operatorname{diag}(2^{e_i})$, $|(M_1)_{ki}| < 2^{e_i}$, $|U_{ji}| \le n \max|A_{kl}|$, capped-promise singularity check).
  2. Deterministic $\mathbb{F}_2$ PLU factorization of $(U \bmod 2)^{-1}$ lifted to literal $\{0,1\}$ unimodular integer factors $P_2 \in \mathrm{GL}_n(\mathbb{Z})$ giving $B_2 = U P_2 \equiv I_n \pmod 2$.
  3. Power-of-2 identity padding $B_3$ ($N = 2^{\lceil\log_2 n\rceil}$) and $N$-cycle shift $L = B_3 M \equiv M \pmod 2$, unconditionally forcing block Hankel $H \equiv J \pmod 2$ ($J^2 = I$) at **every** recursion level $N = md$.
  4. Dixon 2-adic lifting of $H D = -R$ at $s = 4db + 4$ via polynomial middle products + Newton polynomial matrix right-inversion $R \leftarrow R(2I_m - QR)$ + **exact centered signed integer moment recovery** in $(-2^{s-1}, 2^{s-1})$ BEFORE every halving $m \mapsto m/2$.
- **Exact Zero-Float Oracle Receipt (`16/16` exact matches vs independent Bareiss & Cauchy closed forms):**
  - Random nonsingular (`n = 2, 3, 4, 5, 6, 8`): `6/6` exact.
  - Singular (`zero_4x4`, `rank1_4x4`, `rank3_4x4`, `block_sing_5x5`): `4/4` cleanly rejected with exact `0` return.
  - High 2-adic valuation (`2^5 * A`, `sum_e = 21`): `1/1` exact.
  - **`definition#77` Scaled Hilbert Matrix Stress (`A_n = lcm(1..2n-1) * H^(n)`, `n = 2..6`):**

| `n` | `N_pad` | `lcm` bits | Exact `det` bits | `v_2(det)` | BLS `sum_e` | Max `s = 4db+4` bits | Exact Cauchy Match |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 2 | 2 | 3 | 2 | 0 | 0 | 36 | PASS |
| 3 | 4 | 6 | 7 | 2 | 2 | 116 | PASS |
| 4 | 4 | 9 | 13 | 0 | 0 | 164 | PASS |
| 5 | 8 | 12 | 19 | 5 | 5 | 420 | PASS |
| 6 | 8 | 15 | 32 | 4 | 4 | 516 | PASS |

  Notice `sum_e == v_2(det)` identically on every ill-conditioned Hilbert matrix, and the $H \bmod 2 = J$ invariant held at every level (`levels = 2..4`)!

#### B. Portal 1B (`results/exact-hilbert-kreiss-exponent/PROOF.md` — Delta Beyond `lpi505`)
- **Polynomial-Minor Nonnegativity Certificate (`P_i(s) in Q_{>=0}[s]`):** Extended `verify.py`'s `12`-matrix check (`d in {3/5, 4/5}`) to **`864` damped polynomial minors** across 8 Pythagorean `(d, K)` pairs up to `d = 180/181, K = 181/19, N <= 48`, PLUS **`520` undamped (`rho = 1`)** one-sided and joined shift minors (`1,384` total minors): **`0` negative coefficients!** The `i = 1` algebraic invariant explains why: `b = 2d/(1+d) < 1 => w_1^2 < 2`, keeping the `s^2` term `4 + d^2 - (1-d^2)w_1^2 + d^2 w_2^2 > 2` strictly positive for all `d in (0, 1)`.
- **Open Log-Factor Anatomy:** Proposition 3 yields $B = C_K \Delta^{-1-1/q}$; Section 4 applies Cauchy-Schwarz to $\langle R_T(z)x, R_{T^*}(\bar z)y\rangle$, squaring $B$ into $\Delta^{-2(1+1/q)} L^\gamma = \Delta^{-(3-\gamma)} L^\gamma$ (verified identically `2(1+1/q) = 3 - gamma` for `gamma = 1 - 2/q`), which optimizes at $\Delta = (1-b)/(2(1+\log L))$ to yield `(1+log L)^{3 - beta(K)}`. Eliminating the log factor strictly requires bypassing $L^2$ Cauchy-Schwarz via a direct $L^1$-resolvent estimate.
- **Explicit `N0` Razor (Hilbert Matrix vs Hilbert-Space Kreiss):** Verified `H_N` is symmetric and strictly positive-definite (`Cauchy leading minors > 0` for `N = 1..8`) with spectral norm `< pi` (Schur 1911). Therefore `H_N / pi` is a **normal self-adjoint contraction** with Kreiss constant `K = 1` and `beta(1) = 0` — any claim linking `definition#77`'s Hilbert matrix to Hilbert-space Kreiss power blow-up is **`N0` FALSE** and explicitly blocked.

---

### 4.3 Portal 2: `bigospeedrun.com/exact-dft` (Alman PR #454 `ExactTarget` — Delta Beyond `lpi505`)
- **Verbatim Formal Proof of Tetration Bit-Width Inversion (`bigospeedrun/verifier` commit `76cb19c486eb`):**
  - `Submission/Sharp/Sizes.lean:33-35`:
    ```lean
    def tower : ℕ → ℕ → ℕ
      | 0, m => m
      | h+1, m => 2 ^ tower h m
    ```
  - `Submission/Sharp/CBound.lean:21-27`: `CWeak ζ t x` measures rational scalar bit-height `t` (`CWeak.nat : n ≤ 2^t`).
  - `Submission/Sharp/CRate.lean:434-437`: `CPrice ζ A p a τ` bounds auxiliary flag size `|I| ≤ a`, flag length `f.len ≤ a`, and scalar bit-height `τ`.
  - `Submission/Sharp/CRational.lean:80-93`: both `SparseCall` and `Wide` instantiate `CPrice ζ ... (p*r*(b.sqrt+1)) (tower H (m+2)) (tower H (m+2))`!
  - Even at `H = 2, m = 4` (`m + 2 = 6`), `tower 2 6 = 2^64` bits (`tower 3 6` has `2^64 + 1` bits!).
- **Exact Hardware & `kernels#128` RNS Bit-Ceiling Collision Table (from minimal `k!` Walsh denominators alone, `a = k^2`, `N = 2^a`):**

| Target Arithmetic Ceiling | Bit Limit | First Breaking `k` | `k!` Bit-Length | Min Walsh Dim `a = k^2` |
| --- | ---: | ---: | ---: | ---: |
| `FP32` significand | 24 b | `k = 11` | 26 b | `a = 121` |
| `FP64` significand | 53 b | `k = 19` | 57 b | `a = 361` |
| `kernels#128` 9-ch RNS | 68 b | `k = 22` | 70 b | `a = 484` |
| `kernels#128` 54-ch Chebyshev RNS | 362 b | `k = 75` | 364 b | `a = 5,625` |

- **Bit-Complexity Inversion:** Cooley-Tukey spends `O(N log N)` ops at `O(log N)` bits = `O(N log^2 N)` bit-ops. Alman PR #454 achieves the arithmetic optimum `O(N sqrt(log N))`, but its formal `CWeak` scalar height is `tower H (m+2)` (hyper-exponential in `log N`), strictly inverting total bit-work!

---

### 4.4 Portal 4: `anar-bastanov/turing-zip` (Delta Beyond `lpi510`)
- **Format-Boundary Capacity Equations (`gz/compiler.py:173-189`, `zip/compiler.py:766-771`):**
  1. **`.gz`:** `FEXTRA <= 65,535 B` allows an out-of-band header skip across `junk`, keeping the per-cell rule table inside the LZ77 back-reference window (`WINDOW = 32,768 B`). `universal.tm` (57 rules) uses `30,127 B` = **`91.94%`** of the `32,768 B` window!
  2. **`.zip`:** Hard `NoFit` wall when `cell_size > 32,768 B`, PLUS `ZIP32` archive size cap `len(front) + n * cell_size + len(back) < 2^32 - 1` (`zip/compiler.py:771`), giving exact maximum tape length `n_max = 173,184` (raw ceiling) / **`173,182`** (with 2-cell front+back envelope) for a `24,800 B`/cell machine.
  3. **Raw `.deflate`:** Absence of `FEXTRA` jump forces monotonic **`+1` cell/round** growth (no bounded-size quine possible without a container skip header).
- **Exact Coupled CRC-32 Controllability Verification:** Directly verified `32/32` full `F_2` rank for both single-position 4-byte patches and `gz/compiler.py:194`'s two-position coupled patch (`[CODE_SIZE - 4, size - 4]`) across 12 distances up to `30,127 B`. Because CRC-32's generator polynomial is primitive of degree 32, $(1 + x^{8\Delta}) \not\equiv 0 \pmod{P_{\text{CRC32}}}$ for every offset `1 <= 8*Delta < 2^32 - 1` (`536,870,911 B`), guaranteeing unconditional rank-32 solvability across every valid `.gz` cell size!

---

## 5. SOP-27 Mandatory T1–T4 Why-Peel

| Layer | Question | Verified Separation Across All 4 Portals |
| --- | --- | --- |
| **T1 (Prototype / Benchmark Friction)** | What is merely measurement omission or missing guard code? | `ftlc` omits `E_jit` from its `27x` build table (`docs/cuda-benchmarks.md`); `ftlc`'s Bug #1 is a literal 3-line omission of `checked_reciprocal`'s `mantissa != 0xfffff` guard inside `divide_straight()`; `ftlc`'s Bug #2 is conflating `>= 0` with `not NaN` in `is_positive(FMax)`. All three are T1/T2 fixable in compiler code without losing core PTX architecture! |
| **T2 (Representation Choice)** | What changes when you switch algebraic/data representation? | Switching from Villard's formal `t`-homotopy to literal centered 2-adic integer moments (Portal 1A) collapses bit-height blow-up to `O~(n^a (B+1))`. Switching from `rcp.approx.ftz.f64` Newton iteration to exact `rn(1/c)` (`divide_by_constant`) eliminates the `0x3fffffffffffffff` double tie-to-even trap. Switching `.deflate` to `.gz` (`FEXTRA`) stops `+1` cell/round growth. |
| **T3 (Algebraic / Hardware Structural Invariant)** | What invariant holds across every valid implementation on the target machine? | (1) On NVIDIA SM_86, `rcp.approx.ftz.f64(2 - 2^-52) = 0.5` traps any round-to-nearest-even Halley/Newton iteration at `0.5` via exact midpoint ties (`0.5 + 2^-54 -> 0.5`); (2) IEEE-754 §6.3 `fma.rm` preserves `-0.0` ONLY when `d > 0` (`(+0.0)/(-2.0)` flips to `+0.0` under `fma.rn(-0.5, -0.0, -0.0)`); (3) `L = B_3 M == M (mod 2)` forces `H mod 2 = J` (`J^2 = I`) at every halving level; (4) `P_i(s) in Q_{>=0}[s]` holds across all `1,384` tested Kreiss tridiagonal minors. |
| **T4 (True Mathematical / Information-Theoretic Rooflines)** | What cannot be bypassed by ANY engineering? | (1) Morgenstern's `Omega(sqrt(log N))` bit-width lower bound for `O(N sqrt(log N))` DFT circuits (`exact-dft` cannot run at `O(1)` bit-width); (2) Total lifecycle amortization `E_build + E_jit + R * C_run` (any runtime regression `< 1.00x` like `Kimi MXFP4 0.95x` strictly loses to AOT past `R*`); (3) LZ77 `32,768 B` window + `ZIP32 < 2^32 - 1` format ceilings; (4) Hilbert-space Kreiss sharp exponent `beta(K) = 2*sqrt(1 - 1/K^2) / (1 + sqrt(1 - 1/K^2))` (cannot be beaten by any operator with resolvent constant `K`). |

---

## 6. Strict `N0` / `N1` / `N2` Novelty Ledger

- **`N2` (Net-New Discovery / Counterexample):**
  1. `rysana-os/ftlc` Bug #1 (`floats.cpp:266-311` `divide_straight` F64 1-ULP rounding failure on `1.0 / (2.0 - 2^-52)` and `58,080` signed power-of-2 pairs in `apart() x tame()`, hardware SM_86 + exact `Fraction` proven).
  2. `rysana-os/ftlc` Bug #2 (`floats.cpp:195-202,275,401` `is_positive(FMax(FSqrt, -2.0))` 3-valued `NaN` sign-of-zero flip `-0.0 -> +0.0` in both `F32` and `F64`, hardware SM_86 + exact IEEE-754 oracle proven).
  3. Complete exact zero-float oracle & `definition#77` scaled-Hilbert stress verification of `deterministic-mm-rate-determinant` (`16/16` exact, `sum_e == v_2(det)`), unifying Portal 1A as the positive bit-width-conservation dual to Portals 2–4.
- **`N1` (Verified Quantification / Steelman Certification / Formal Extraction):**
  1. SM_86 exhaustive `2^24` certification of `ftlc` `spell_roots()` & `Emitter::reciprocal()` (`0` errors), 8 F32 divisors x `2^23` (`0` errors), and `4,096` `uint32_t` `0xfffff` divisors x `2,048` (`0` errors).
  2. Exact `ftlc` build-vs-JIT crossover tokens (`Kimi MXFP4`: `631,573` tok / `52.11 min`; `DeepSeek gen`: `1,163,617` tok / `4.65 hr` at `E_jit = 0`).
  3. Verbatim Alman PR #454 `tower H (m+2)` tetration bit-height extraction + exact `FP32`/`FP64`/`kernels#128` RNS (`68b`/`362b`) ceiling break table.
  4. `1,384` exact `Fraction` Kreiss polynomial-minor certifications (`0` negative coefficients) + exact `2(1+1/q) = 3 - gamma` log-factor anatomy.
  5. Exact `turing-zip` `91.94%` LZ77 window saturation, `ZIP32` `n_max = 173,182` cap, and `32/32` coupled CRC-32 controllability up to `2^32 - 1`.
- **`N0` (Blocked / Refuted False Leads):**
  1. **KILLED:** Naive conjecture that `definition#77`'s Hilbert matrix `H_N / pi` is a Hilbert-space Kreiss extremizer (`H_N / pi` is Hermitian PSD normal -> `K = 1, beta = 0`, strictly power-bounded).
  2. **KILLED:** Conjecture that `ftlc`'s F32 `spell_roots` / `reciprocal` or `uint32_t` F64 `divide_straight` divisors break IEEE-754 rounding (`0` errors on hardware SM_86).

---

## 7. SOP-22 `U-1..U-5` Unlock Horizon & Phase-2 Prover Target Spec

- **`U-1` (Immediate Pure-`Init` Lean 4 Target — `ESCALATE_TO_PROVER`, `Moissanite-Labs/kernels`):** Formalize the two `ftlc` exact IEEE-754 counterexample theorems (`double_tie_to_even_rcp_f64_1ulp_witness` over exact `Nat`/`Rat` dyadic IEEE-754 rounding and `signed_zero_fma_rm_rn_sign_flip` over 3-valued IEEE-754 sign-zero algebra) PLUS the `E_build + E_jit + R * C_run` AOT-vs-JIT crossover theorem (directly extending our `kernels#128`/`#103` amortization formalism!).
- **`U-2` (Immediate Pure-`Init` Lean 4 Target — `ESCALATE_TO_PROVER`):** Formalize Zer0codestuff's cyclic mod-2 block-Hankel invertibility theorem (`L mod 2 = M => H mod 2 = J => J^2 = I => det(H)` is odd => unique Dixon 2-adic lift at every level `N = md`) and centered signed-integer moment recovery theorem (`|H_k| < 2^{s-1}`).
- **`U-3` (`RE_ENTER_PORTAL`):** Prove `P_i(s) in Q_{>=0}[s]` inductively for all `N` and `d in (0,1)` as a pure-`Init` algebraic certificate for finite-dimensional Hilbert-space Kreiss shifts (replacing analytic square roots with rational polynomials).
- **`U-4` (RNS / Exact-Transform Architecture):** Combine Alman's `tower` bit-width wall with `kernels#128` 9-ch (`68b`) / 54-ch (`362b`) RNS ceilings to formalize the exact bit-complexity Pareto frontier between Cooley-Tukey and Morgenstern-optimal circuits.
- **`U-5` (Responsible Disclosure Gate — Strict `SOP-23` Hold):** Both `ftlc` bugs have minimal self-contained CUDA C++ reproducers and 1-line surgical fixes (`mantissa != 0xfffff` guard in `divide_straight` + `NaN`-safe `is_positive`); hold strictly internal until explicit user approval before any external issue/PR.

---

## 8. Reproducibility & Hygiene Receipts

- **Standalone Exact Oracle:** `probe_kreiss_dft_ftlc_turingzip.py` (pure stdlib `int`/`Fraction`/`zlib`, zero shared code with portals)
  - Script SHA-256: `42f45c87ce5a120355f93e19bb75cf62c01bc1f1f1a6b4af4630ce80132ee817`
  - AST bare `assert` count: **`0`** (`AST_ASSERTS = 0`)
  - 3-Mode byte-identical stdout SHA-256 (`-I -B`, `-I -O -B`, `-I -B -W error`): `e7cedd6dae8be920ab40f27a779e1b3962534fda14c5b93d8f20b3b5e99b6d62`
  - Canonical `REPORT_SHA256`: `c7e5b39c98df6550036b64ab3357945fb01be8f09b86e6133bbd308a09a72ae6`
  - `__pycache__` / `.pyc` count: **`0`**
- **SM_86 Hardware Micro-Probes:** Executed under `host_resource_guard.py --require-gpu-idle`, all `/tmp` artifacts removed immediately post-run; post-exit `nvidia-smi` confirmed **`2 MiB` VRAM / `0 %` util / `0` compute apps**.
- **Privacy / Leak Check:** Zero absolute home paths, zero secrets, zero internal host IDs.
