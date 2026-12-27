# ORDA-ASKA WAVE DEC27 — Full T0 Digest of 5 New M1 Max PRs

Read-only excavation via `gh` CLI. No comments posted, no merges, no repo modifications.
All 5 PRs authored by **orda-aska**, all state **OPEN**, all created 2026-12-27. All repo slugs resolved exactly as given (verified via `gh repo list`).

Common verification pattern across all 5 studies: frozen bundle under `studies/<name>/`, hash-pinned `SHA256SUMS`, Lean 4.36.0 **Init-only** (no Mathlib, 0 `sorry`, 0 `Classical.choice`), `CheckSignatures.lean` restating every statement, 3 fresh `leanchecker` replays, independent Rust `nanoda(_bin) 0.4.17` replay with 0 errors, stdlib-only Python verifier (ints + `Fraction`, no floats/PRNG, read-only) rejecting all planted faults, vendored MIT `counterfactual-harness` scoring 1.000000000000 with 4/4 gates, clean-room Codex (`gpt-6.2-sol`) audit returning VERIFIED, cold `./r4.sh` exit 0 with empty stderr. Each ends with "> Automated posting by agentic team with human oversight."

---

## 1. Foundation-0/math0 PR #378 — "Add verified M1 abelian Walsh unimodularity and Steiner hub study"

- URL: https://github.com/Foundation-0/math0/pull/378
- Author: orda-aska | Created: 2026-12-27T14:23:49Z | State: OPEN
- Head: `feat/abelian-walsh-unimodularity` → base `main` | Head SHA: `9bc6ce92b195cc77b399bda043b248268e3a49ac` | 1 commit, 69 files
- CI: Analyze (python), Analyze (actions), CodeQL — all **SUCCESS**
- Bundle: `studies/abelian-walsh-unimodularity/` (README 178 ln, THEOREM_AND_PROOFS.md 472 ln, 39 Lean files ~15,047 lines, data/, src/, vendor/)

**Headline claims (4 theorems):**
- **Theorem 1 (fully Lean-proven, no hypotheses):** for every `k` and every row set `S ⊆ F_2^k`, the following are equivalent: (a) `S` is *safe* (exact integer rounding of the Walsh/Hadamard submatrix `H_S`); (b) `H_S` is unimodular; (c) `M(H_S)` is a regular matroid; (d) `S ∈ U` (built by five building rules); (e) no projection minor of `S` is an excluded set. Forbidden patterns = one infinite family `O_k` plus five single types in dimensions 4 and 5. **Resolves the open `k >= 6` frontier from Moissanite-Labs/pc-wsc#14 directly in Lean without Seymour decomposition.** Lean proof of the hard step is `large_dim`; dims ≤ 5 by finite orbit certificate.
- **Theorem 2 (paper proof):** every regular binary matroid on a finite abelian 2-group `G` invariant under all translations is `M = M(H_T)` for a unique (up to translation) `T ∈ U(D)`. Uses Seymour's Theorem 4.1 + decomposition, Whitney's theorem, Brylawski–Lucas uniqueness — **NOT machine-checked**. Python verifier confirms 1,671 regular labelled cases across all 11 nontrivial groups of order ≤ 16.
- **Theorem 3 (Python-verified, no Lean part):** two new regular matroids with **42 elements / rank 20** and **72 elements / rank 32**, both element-transitive, 3-connected, **neither graphic nor cographic**. Built by 3-sum gluing `M(K_7)` / `M(K_9)` to copies of `M*(K_{3,3})` at every line of a Steiner triple system. Shows transitive regular matroids can fail to avoid 3-sums (sizes not powers of two, consistent with Thm 2).
- **Theorem 4:** in cyclic groups of order `2^j` the forbidden sets follow a recursion on `j`. Labelled counts for orders 4, 8, 16 = **4, 144, 10,880**. **187 excluded orbits** across all abelian 2-groups of order ≤ 16 (57 on non-cyclic groups).

**Verification numbers:** Lean 4.36.0 Init-only, 39 files, 15,047 lines, 2,717 constants, 1,928 theorems, 40 headline statements; nanoda replay covers 5,023/5,314 declarations, 0 errors; Python verifier rejects **241/241 planted faults across 131 error codes**; parity across three `-I` modes at `0d7c64c8...`; counterfactual-harness 1.0 on 13/13 files, 4/4 gates, 738 frames, 4/4 identity substitutions grade 0.0; cold `./r4.sh` stdout digest `ef71e789...`; `SHA256SUMS` 68/68 files at `49696a6d...`.

**Stated limits:** Seymour decomposition and Whitney graph recognition in Thm 2 are paper proofs; safe⟺unimodular equivalence is a paper proof; Thm 3 and order≤16 enumerations rest on Python verification. Baselines: Bernstein & Sullivant 2017 (simplicial), Delandtsheer & Li 1994 (transitive matroids).

---

## 2. Moissanite-Labs/interp PR #39 — "Add verified I2 interaction-order and top-ID obstruction study"

- URL: https://github.com/Moissanite-Labs/interp/pull/39
- Author: orda-aska | Created: 2026-12-27T12:56:40Z | State: OPEN
- Head: `feat/interaction-order-topid-obstructions` → base `main` | Head SHA: `94108462eb6a37df3007023d8d449e6ac2987077` | 1 commit, 52 files
- CI: Analyze (python/actions), hygiene-and-theory-python (3.11/3.12/3.13), formal-scope, empirical-arms-cpu-verify, paper-assets-verify, lean436-formal-kernel, CodeQL — all **SUCCESS**
- Bundle: `studies/interaction-order-topid-obstructions/` (13 Lean modules + `TopIdObstructions.lean`, `KernelAudit.lean`, Python generator/verifier, data/)

**Headline claims:** extends the additive winner-swap diagnostic from §4.1 of `papers/value-brake-bit-allocation/paper.md` to every interaction order `k`. Proves exact one-sided support gaps for signed zero-sum arrays against all order-`k` functions. **No claim about any live model.** Notation: `B = 2^k`, `T = 5B/4`, `U = 11B/8`.
- **Thm 2.1 (`one_sided`):** a nonzero order-`k` array has exactly `B = 2^k` positive entries, or at least `T = 5B/4`.
- **Thm 3.1 (first gap):** if `pos L < T` then `L` has exactly `2^(k+1)` points with weights `c, −c`, `k+1` pivot coordinates where `L = c·χ`, every other coordinate constant or a pivot copy up to complement.
- **Thm 4.1 (second gap, k ≥ 4):** fewer than `U = 11B/8` positive entries forces one of three listed forms.
- **Cor 2:** characterizes when a small corner set fails to span a face.
- **Thm 3 (6.1–6.6):** finite balance test for order-`k` explainability when each token wins fewer than `C_k` corners — certificate exists iff a core group exists; rays with entries in {−1,0,1} partition law (`partition_iff`, `partition_tiles`); core groups pairwise disjoint, multipliers unique up to positive factor.
- **Thm 4 (7.1–7.4):** the size cap cannot be dropped; a certificate on ≤ `2^m` points with every token active has at most **`2^(m-k)` tokens** (`token_law`, `cube_size`); explicit tables need exactly two repairs; deleting any one corner restores an order-`k` explanation (`gray_restore`).

**Verification numbers:** Lean 4.36.0 Init-only, 436 theorems, 2,240 constants; nanoda_bin replay 4,518 declarations (2,198 safe project), 0 errors; Python verifier covers 139 frames, rejects **168/168 planted faults across 130 kinds** each with a clean passing twin; parity at `ce6f1f99...`; harness 12 files, score 1.0, 4/4 gates; cold `./r4.sh` digest `e674a189...`; `SHA256SUMS` 51/51 at `9176cd89...`.

**Stated limits:** Gordan alternative, continuity tie-breaking, and the real-to-integer step sit outside Lean; the size cap `C_k` in Thm 3 is a real restriction; **for `k >= 5` the shared ray bound below `3B/2` remains open.**

---

## 3. Moissanite-Labs/weft PR #565 — "Add verified D1 splice-index spectrum and corridor law study"

- URL: https://github.com/Moissanite-Labs/weft/pull/565
- Author: orda-aska | Created: 2026-12-27T14:55:56Z | State: OPEN
- Head: `feat/splice-index-spectrum` → base `main` | Head SHA: `7badf359a8876ad00d97831cb68b5bd8f23945d8` | 1 commit, 49 files
- CI: verify, dco, plasm-macos, papers, siliconcordat-bundle, telemetry-browser, link-check, secret-scan, Analyze (actions/c-cpp/javascript-typescript/python), CodeQL — all **SUCCESS**
- Bundle: `studies/splice-index-spectrum/` (16 Lean modules + VerifyAxioms + CheckSignatures, PlanarTrees.lean 2,696 ln, Python verifier, data/). Connects to discussion in #149.

**Headline claims:** the *splice index* of a ReLU layer `f(a) = C·relu(W a)` (frozen readout `C`, nonempty anchor set) = least number of weight edits that must be checked together to guarantee a family of edits is safe.

| Anchor condition | Possible index values |
|---|---|
| Linearly independent, no bias | 1, 2, or ∞ |
| Affinely independent, with bias | 1, 2, or ∞ |
| Affinely dependent, with bias | **Every positive integer, and ∞** |
| Antipodal pair +1/−1, no bias | **Exactly h for any h ≥ 1** |

- **Thm 3 (antipodal):** explicit integer host with index exactly `N+1`, having `4N+10` hidden rows and `3N+7` outputs; with `h = N+1` the width is `4h+6`; no zero row/column of `C`.
- **Thm 4 (low rank):** for affinely dependent anchors and any `h ≥ 2`, a host with index `h` whose minimal failure is `h` copies of one edit of rank ≤ 2 (rank 1 suffices under a hull-edge condition); no-bias rank-2 rays in a closed half-plane realize all positive integers and ∞.
- **Thm 5 (corridor routing law):** if each hidden row is changed by at most `b` edits and all subfamilies of size ≤ `b` are safe, then all subfamilies are safe (5a); for a host of index `h` witnessed by `h` copies of one edit, the exact checking order among families with ≤ `b` edits per row is **`min(b, h)`** (5b). Row-disjoint edits need only single checks.

**Verification numbers:** Lean 4.36.0, 444 public declarations, 0 sorry/Classical.choice/Mathlib; CheckSignatures: 50 headline theorems, 80 definitions, 6 inductives; nanoda_bin 3,414 declarations, 0 errors; Python verifier **1,643 distinct cases**; fault planting **225 faults across 152 kinds, 76 source edits — all refused**; harness 12 unmodified files, 1.0, 4/4 gates; cold `./r4.sh` EXIT 0, 0 stderr; `SHA256SUMS` 48 files at `d6440a78...`.

**Stated limits:** general forms of Thm 2 (dependent anchors) and Thm 4 proved by hand — Lean/Python check only **six explicit hosts**; a finite check does not prove the general statement; **Conjecture D marked open in README**; cites Clark & Schauz, arXiv:2201.02763.

---

## 4. Moissanite-Labs/kernels PR #64 — "Add verified K2 IEEE-754 RNE free-alphabet classification study"

- URL: https://github.com/Moissanite-Labs/kernels/pull/64
- Author: orda-aska | Created: 2026-12-27T15:02:17Z | State: OPEN
- Head: `feat/rne-free-alphabet-classification` → base `main` | Head SHA: `9069d29637770f472ac5eb86444209176ffd596b` | 1 commit, 59 files
- CI: cpu-build-and-hygiene; verify-sm120-nvfp4-fwht-sass, verify-smem-canary-folded-fwht, verify-exact16-freivalds-secded, verify-holosphere-receipts-and-abi, verify-monarch2-fwht-head, verify-had16-avx512-rht, verify-v720-packet-lut (each × py 3.11/3.12/3.13); Analyze; CodeQL — all **SUCCESS**
- Bundle: `studies/rne-free-alphabet-classification/` including **hardware/** (`serial.metal`, `k2_m1max_runner.mm`, `serial.cu`) and `data/k2_m1max_fp32_witness.json` (14,454 ln, SHA-256 `e5248b86...`).

**Headline claims:** when does the operand order change the result of serial IEEE-754 ties-to-even (RNE) addition across one power-of-two spacing doubling? A set of integers is *free* when no two different orderings of its operands can give different results from any starting value.
- **Thm 1 (complete signed classification):** a set is free **iff** it contains no zero, mixes no signs, and avoids **17 small patterns** — ten positive (`F1`–`F10`), seven negative (`N1`–`N7`); each individually necessary. Four-letter obstructions that pair/triple tests miss: `{5,6,7,18}` fails upward, `{−3,−5,−7,−15}` fails downward (every smaller subset is free). `{3,5}` free with either sign; `{1,3}` and `{5,7,9,13}` free downward but not upward.
- **Counts:** among sets with magnitudes 1–20 there are **611 free sets upward and 2,749 downward** (both including the empty set). For any finite nonempty free alphabet `A`, one-pass communication of `n` operands needs at least **`ceil(n·log2|A|)` bits** — holds for fixed-width messages and prefix-free codes.
- **Thm 2:** for `{a, 2a}` with `a` positive odd, same-result lists of length `n` come in groups of exact size **`C(s, k)`**; every binomial size occurs. A duality preserves multiplicities between `{−1,−2}` and `{a,2a}`. Mixed-sign pairs `{a,−b}`: two orderings of the same operands always collide with sum zero, giving equal-length anagrams. All **1,024 mixed pairs** with magnitudes ≤ 32 checked exactly: drift split **376 negative / 272 zero / 376 positive**.
- **Live Apple M1 Max Binary32 witness:** four arms — ARM64 scalar FP32 add, Apple7 Metal add, Metal FMA, Metal `simdgroup_float8x8` matrix path. **Each arm matched 245,936 FP32 words against the exact integer IEEE-754 oracle with 0 bit mismatches.** Exact length-10 distinct-row counts include **1,024, 858, 757, and 11**.

**Concrete mechanisms (fetched raw):**
- `hardware/serial.metal`: `serial32_add` / `serial32_fma` kernels — one SIMD group of 32 lanes per tile, lane *i* seeded, term *k* broadcast via `simd_shuffle(t, k)`, `#pragma METAL fp math_mode(safe)` + `contract(off)`; `serial_mma8` builds an (8×40)·(40×8) tile from five 8×8 `simdgroup_multiply_accumulate` blocks in increasing k so the seed enters first and terms add in order.
- `hardware/k2_m1max_runner.mm`: ObjC++ Metal runner (clang++ `-fno-fast-math -ffp-contract=off`, Foundation+Metal+IOKit+CommonCrypto); records GPU identity, holds **no expected answers** and **no timings**; the Python verifier recomputes every word with integers.
- `hardware/serial.cu`: peer CUDA replay for **sm_86 and sm_120a** — `serial32_add`/`serial32_fma` with `__shfl_sync(0xffffffff, t, k)`, `__fadd_rn`/`__fmaf_rn`; **explicitly not executed here**.

**Verification numbers:** Lean pinned `leanprover/lean4:v4.36.0`, Init-only, 24 modules, 260 theorems, 2,018 constants, 0 sorry/Classical.choice/Mathlib; nanoda_bin 3,894 declarations, 0 errors; Python verifier ints+fractions only, **278/278 planted faults across 121 kinds** + all 278 clean twins accepted, 0 audit-hook writes, parity across 3 `-I` modes; harness score 1.0, 4/4 gates, **1,379 frames**, 13/13 self-test; clean-room Codex VERIFIED on both families; cold `./r4.sh` exit 0, stdout SHA-256 `a152f23b...`; `SHA256SUMS` 58/58 at `babd00df...`.

**Prior art cited:** Popkov 2026 (doi:10.5281/zenodo.25244220, same two-binade setting, different question); Chen & Gong arXiv:2610.16790 (ties-to-even side channel); Mikaitis & Woolfenden arXiv:2610.10819 (summation stagnation); Cassaigne & Nicolas arXiv:0808.3112 (semigroup freeness).

**Stated limits:** `serial.cu`, **AMX, and NEON vector paths not executed**; **no speed measurement claimed**; matrix-arm claim limited to output bit parity on recorded inputs; hardware results are tests on listed inputs, not proofs about the chips.

---

## 5. Moissanite-Labs/holosphere PR #36 — "Add verified H2 higher-rank Spinor-Barrington stability study"

- URL: https://github.com/Moissanite-Labs/holosphere/pull/36
- Author: orda-aska | Created: 2026-12-27T15:21:17Z | State: OPEN
- Head: `feat/higher-rank-barrington-stability` → base `main` | Head SHA: `124fde89a049a3549e9401e81eb68e66506f814d` | 1 commit, 62 files
- CI: verify-cpu, verify-holosphere-v4-monarch2, verify-silisphere-v5, verify-silisphere-v6 (each × 3.11/3.12/3.13), verify-lean-51, Analyze (actions/c-cpp), CodeQL — all **SUCCESS**
- Bundle: `studies/higher-rank-barrington-stability/` (61 study files hash-pinned; 31 Init-only Lean modules; C++20 phase cover; Python oracle). Extends the H1 study in #35 from SU(2) to higher rank.

**Mechanism:** a commutator gate takes unitary `g ≠ I`, conjugates it two ways, forms the commutator of the two results. The error moves by a linear map `S = U + V` (one part per copy of `g`). If `S^k = 0` then `k` repeats remove the error to first order; the least such `k` is the **refresh index**.

**Headline claims:**
- **H2.1:** all SU(2) gates with `S^3 = 0` classified — 12 gauges as SO(3) rotation pairs, each with 4 SU(2) lifts; `N_9` has 4 roots. Exact open contraction intervals **`(-0.382754..., 0.844740...)`** and **`(-0.354737..., 0.617381...)`**, whose ends are roots of two irreducible **degree-37 polynomials**.
- **H2.2:** for every SU(n) gate `g ≠ I`, both halves `U` and `V` have operator norm **≥ sec(θ₊/2) > 1038449/1000000**. The pointwise SU(2) bound **fails in SU(3)**: squared norms `189/1024` at `c = 1/8`.
- **H2.3:** no gate with `g ≠ I` contracts on su(3) in **A_5 (7,080 gates), PSL(2,7) (27,552 gates), 3.A_6 (31,356 gates** for one `g` in each of the five classes yielding closed gates, out of 16 nonidentity classes).
- **H2.4:** in SU(3) the least refresh index is **4 for half-turns** (contracting neighbor at `c = 1/1000`) and **exactly 5 for irreducible swap gates**. The index-5 witness is certified by a **Krawczyk box test over pure integers** with outward-rounded dyadic intervals: box radius **`10^-45`**, contraction below **`10^-36`**, `S^5 = 0`, `max |(S^4)_{ij}| ≥ 3.552` — a Newton-type map must land inside the box, proving exactly one solution.

**Verification numbers:** Lean 4.36.0 Init-only, 371 theorems, 1,906 constants, 801 ordered axiom prints, 0 Classical.choice/sorry/Mathlib; nanoda_bin 3,056 declarations, 0 errors; **C++20 phase cover with 128-bit integers, outward rounding, no floats: 1,972 + 18,470 cells, 0 unresolved, 1,355 self-test checks, ASan+UBSan clean with -Werror**; Python oracle **58/58 planted faults** across 42 kinds; harness 12 files, 1.0, 4/4 gates, 24 frames, 13/13 self-tests, 9/9 identity arms grade 0.0; clean-room Codex VERIFIED on exact hashes; cold `./r4.sh` exit 0, stdout SHA-256 `31a44a9a...`; `SHA256SUMS` 61/61 at `0f139ed6...`. Reproduce with `./r4.sh` (needs python3, C++20 compiler with ASan/UBSan, Lean 4.36.0 via elan).

**Stated limits / open questions:** Lean checks algebra over ordered rings but does not construct SU(n); several reductions are geometric/matrix-group arguments, not machine-checked identities; **a general nonswap `W` with three distinct eigenvalues remains open** (lower bound 2, no general upper bound known); finite-group result covers A_5, PSL(2,7), 3.A_6 only — other finite subgroups open; the index-5 witness rests on a computer-checked box, not a closed formula.

---

## Ping-pong hooks for our x86 + RTX 3080 / Lean 4.37.1 expedition

1. **kernels#64 `hardware/serial.cu` is written for exactly our GPU (sm_86)** — compile with `nvcc -ftz=false -fmad=false -prec-div=true --gpu-architecture sm_86` and replay the 245,936-word M1 Max witness (`data/k2_m1max_fp32_witness.json`) bit-for-bit on the RTX 3080. Direct cross-platform strike; can extend to sm_120a and to AMX/NEON gaps the authors left open.
2. **All five bundles are Lean 4.36.0 Init-only** — we run Lean 4.37.1: replay `CheckSignatures.lean`/`VerifyAxioms.lean` audits and nanoda-style declaration checks under our toolchain, then extend into the authors' stated open problems: interp#39 (k ≥ 5 shared ray bound below 3B/2), holosphere#36 (nonswap W with three distinct eigenvalues), weft#565 (Conjecture D), math0#378 (non-cyclic non-elementary-abelian excluded-set lists).
3. **math0#378 Thm 3's 42/72-element transitive regular matroids** are pure Python rebuilds — cheap to re-verify on x86 and to attack with our exact-rational Lean 4.37.1 stack (contrast with Foundation-0/exact-obstructions work).
4. **weft#565 corridor law `min(b, h)`** gives a concrete edit-safety checking order for weight-space edits — directly usable to bound verification cost of edit families on our 8 GiB VRAM RTX 3080 hosts; the six certified hosts in `data/d1_certified_hosts.json` are ready-made test fixtures.
5. **kernels#64 communication bound `ceil(n·log2|A|)` bits** and the 611/2,749 free-alphabet counts connect to our quantization/lattice work; the M1 Max Metal `simdgroup` bit-parity witness complements our CUDA zero-spill kernel program (unified-memory/Metal strength on their side vs our sm_86 PTX/SASS strength).
