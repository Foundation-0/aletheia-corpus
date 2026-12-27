I'll begin the read-only audit of the WD-CSD v6 snapshot. First, let me inspect the directory and verify integrity.

Manifest hash matches the expected value exactly. Now verifying all 5 files against the manifest:

**Integrity: 5/5 OK** and manifest hash matches verbatim. Now inspecting the main kernel file:

I've completed a detailed read of the 936-line kernel. Now let me read the verification, test, bench, and findings files:

Now the CPU test suite and the GPU bench harness:

The test harness is comprehensive. Now the GPU bench script (read-only inspection; I will only run its `--dry-run` CPU path later):

All five files are read. Now let me run the static checks: bare asserts, silent fallbacks, environment availability, and the v5.1 companion module:

Zero bare asserts (the single grep hit is a string literal in a `require` message), and all `except` blocks are intentional fail-closed/test-rejection patterns (cleanup + re-raise, or expected-exception catches that `require` the rejection). However, I notice the parent dir only contains `r1` — the bench/test reference a sibling `v5_1_gqa_union` module. Let me investigate the environment dependencies and Triton's argmax tie-break semantics:

Key findings: Triton 3.9 has explicit `return_indices_tie_break_left=True` default (left/lowest index on ties — I'll verify), the Dory snapshot is cached locally, and the v5.1 companion module exists in the original dev tree. Let me check whether the original tree matches the snapshot hashes exactly:

The dev tree files are byte-identical to the snapshot (5/5 `cmp` identical, and the snapshot manifest verifies against the dev tree too) — so running the CPU suite in the dev tree (where the `v5_1_gqa_union` sibling lives) executes exactly the audited bytes. Let me confirm the Triton tie-break implementation, then launch the required CPU-only runs:

`tl.max` ties break left (lowest index) — the all-`-inf` argmax always returns split index 0, so the `PartPivot`/`PartMidPivot` reads stay in-bounds. Now launching all four required CPU-only verification runs (isolated mode, no bytecode, no GPU):

The dry-run completed instantly (RC=0). Let me examine its output while the three long runs proceed:

Dry-run output is clean and self-consistent. While the three heavy runs execute, let me compute the dry-run receipt digest and prepare an adversarial deep-probe (pure CPU, interpreter mode) that extends the zero-violation verification to edge cases the shipped tests don't cover — orthogonal-query/tight-huge-center clusters (the classic ball-box soundness trap), extreme magnitudes, tiny denormal-adjacent scales, the simplex CE through the real kernel, and `N % BC != 0` / length-0 tails:

All three heavy runs completed with RC=0, and the dry-run stdout digest reproduces the receipt `4f948cb8fb81` exactly. Now let me verify the receipt digests and inspect the results:

All four R4 receipts reproduce **bit-exactly** (`4f948cb8fb81`, `bb2b2123da6f`/`b064e2ea1d71`, `3ebda918f3b1`/`2e6326ca76de`, `d855445043ce`/`55a1fbadc7fc`). Now the compile-gate details and interpret results:

18/18 cubins verified: **0 spills, 0 `ld.global.b8`** everywhere, regs within bounds (screen 96–125 ≤ 128, compact 26–56 ≤ 96, gather 96, reduce 40), gather smem 512 B (1024 B for M0), LDG.E.128 vectorization present on all K-loading kernels. Interpret: 8/8 suites, 0 violations. Let me confirm the head-to-head number and run my adversarial probe:

The head-to-head witness reproduces (v5.1=64 vs v6=8 active clusters), and my adversarial probe passed with **0 violations on all 10 edge cases** (orthogonal/huge-center, simplex CE Mode A+B, 1e13 magnitudes, 1e-29 scales, N=33 tails with lengths 33/32/31/17/1/0 — including the length-0 row, finite and crash-free). Now the R4 `-O` parity run and the verifier's regime numbers:

All verifier regime/roofline numbers reproduce the findings exactly (isotropic ModeB v6 kept 3.52%, anisotropic v5.1 99.87% / BOXED 5.34% / v6 4.04%, predictions 164.9/139.2/125.8/75.3 µs, L2 accounting +0.37 µs vs v5.1, BOXED overflow +23.72 µs). While the `-I -O -B` parity run finishes, let me do the final integrity re-check of the snapshot (confirming nothing was modified during the audit) and confirm no stray artifacts were left behind:

The `-I -O -B` parity run reproduces identical digests (`bb2b2123da6f` / payload `b064e2ea1d71…`), and the post-audit integrity re-check confirms the snapshot is untouched (5/5 OK, read-only permissions, no stray artifacts). The audit is complete.

---

# WD-CSD v6 Blinded Technical Audit — R1 Snapshot

## 1. Integrity — PASS

- `sha256sum -c SHA256SUMS` → **5/5 OK** (`V6_FINDINGS.md`, `bench_wd_csd_v6_gpu.py`, `test_wd_csd_v6_cpu.py`, `verify_v6_exact_and_overhead.py`, `wd_csd_v6_triton.py`)
- `sha256sum SHA256SUMS` → **`46895077b210d4664b0fc0f7dab0d88b741b297b102a5d7d3a8e160326ace245`** — exact match, verbatim as required
- Post-audit re-verification: still 5/5 OK; snapshot dir is read-only (`dr-xr-xr-x`/`-r--r--r--`); zero `__pycache__`/`.pyc` residue. Read-only constraint respected throughout (all probe/cache writes confined to `/tmp/opencode`).

## 2. `wd_csd_v6_triton.py` — mathematical soundness — PASS

**Interleaved u16 `BMinMax` + `BScale` + `RMid` hybrid bound (`min(||q||·RMid, |q|·h_c)`):**
- The `(u16 & 255) ^ 128) − 128` / `(u16 >> 8) ^ 128) − 128` decode is an exact two's-complement reinterpretation (bijective on [0,255]→[−128,127]); build packs `bmin | (bmax << 8)` with both clamped to **±127** (no −128 aliasing). `m_int = 0.5(bmin+bmax)` and `h_int = 0.5·max(bmax−bmin, 0)` are exact in fp32 (integers ≤ 254) — matching the verifier's fault trap 9 (bmin/bmax swap ⇒ negative h caught).
- `BScale`: fp32 ceiling scale with up to 4 `nextafter` bumps **plus** build-time `_require` enclosure checks in the same fp32 arithmetic (`RN(bmin·bs) ≤ xmin`, `RN(bmax·bs) ≥ xmax`) — enclosure is certified or build **fails closed** (no silent underestimation path).
- `RMid`: computed in FP64 around the exact FP64 midpoint `0.5(bmin+bmax)·bs` (products exact in fp64 at these magnitude ratios), inflated by `(1+1e-6)` and rounded **up** via `nextafter` — a certified over-estimate. Ball and box share the same center, so the `min` of the two valid bounds is valid.
- Full error-budget audit of the kernel's fp32 execution vs the FP64 truth: screen factored-sum errors (~2D·2⁻²⁴·abs_dot), width errors (~4D·2⁻²⁴·width), ball norm under-estimation (≤(D+2)·2⁻²⁴, partly absorbed by the 1e-6 RMid inflation; the `+1e-34` sqrt guard makes denormal FTZ **inflate** the norm — safe direction; MUFU sqrt ~1 ulp absorbed by headroom), gather-side sum errors (≤2(D+3)·2⁻²⁴·G_t with G_t ≤ min-branch magnitude via Cauchy–Schwarz), origin half-ulp shift (aligned, ≤2⁻²⁴·abs_dot), and the [L,U]-vs-modeled-box half-ulp discrepancy (zero on the ball branch). Total ≲ 4·D·2⁻²⁴·(abs_dot + 2·width) against `pad = 16·D·eps·(1+abs_dot+width) = 32·D·2⁻²⁴·(1+abs_dot+width)` — **≥8× headroom on every term**. The 2⁵⁰ input limits keep sum-of-squares ≤ 2¹⁰⁷ (no fp32 overflow); oversized/non-finite inputs poison fail-closed to NaN output.

**ExactPivot (Mode B anchor):**
- Evaluates only the `argmax_c(mid_c)` cluster's BC real keys with per-token pad `16·D·eps·(1+adots_t)`; sound by the subset tautology — the maximizing live token's own score ≤ global true max (the verifier proves this exactly: raw mid 15.0 > true max 10.0 is unsafe; ExactPivot anchor **9.999937 ≤ 10.0** is safe). Pivot cluster is provably kept (`hi_{c*} ≥ piv_best ≥ tau`); upgrade gated on `is_pois` (fail-closed).
- `N % BC != 0` tails: pad-tokens excluded via `tok < lg` masking in both compact and gather (masked loads, never OOB — K stores are truncated to n); box/ball built on repeat-last padding = conservative superset. Verified empirically at N=257 (shipped test) and N=33 with lengths 33/32/31/17/1/0 (my probe).
- Simplex edge cases: verifier faults 2/3 + my probe through the real kernel in **both** Mode A (lo_min anchor) and Mode B — anchors never exceed the true max.

**Zero-violation guarantees (Mode A & B; BF16 + INT8-K/INT4-V):** 256/256 exact-Q `Fraction` trials (0 violations); 4 regimes × ModeA/ModeB × 3 schemes incl. real cached Dory L5 (0 violations); 8/8 interpret suites (0 violations, `max_pruned_mass ≤ 2.3e-9`, `max_out_err 1.16e-7..1.06e-6`); plus my 10/10 adversarial probe below.

**`StageGraphsV6` / `CUDAGraphV6` / `BoundV6Decode`:** no silent aliasing (fixed pre-allocated output buffer is documented; bench clones before all `torch.equal` comparisons); no stale workspace pointers (bind-time workspace shape validation, per-arm re-bind/re-capture, per-stage capture after a full populate run, deterministic replays on coherent state); **version-tracked MAC** = keyed-BLAKE2b over shapes + `data_ptr` + `_version` of all six index tensors with a per-process `os.urandom(32)` secret, re-verified at every bind — in-place tamper rejection verified live (test case 6); no eager-vs-graph timing conflation — `stage_graph_us`, `eager_inclusive_us`, `eager_median_us`, and `end_to_end_graph_us` are all separately labeled (the #8685 fix).

**Hygiene:** **0 bare `assert`s** (grep across all 5 files; the sole hit is the `"__assertfail"` string literal inside a `require`), **0 silent fallbacks** (every `except` is cleanup+re-raise or an expected-rejection that `require`s the rejection), **0 register spills**, **0 `ld.global.b8`** across all 18 offline sm_86 cubins (ptxas −v, `compiled.module is None`, no trap/wmma/tf32/bf16-arith, 0 inner-loop sqrt; regs: screen 96–125 ≤128, compact 26–56 ≤96, gather 96, reduce 40 ≤48; smem: gather 512 B (M1–M3) / 1024 B (M0), screen 512 B; LDG.E.128 present on all K-loading kernels).

## 3. Bench / verifier / test harness — PASS

- **Fair head-to-head:** identical q/k/v per suite; identical fp32-rounded scale, margin, cluster size, auto-chunk_c, and max_splits for v5.1 and v6; Dense BF16 Flash pinned to `FLASH_ATTENTION`-only SDP with `enable_gqa`; all arms timed via CUDA events over back-to-back batches (launch overhead hidden) with per-arm FP64 audits and CUDA-graph bit-exact parity checks.
- **Head-chunked FP64 zero-violation audit:** strict `min_slack ≥ 0.0` (no tolerance), pruned-mass budget `N·e^−margin` with zero slack, kept-vs-stored and stored-vs-orig triangle bounds (K/V quantization error terms), memory-safe per-kv-head chunking.
- **Symlink-safe atomic output:** relative-only, `..`-rejected, symlink-refusing path resolution + `mkstemp`+`fsync`+`os.replace`; all three hostile paths rejected in the live test.
- **NVML energy:** `nvmlDeviceGetMemoryInfo_v2`, 100 Hz deadline-anchored sampler enforcing ≥95 Hz, ≥95% hit rate, 0 failed reads, ≥1.9 s window, energy-counter preferred with fail-closed integrated-power fallback.
- **`EXIT_VRAM_MIB < 50`:** pre-check `< 50 MiB`, child requires `memory_allocated()==0` at teardown, parent polls post-exit NVML (10 s deadline) and requires strictly `< 50 MiB`; exclusive guard launch verified via inherited FLOCK and `/proc` cmdline checks.

## 4. CPU-only isolated runs (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" … -I -B`) — ALL PASS, receipts bit-exact

| Run | RC | Result | stdout sha12 / payload | Receipt match |
|---|---|---|---|---|
| `verify_v6_exact_and_overhead.py` | 0 | 256/256 exact-Q, 10/10 traps, 0 violations all regimes (incl. real Dory L5) | `bb2b2123da6f` / `b064e2ea1d71` | ✅ exact |
| `test_wd_csd_v6_cpu.py --phase compile` | 0 | 18/18 cubins, 0 spills, 0 b8 | `3ebda918f3b1` / `2e6326ca76de` | ✅ exact |
| `test_wd_csd_v6_cpu.py --phase interpret` | 0 | 8/8 suites 0 violations; poison isolation, MAC tamper, symlink confinement PASS; h2h aniso v5.1=64 vs **v6=8** active clusters | `d855445043ce` / `55a1fbadc7fc` | ✅ exact |
| `bench_wd_csd_v6_gpu.py --dry-run` | 0 | 6 regimes × 9 arms, all metadata consistent | `4f948cb8fb81` | ✅ exact |
| Verifier under `-I -O -B` (R4 parity) | 0 | identical output | `bb2b2123da6f` / `b064e2ea1d71` | ✅ parity |

The sibling-dependent runs (bench dry-run, interpret case 7 needing `../v5_1_gqa_union/wd_csd_v5_1_triton.py`) were executed in the dev tree after `cmp` confirmed **all 5 files byte-identical** to the snapshot; the verifier ran directly in the snapshot directory.

**Blinded adversarial extension (my probe, interpreter mode, snapshot code):** 10/10 cases, **0 violations** — orthogonal-q/tight-huge-center (ball/box cross-over trap, both BF16 and INT8-K/INT4-V), simplex CE through the real kernel (EP0+EP1), 1e13 magnitudes near the 2⁵⁰ envelope, 1e-29 denormal-adjacent scales (INT8-K/INT4-V and INT8-cluster), and N=33 tail with masked lengths 33/32/31/17/1/0 including a length-0 row (finite output, no crash/OOB).

## 5. Findings

**Blocking: none.**

Non-blocking observations:
1. **N1 (robustness):** `bind_v6_decode` doesn't validate `lengths.numel() == B·H_q`; a wrong-shaped `lengths` tensor would read OOB. All shipped callers pass correct shapes.
2. **N2 (robustness):** `n = 0` (empty cache) yields `C = 0` and an unmasked `KS + kv*C + mpiv` load on a zero-element tensor in compact's ExactPivot. Unreachable in the tested/benched envelope (N ≥ 17 tests, 2048–131072 bench); an explicit `n ≥ 1` guard would close it.
3. **N3 (semantics/documentation):** length-0 rows output 0.0 (softmax-over-empty convention) rather than NaN; safe and finite, verified. The all-`(−inf)` split-argmax relies on Triton's default `tl.max(..., return_indices=True)` **tie-break-left** semantics — verified in the installed Triton 3.9.0 source (`_argmax_combine_tie_break_left`), so `best_s/best_ms = 0` always stays in-bounds.
4. **N4 (inherent to ε-bound schemes):** near the 2⁵⁰ poison envelope, the relative pad (~1.2e-4·(1+abs_dot)) can exceed margin=20, degrading to keep-everything (conservative, soundness preserved — my P3 probe confirms 0 violations with kept_frac=1.0). Realistic regimes (scores O(10–100)) have pads ≪ margin.
5. **N5 (packaging):** the snapshot is not self-contained for `bench --dry-run`/interpret case 7 (references sibling `v5_1_gqa_union`, not in SHA256SUMS); resolved for this audit via the byte-identical dev-tree copies. Cosmetic: dead `bpt` assignment in the bench's v5.1 loop.

---

**VERDICT: PASS**

**Breakdown of verified checks:** (1) integrity 5/5 OK + manifest hash `46895077b210d4664b0fc0f7dab0d88b741b297b102a5d7d3a8e160326ace245` exact; (2) hybrid ball-box bound, u16 interleave roundtrip, BScale/RMid certified enclosures, ExactPivot subset-tautology soundness, N%BC≠0 tails, and simplex CE all mathematically verified with ≥8× pad headroom and 0 violations across every mode/quantization in exact-Q, FP32-model, interpret-FP64, and adversarial-probe layers; (3) graphs/MAC/aliasing/timing clean; (4) 0 bare asserts, 0 silent fallbacks, 0 spills, 0 `ld.global.b8` across 18/18 sm_86 cubins; (5) fair head-to-head harness with strict FP64 auditing, symlink-safe atomic outputs, NVML 100 Hz energy, and `EXIT_VRAM_MIB < 50` enforcement; (6) all four CPU-only isolated runs pass with **bit-exact R4 receipt parity** (`4f948cb8fb81`, `bb2b2123da6f`/`b064e2ea1d71`, `3ebda918f3b1`/`2e6326ca76de`, `d855445043ce`/`55a1fbadc7fc`, plus `-I -O -B` parity). **Blocking findings: none.** Non-blocking: N1–N5 above (input-validation robustness nits, tie-break-dependence note, extreme-magnitude conservatism, snapshot packaging).
