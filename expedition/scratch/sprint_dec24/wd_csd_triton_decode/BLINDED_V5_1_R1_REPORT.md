SHA256SUMS: all 6 files OK. Now reading all files for the static/hygiene and mathematical audit.

Now reading the test, verify, and bench files.

Now reading the bench file and markdown findings.

All files read. Now running the static & hygiene greps in parallel.

Static greps 1-4 clean so far (zero bare asserts; no `tl.dot`/`input_precision` in engine; no absolute host paths). Checking the two `except BaseException` blocks and remaining hygiene patterns.

Static audit is largely clean. Now the mathematical review is done (details in final report); time for live CPU verification. First the two light checks (exact-Q oracle + bench dry-run), then the heavy test phases sequentially.

Oracle (5/5 suites, 8/8 CE, 16/16 faults, `PAYLOAD_SHA256=b413d400...` matching the findings receipt) and dry-run both pass. Now the main CPU test under `-I -B` (this compiles 59 sm_86 cubins offline and runs the interpreter phase — heavy, run alone).

`-I -B` run passes with `PAYLOAD_SHA256=8c22ad04...` matching the findings receipt. Now running the `-I -O -B` variant with full output captured so I can extract the exact Phase A compile numbers.

`-I -O -B` passes, EXIT=0, identical payload SHA, and Phase A numbers confirmed directly: 59/59 variants, 0 spills, 0 `ld.global.b8`, gather ≤96 regs. Now the `-I -B -W error` variant.

All three invocations pass bit-exactly. Extracting the per-kernel breakdown and fuzzer results from the captured log.

All three runs are bit-exact and Phase A/B details are captured. Final step: re-verify snapshot integrity to confirm the audit itself mutated nothing (no `.pyc`, no stray files).

**VERDICT: PASS**

## 1. Integrity & Manifest
`sha256sum -c SHA256SUMS`: **6/6 OK, 0 mismatches** (re-verified after all runs — snapshot still pristine: read-only dir, no `__pycache__`/`.pyc`/stray files created; compile phase used an external `TemporaryDirectory` cache).

## 2. Static & Hygiene Audit (all 4 `.py` files)
- **Bare asserts: 0** (grep + enforced AST gate `test_wd_csd_v5_1_cpu.py:781-782`, passed).
- **Silent except/pass: 0.** Only two `except BaseException` blocks, both cleanup-then-`raise`: `bench_wd_csd_v5_1_gpu.py:139-141` (NVML shutdown) and `bench_wd_csd_v5_1_gpu.py:516-521` (tmp-file unlink; original exception always re-raised).
- **NaN/Inf masking: 0.** NaN is used strictly as *fail-visible* poison (`wd_csd_v5_1_triton.py:157, 295-298, 394, 1198-1200`); every `tl.where(x==x, x, sentinel)` sanitization is paired with a poison flag that re-injects NaN at output; `_outward_f32/_outward_bf16` round strictly outward (`wd_csd_v5_1_triton.py:692-704`).
- **`tl.dot`/`input_precision="ieee"`/`ld.global.b8`: 0** in the engine (AST token gate + PTX gate; 0 `ld.global.b8` across all 59 cubins).
- **Fail-closed validation confirmed**: `_require`/`require` raise everywhere; `_check`→`torch._assert_async` on CUDA (`wd_csd_v5_1_triton.py:441-445`); NVML `checked()` rc==0 (`bench:127-129`); CUDA Graph capture pre-validated (`wd:1470-1474`) with replay-time version guard (`wd:1391-1392`).

## 3. Mathematical & Kernel Audit
- **Exact-Q oracle**: exact `Fraction` IEEE-754 single-rounding binary32/BF16/FP64 (no double rounding — F9 witness); 3-term theorem requires `actual ≤ tight ≤ global` (`verify_v5_1_exact_bound.py:243-244`) → **zero underestimation by construction**, empirically 256 exact-Q instances, max ratio 0.6039. Engine `certify_output_bound` (`wd:1163-1196`) term decomposition matches the oracle global bound incl. INT8-K (`tv_k`) + Higham dot (`tv_dot`) + INT4-V (`v_delta_cluster`, outward-rounded FP64 `wd:716-776`, MAC-sealed) + full-BC FP32 accum (`l_accum = bc+2·s_tile+n_splits+8`, `eta_sub_out`).
- **Mode A/B anchors**: CE1–CE8 exact witnesses (CE6 slack 1.718e+10, CE7 BF16 round-up 3.086e-03 slack, CE8a FTZ, CE8b partial-mask fallback); `mean_valid` kernel condition (`wd:144`) ≡ oracle `live_count == m_c` incl. `length==N` tail-cluster case (Mu divided by real token count, `wd:971-976`).
- **Split depth**: `s_tile = c_tile` proven exhaustively over all achievable `count` values (suite4, 384 configs) — matches kernel `per = cdiv(safe_c, n_splits)` incl. MAX_SPLITS-capped empty splits (handled: z=0 → weight 0 in reduce).
- **Kernel indexing**: screen `row0 = kv*G` ⇔ `b*h + head*G + g`; gather `batch=row//H, head=(row%H)//G, kv=row//G` all verified correct for G∈[1,16]; compact cumsum compaction in-bounds (`total ≤ C`); all loads/stores masked with correct `other=`; online softmax `-inf`-guarded (no NaN path); `enable_fp_fusion=False` on all 4 kernels; MUFU sqrt/exp approximations absorbed by `pad = 16·D·2⁻²⁴·(1+mag)` / `δ_s_exp=(s_tile+3)·2⁻¹⁹` with ~2¹⁰ margin.
- **CUDA Graph safety**: 4-launch pipeline, zero alloc/sync/host-scalar reads inside capture; workspace disjointness + read-only alias rejection (`wd:1234-1285`); pinned addresses guarded by `_fast_version_check`.
- **Bench fairness**: `sdpa_kernel([SDPBackend.FLASH_ATTENTION])` only (`bench:566` — no silent fallback), identical q/k/v and binary32-exact `scale` for baseline vs sparse; NVML v2 ABI `40|(2<<24)` structurally verified (`test:833`); fail-closed 100 Hz energy (0 failed reads, ≥95 Hz, ≥0.95 hit rate, ≥1.9 s window, `nvml_counter` preferred); post-exit <50 MiB VRAM gate before symlink-safe atomic publish (`bench:777-790`).

## 4. Live CPU Verification (`-I`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
| Run | Result |
|---|---|
| `test_wd_csd_v5_1_cpu.py -I -B` | **PASS**, `PAYLOAD_SHA256=8c22ad04…201975` |
| `-I -O -B` | **EXIT=0**, identical SHA (bit-exact) |
| `-I -B -W error` | **EXIT=0**, identical SHA (3× bit-exact, zero warnings) |
| `verify_v5_1_exact_bound.py -I -B` | **PASS** 5/5 suites, 8/8 CE, 16/16 planted faults, `PAYLOAD_SHA256=b413d400…9a2d25` |
| `bench_wd_csd_v5_1_gpu.py --dry-run -I -B` | **PASS** (FLASH_ATTENTION_ONLY, NVML v2, Dory snapshot found) |

Both payload SHAs match the `V5_1_FINDINGS.md` receipts exactly.

**Cubin counts (Phase A, Triton offline sm_86):** **59/59** variants (17 screen + 8 compact + 30 gather + 4 reduce), all PTX `.target sm_86`: **0 spills**, **0 `ld.global.b8`**, **0 `__assertfail`/`trap`/`wmma`/`tf32`/bf16-arith**; gather max 96 regs, min 2× `ld.global.v4.b32` per variant, smem ≤1024 B (BC=32)/≤2048 B (BC=64), `ld.shared` ≤18, inner-loop `ld.shared` ≤10, 0 inner-loop Q/Mu loads, exactly 1 V load in MODE=3; screen 111 r / compact 40 r / reduce 40 r.
**Phase B:** CE1–CE8 × Mode A/B (24 entries) **0 violations**; N=257 × 4 modes × 2 anchors **0 violations** (min_slack ≥ 0.010551, max_mass 0.0); G=3 (auto chunk_c=8), G=8/BC=64, unaligned-Q parity, binary32 scale parity — all **0 violations**; tamper/MAC/alias/boundary/AST/guard fuzzer **PASS**; `bind_decode` parity bit-exact.

## Findings
**BLOCKER: none.**

**MINOR:**
1. `bench_wd_csd_v5_1_gpu.py:9-13` — docstring live-example references the authoring host's layout (`$HOME/.venvs/aletheia-gpu/...`, `scratch/sprint_dec24/wd_csd_triton_decode/v5_1_gqa_union/...`). Documentation-only; no absolute host path occurs in executable code (grep `/home/`, `/root/`, `expanduser` = 0 matches) and results paths are confinement-checked (`bench:65-77`). Cosmetic provenance nit.
2. `bench_wd_csd_v5_1_gpu.py:518-520` — `except OSError: pass` guards only the best-effort temp-file unlink during exception unwinding; the original exception is always re-raised (line 521). Not a silent-failure path; informational.
3. Design observation (verified safe, no action needed): `_wd_csd_compact_v5_1_kernel` (`wd_csd_v5_1_triton.py:180`) relies on Triton `tl.max(..., return_indices=True)` left tie-break to keep `best_s = 0` in-bounds when all partial anchors are `-inf` (reachable only for length-0 rows, where `PartPivot` defaults to 0). This reliance is covered by documented Triton semantics and exercised by the passing length-0/poisoned-row fuzzer cases (`test_wd_csd_v5_1_cpu.py:737-744`) and CE8.

The suite is fit for the guarded live sm_86 GPU run.
