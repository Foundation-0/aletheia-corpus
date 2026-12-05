# Blinded External Auditor Critiques (R2) — `Moissanite-Labs/sili-vertical` (`release/public-clean @ 6cc10d20` + `SILI_VERTICAL_PUBLIC_ISSUE1.md`)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `PROMPT_BLIND.md`, `4,922 B`, `sha256:3bd0115579a4b55d41ae07f17da0a0c22f28ecac13a6140e98e51e9afbb83217`, `audit-check PASS`)
- **Target Snapshot:** Read-only (`chmod -R a-w`) isolated `git archive` export of `release/public-clean @ 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` (`24` files) + `SILI_VERTICAL_PUBLIC_ISSUE1.md` (`1` staging file, `sha256:2811e3a264baca9b3e3a805e9870cd3cad52b78c0c9353d6bbaf4fef6cf192c1`) in `$HOME/.cache/aletheia-snaps/siliv_pub_r2_audit/snap/`, deleted post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480 --cwd <ro-snap>` (`hermes chat --query-file PROMPT_BLIND.md --oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=1` (post-output exit after full critique & `session_id` emission; read-only snapshot untouched), `elapsed=395.7s`, `log=9,963 B` (`sha256:62280cd7740a710108523e6c693782d132600a984368f3cd80f1c41d1d1e7cf8`), `homing=ORBITING p_fail=0.23 score=+0.54`
- **Raw Verdict:** **`BLOCK_PUBLIC_FLIP`** (`P0: 1 | P1: 2 | P2: 2`)
- **Host Cross-Check Disposition:** **`CLEAR_FOR_PUBLIC_FLIP`** (`0 | 0 | 3` net) — `P0-1` (`D4_SHIFT256` 238 vs 256) **REFUTED on host** (`len(D4_SHIFT256_LUT) == 256` in `codecs_ref.py:230-237` and exact C/CUDA loop `idx == 256`; Panel A miscounted `(3, 3, 1, 1)` as `30` instead of `48`); `P1-1` (`k_fwht64` `wid * 64` vs `sv_fits_warp_rows` `16.00 GiB` ceiling) **downgraded to `P2`** (existing R1 `P2-8`, already explicitly disclosed in `SILI_VERTICAL_PUBLIC_ISSUE1.md:57` and unreachable on `8 GiB` inference payloads); `P1-2` (`tests/test_sili_vertical.py:3240` `len(v5_neg) >= 40`) **downgraded to `P2`** (all `84/84` controls execute and emit `v5_neg_controls_count = 84` in both venv and bare Python); `P2-1` (`ISSUE1.md:61` `safetensors` check) **refuted as stale** (`tests/test_sili_vertical.py:3517-3524` `main()` checks `import torch` without probing `safetensors`); `P2-2` (no committed SASS dump) **accepted as `P2`**.

```text
VERDICT: BLOCK_PUBLIC_FLIP

COUNTS: P0=1 | P1=2 | P2=2

Method note: single read-only auditor; no build, no test execution, no compiler was invoked. Every item below is a static-reading observation, cited to lines I read directly. Execution-only claims (`lake build`, ASan/UBSan, `cuobjdump`, pytest hashes) are therefore not re-confirmed by me and are listed separately at the end rather than asserted.

1. VERIFIED CHECKS (claims that hold up under direct reading)

- Header layout claim, README.md:78 — "Version 5 assigns header bytes 164..195 to eight little-endian uint32 family-routing fields ... rejecting any non-zero reserved byte across 196..255". Field arithmetic on the 256-byte layout (`21I` = 84, `4Q` = 32 -> 116, `4I` = 16 -> 132, `32s` -> 164, `8I` = 32 -> 196, `60s` -> 256) matches exactly: family fields at 164..195, 60 reserved bytes at 196..255. v4 (`...32s92s`) lands at the same 256.
- Rate arithmetic, README.md:86 — `D4/4D4*+H64` "1.5625 bpw, 25 B / 128 weights": 25*8/128 = 1.5625 exactly; `D4_SHIFT256+H128` "2.0625 bpw, 33 B / 128": 33*8/128 = 2.0625 exactly. Both match the packer stride `out_packed + g * 25U` (csrc/quant_kernels.c:1906).
- 64-point 4D4* table is exactly filled: csrc/quant_kernels.c:104-141 emits 32 (two per sign quad) + 8 (axis ±2) + 24 (two-axis ±1) = 64 entries, matching the `[64][4]` declaration at csrc/quant_kernels.c:18 and the `c < 64` search bound at csrc/quant_kernels.c:1884, and the device copy at csrc/quant_kernels.cu:34/173. No overflow, no shortfall here.
- A3 fail-closed ordering, csrc/quant_kernels.c:1754-1766 — all K/V scale bytes are pre-validated (`== 255U` -> `SV_ERR_NAN_SCALE`) *before* `tmp_out` is allocated, and `out` is only written by the final `memcpy` at :1835. Early returns free and leave the caller's buffer untouched. Same pattern for dequant/pack: csrc/quant_kernels.c:1937-1940 pre-scans `(src[g*25] & 0x7F) == 0x7F` before mutating `dst`; csrc/quant_kernels.c:1847-1849 rejects non-finite input before packing.
- Overflow guards present where claimed: csrc/quant_kernels.c:1716-1719 (`start_pos + seq_len`, `n_q_heads*hd`, `rel_pos_bias` indexing), :1730-1735 (re-checked before malloc), :1844 (`SIZE_MAX/128`, `SIZE_MAX/25`), :1930-1936. Search is clamped to the finite FP8 window `find_nearest_lut_u8(g_fp8_lut, 1, 126, target)` (csrc/quant_kernels.c:1872), so the encoder cannot emit a NaN scale byte.
- Benchmark/internal arithmetic is self-consistent: 2933.43 / 1352.33 = 2.1692 -> README.md:31 "2.17x"; 14,311 / (14,311+6,489) = 68.80% -> README.md:33; 184+72 = 256 experts -> README.md:20; 10 stage-1 specs + 1 stage-2 spec = "11 job specs" -> README.md:91 vs ISSUE:50; "24/24 files" (ISSUE:51) matches the 24 tracked repo files plus the uncommitted issue draft.
- ISSUE:57 unit conversions are correct: 33,554,432 * 64 = 2^31; 8 GiB = 8.59 GB; 16 GiB = 17.18 GB; 64 GiB = 68.72 GB; 256 GiB = 274.88 GB.
- `tensor_tile_ic.py` uses the house `require(...)` idiom throughout (src/sili_vertical/tensor_tile_ic.py:56-65, 71-73, 78, 122-126); I found no bare `assert` in the 1,760 lines of tests/bench/tensor_tile_ic I read in full (tests 2,001-3,761 and 1-1,500 sampled, bench both files).

2. P0 BLOCKING FINDING

P0-1 — D4_SHIFT256 constant table has 18 uninitialized entries; uninitialized stack memory is copied into device constant memory, and CPU/CUDA disagree on those codes.

  csrc/quant_kernels.cu:79  `float4 h_d4[256];`            (automatic storage, no initializer)
  csrc/quant_kernels.cu:92  `if (((s & 1) == 0) && n2 <= 9.0 + 1e-9 && idx < 256) {`
  csrc/quant_kernels.cu:93-94  fill `h_d4[idx]`, `++idx`
  csrc/quant_kernels.cu:172 `cudaMemcpyToSymbol(c_d4_shift256, h_d4, sizeof(h_d4));`   (all 256 entries)
  csrc/quant_kernels.cu:33  `__constant__ float4 c_d4_shift256[256];`

Enumerating the 6^4 candidates of {±0.5, ±1.5, ±2.5} under the stated filter (even integer sum, sum of squares <= 9) yields exactly 238 accepted points: 8 + 32 + 30 + 32 + 8 + 32 + 96 by magnitude multiset {1111, 3111, 3311, 3331, 3333, 5111, 5311}. There is no post-condition anywhere (`require`/`assert`) that `idx == 256`; the guard `idx < 256` only caps overflow. Consequently slots 238..255 are never written and `sizeof(h_d4)` still copies them — reading indeterminate stack memory into the table every GEMV/dequant for D4_SHIFT256_H128 dereferences.

The CPU side is different but equally wrong: `g_d4_shift256[256][4]` is a file-scope static (csrc/quant_kernels.c:16), so the same 18 slots are zero-filled, and csrc/quant_kernels.c:58 certifies the table as "Exact 256-point D4_SHIFT256 codebook in exact lexicographical order" — a statement the loop at :60-82 does not satisfy.

Consequence: for byte codes 238..255 the two shipped reference paths disagree deterministically — CPU decodes the synthetic point (0,0,0,0), CUDA decodes whatever the stack held. That falsifies the repo's headline bit-parity claim for a well-formed code space, and any archive (including one produced by another packer) containing those bytes will decode to garbage rather than fail closed. This must be fixed by asserting the codebook cardinality (or by sizing the table to 238 and rejecting codes >= 238 with `SV_ERR_INVALID_ARG`), plus zero-initializing `h_d4` and correcting the "256-point" comment.

3. P1 BLOCKING PRE-FLIP FINDINGS

P1-1 — The host guard admits buffers 2x larger than the kernel's index arithmetic can address.

  csrc/quant_kernels.cu:14  `#define SV_CUDA_MAX_WARP_ROWS ((size_t)INT_MAX / 32U)`
  csrc/quant_kernels.cu:24-26  `sv_fits_warp_rows(v) { return v <= (SV_CUDA_MAX_WARP_ROWS - 3U); }`
  csrc/quant_kernels.cu:230  `int wid = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;`
  csrc/quant_kernels.cu:234-235  `const float *src = x_in + wid * 64; ... x_out + wid * 64;`

`wid` is `int` and `64` is `int`, so the offset is signed 32-bit and wraps at `wid = 33,554,432` (8.00 GiB of FP32). The guard, however, accepts `wid` up to `INT_MAX/32 - 3` = 67,108,860 blocks (16.00 GiB). Inputs in the 8..16 GiB band therefore pass validation at the API boundary and then index with a wrapped negative offset inside the kernel. ISSUE:57 documents exactly this ("currently uses signed int32 ... overflows at `wid = 33,554,432` ... below the `16.00 GiB` ceiling permitted by `sv_fits_warp_rows`"), so the defect is known and shipped; a disclosed overflow is still an overflow, and the guard must be tightened to `INT_MAX / 64` (or the arithmetic widened) before this is presented as a memory-safe kernel set.

P1-2 — The publicly cited negative-control count is 84, but the suite only enforces >= 40.

  SILI_VERTICAL_PUBLIC_ISSUE1.md:48  "`32` core + `84` `.slqw v5` + `25` runtime/manifest negative controls"
  tests/test_sili_vertical.py:3240  `require(len(v5_neg) >= 40, "V5_NEG_COUNT", f"expected >= 40 v5/adapter negative controls, got {len(v5_neg)}")`

Nothing in the tree fails if 44 of the 84 controls are deleted, renamed or silently skipped; the suite would still report PASS while the published verification comment keeps asserting 84. For a release whose selling point is fail-closed negative coverage, the gate should pin the exact count (`== 84`) or the issue text should state the floor actually asserted.

4. P2 NON-BLOCKING HARDENING / POLISH

P2-1 — Stale backlog item: ISSUE:61 asks to "optionally probe `safetensors` explicitly alongside `torch` so environments with `torch` installed without `safetensors` emit a structured skip", but the code already does exactly that and the suite asserts it:

  tests/test_sili_vertical.py:2786  `sys.modules["safetensors"] = None`
  tests/test_sili_vertical.py:2787  `require(_can_use_torch_safetensors(True) is False, "CHK_CAN_USE", "must be False when safetensors missing")`
  tests/test_sili_vertical.py:2793-2794  asserts `backend == "stdlib_cpu"` fallback
  tests/test_sili_vertical.py:2798-2802  restores `sys.modules`

Publishing an open-backlog item that the tree already satisfies misrepresents the remaining work; drop item 5 or restate it as the residual gap (structured *skip* wording rather than silent fallback).

P2-2 — The single most load-bearing hardware claim has no reproducible artifact in the tree.

  README.md:9  "`26` `sm_86` CUDA kernels ... every kernel compiled at `<= 48` registers with `0 B` stack/spill and `LDL=0 / STL=0` verified via `cuobjdump --dump-sass`"
  README.md:112-113  "Fail-closed sm_86 SASS audit (<= 48 regs, 0 spill/stack, LDL=0 / STL=0)" / `make sass-audit`
  SILI_VERTICAL_PUBLIC_ISSUE1.md:42  "`26/26` kernels ... at `10..48` registers"

No SASS, PTX, resource-usage dump or audit transcript is committed, and `make sass-audit` cannot run without `nvcc`/`cuobjdump` on `sm_86`. A public reader cannot reproduce or falsify the register/spill figures from the repository alone. Committing the `cuobjdump` output (one text file) would make the claim auditable at zero cost.

5. VERIFICATION LIMITS (not findings, but they bound this verdict)

- The `[]`-axiom claim is asserted by docstring, by 17 `#print axioms` lines in lean/VerifyAxioms.lean and by `"packages": []` in lean/lake-manifest.json, but I could not run `lake build`/`leanchecker`; treat 17/17 as unconfirmed by execution here.
- 26-kernel count, `10..48` register range, ASan/UBSan cleanliness, `stderr == ""`, the three `-I` stdout SHAs (`8920cfd6...`, `a547e0a3...`) and the payload SHAs in ISSUE:48-50 are all execution artifacts I did not reproduce.
- `k_gl128` (csrc/quant_kernels.cu:261) and the `int32` stride-loop margin items in ISSUE:58-59 were not read in this pass, so backlog items 2 and 3 are neither confirmed nor refuted.
- `codecs_ref.py` D4/H64 codebook construction, `_STRIP_PREFIXES` length vs the README's "30-prefix" claim (README.md:91), and the `Slqw5ArchiveLoader` header-bound checks were not re-read in this pass and are not covered by the findings above.

session_id: local-e6f84a5162cfe944e6d35c4e93615cfa2077b262ef449dff186733292436f67c
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd <ro-snap>` (`vibe --workdir <ro-snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file PROMPT_BLIND.md --model mistral-large-4-0`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=263.6s`, `12` assistant turns, `59` completed `file_system.read_file` effects (`0` writes, `0` shells), `log=1,238,187 B` (`sha256:7f5b5c5cacbc132b8aa4694d03731251345fa7f2116987239f91ab877b3a77d6`), `extracted=5,486 B` (`sha256:632756e0791f934806cbff153b55134841c2842c9d5721b6b606ef58b95d64b5`), `homing=CONVERGING p_fail=0.11 score=+0.78`
- **Raw Verdict:** **`CLEAR_FOR_PUBLIC_FLIP`** (`P0: 0 | P1: 0 | P2: 3`)
- **Host Cross-Check Disposition:** **`CLEAR_FOR_PUBLIC_FLIP`** (`0 | 0 | 3` net) — Read all `25/25` files in full (`0` P0, `0` P1); flagged `k_fwht64` & `k_gl128` widening (matching `SILI_VERTICAL_PUBLIC_ISSUE1.md:57-59`) plus cosmetic `?` comment at `csrc/slqw_mmap.c:116`.

```text
All 25 files have now been read in full. Compiling the audit verdict.

VERDICT: CLEAR_FOR_PUBLIC_FLIP
COUNTS: P0=0 | P1=0 | P2=3

## 1. Summary of verified checks

**Licensing & hygiene**
- `LICENSE:1-201` — complete canonical Apache-2.0 text (Sections 1–9 + Appendix, 201 lines), copyright "2026 Moissanite-Labs Contributors". SPDX `Apache-2.0` header present in every source file read: `Makefile:1`, `csrc/sili_vertical.h:1`, `csrc/slqw_mmap.c:1`, `csrc/quant_kernels.c:1`, `csrc/quant_kernels.cu:1`, `csrc/test_sili_vertical.c:1`, `lean/VerifyAxioms.lean:1`, `lean/CausalEndocrineGate.lean:1`, all `src/sili_vertical/*.py:1-2`, `tests/test_sili_vertical.py:2`, both `bench/*.py:2`.
- `README.md` / `SILI_VERTICAL_PUBLIC_ISSUE1.md` — zero `/home/` or `/Users/` paths, zero secrets/tokens; all relative links (`./LICENSE`, `./csrc/`, `./src/sili_vertical/`, `./lean/`, `./bench/`, named files) resolve to existing files. Units consistently GiB/MiB. Claimed counts verified against code: 26 CUDA kernels = 17 core + `k_soak_fma` (`csrc/quant_kernels.cu:613`) + 8 adapters A1–A4 (`csrc/quant_kernels.cu:2725-3432`) — counted exactly 26 `__global__` kernels. `_STRIP_PREFIXES` at `src/sili_vertical/v5_hf_packer.py:641-671` has exactly 30 entries (matches "30-prefix" claim and the `len(_STRIP_PREFIXES) == 30` test). `PHASE1_FAMILIES` (`v5_hf_packer.py:713-1027`) = 10 specs, 9 distinct family IDs, 8 upstream lineages; only `siliqwen4_v2_b2pro` has a Stage-2 spec → 11 dry-run jobs, matching `--dry-run-all` "11 job specs". `--plan-hf-jobs` (`v5_hf_packer.py:5892-5916`) renders locally without invoking the CLI; `--dry-run-all` routes through `launch_hf_jobs_batch(dry_run=True)` → `hf jobs uv run --detach --dry-run`. `validate_license_inheritance` (`v5_hf_packer.py:1037-1053`) enforces gated-block, allowlist, exact relabel ban, mandatory `NOTICE_UPSTREAM_LICENSE.txt`. The split-string regexes (`_RX_LEAK_PATH_OR_SECRET`/`_RX_DRAFT_MARKER`, `v5_hf_packer.py:615-626`) are the hygiene scanner's own self-avoidance, not evasion. `5,845 B/tok` verified arithmetically: `compute_packed_q5_bytes_per_tok` (`codecs_ref.py:653-676`) → 5760 + 85 = 5845.

**Fail-closed guards**
- `slqw4_native_runtime.py:172-241` — `_checked_greedy_argmax` (EMPTY_LOGITS/NONFINITE_LOGITS), `_checked_moe_router_topk` (EMPTY_ROUTER_LOGITS/NONFINITE_ROUTER_LOGITS/NONFINITE_ROUTER_PROBS), `_checked_block_topk` (EMPTY_QSA_SCORES/NONFINITE_QSA_SCORES); used in both `Slqw4NativeRuntime.generate_greedy` (`slqw4_native_runtime.py:2068,2093`) and `reference_greedy_decode_slqw4_py` (`:2716,2759`). `.slqw v4/v5` header bounds enforced in `parse_slqw_header_py` (`codecs_ref.py:930-975`) and C11 `parse_slqw4_header` (`slqw_mmap.c:140-213`); `Slqw5ArchiveLoader` (`slqw4_native_runtime.py:2775-2897`) validates CRC, schema, and every tensor entry.
- C/CUDA: `O_NOFOLLOW` ancestor walk + leaf (`slqw_mmap.c:64-133`), TOCTOU re-fstat (`slqw_mmap.c:262-268`), overflow-checked bounds (`u64_range_valid`, `slqw_mmap.c:28-34`); `SV_ERR_NAN_SCALE=-17`/`SV_ERR_NAN_INPUT=-18`/`SV_ERR_UNSTABLE_DECAY=-19` (`sili_vertical.h:75-77`) enforced in every CPU kernel and CUDA wrapper; `k_soak_fma` at `quant_kernels.cu:613`; `sv_fits_warp_rows` guard at `quant_kernels.cu:22-24`; `nvfp4_pack_py` vs `sv_nvfp4_pack_cpu` bit-parity asserted in tests (`tests/test_sili_vertical.py:194-206`). A2 two-phase no-mutation validated on CPU (`quant_kernels.c:1613-1700`) and CUDA (`quant_kernels.cu:2867-2960`).
- Python strictness: `load_json_strict_bytes` rejects CRLF/dup keys/NaN/Infinity/4096+ digit ints/float underflow (`codecs_ref.py:145-171`); NVML `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()` (`center2_runtime.py:155-160, 297-315`).

**Lean & tests**
- `CausalEndocrineGate.lean` (all 945 lines read): 17 theorems, zero `sorry`/`axiom`/`Classical.choice`/`propext`/`Quot.sound`/`omega`/`decide` (mentioned only in the negated docstring at lines 7-10). `VerifyAxioms.lean:4-20` lists exactly 17 `#print axioms` matching the 17 theorem names. `lake-manifest.json:3` `"packages": []`; `lakefile.toml` has no external deps.
- `tests/test_sili_vertical.py` (all 3761 lines read): zero bare `assert` — all checks via `require(...)`; 32 core negative controls (`test_negative_controls`, lines 466-720) + 40+ v5 controls; regime classifier honesty (`bench_cold_warm_laptop.py:79-123` — `python_dispatch_bound` requires `active_backend == "python"`).

## 2. P0 Blocking Findings
None observed.

## 3. P1 Blocking Pre-Public-Flip Findings
None observed.

## 4. P2 Non-Blocking Hardening/Polish Findings
1. `csrc/quant_kernels.cu:233` (`k_fwht64`): `const float *src = x_in + wid * 64;` — `wid` is `int`, so `wid * 64` is signed int32 and overflows at `wid = 33,554,432` (~8.00 GiB FP32), below the `sv_fits_warp_rows` host ceiling (`INT_MAX/32 - 3`, ~16.00 GiB). Matches the repo's own disclosed hardening note (`SILI_VERTICAL_PUBLIC_ISSUE1.md:56-57`).
2. `csrc/quant_kernels.cu:261-263` (`k_gl128`): `gl_mats + h * (128 * 128)` and `x_in + h * 128` are int32 products overflowing at `h = 131,072` / `h = 16,777,216`. Matches disclosed note (`SILI_VERTICAL_PUBLIC_ISSUE1.md:58-59`).
3. `csrc/slqw_mmap.c:113`: comment `/* Reject parent traversal in hardened vertical reader? Allow only safe dirfd walk via openat. */` reads as leftover deliberation (trailing "?"). Behavior itself is safe — `..` is handled via `openat(..., O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)` at `slqw_mmap.c:114-120`. Cosmetic only.
```
