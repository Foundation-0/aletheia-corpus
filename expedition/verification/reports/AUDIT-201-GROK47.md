# AUDIT-201-GROK47 — Independent Cross-Family Hardware/Compiler/Lean 4 Audit of Frozen `Track S101` (`grok-4.7`)

- **Date:** 2026-11-25T09:17Z
- **Auditor:** xAI **Grok 4.7** (`grok-4.7` via `grok 1.0.92`, `--reasoning-effort medium --no-subagents`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, directory clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s101-bend2-ptx-loom-compiler-tomography/` (frozen `#2585`, `8` files, `18` pure-`Init` `Lean 4.36.0` theorems)
- **Verdict:** **`PARTIAL / FRAGILE` (4/5 Technical Dimensions `VERIFIED` Live; ONLY Missing Full 8-File Manifest Table in `REPORT.md`!)**
  - **Verified Live:** PTX/SASS `sm_86` occupancy (`16 -> 48/48`, `52 -> 36/48`) + live `verify_ptx_kernels_live()` (`PTX_SM86_VERIFIED` across all 3 kernels, `10/16/16` regs, `32/32/40` SASS); `18/18` scrubbed `Lean 4.36.0` theorems (`rc=0`, `0 B` stderr, `0` warnings, `4 [] + 14 [propext]`, `0` `Classical.choice`/`Quot.sound`/`sorryAx`); R12 scanner + 4-tool `_scrubbed_tool_env()` (`LD_PRELOAD`/`LEAN_*`/`ELAN_*`/`GIT_*` dropped); semantic + **`92/92`** re-signed narrative string leaves rejected on FR0 (`0` accepted!); `618/4300/4301/5000`-digit `INT_DIGIT_LIMIT`; `0` mutable globals/aliasing; `8/8` tests OK across `-I -B`, `-I -B -E -s`, and bare `env -i`; `0` external repo copies.
  - **Sole Gap for Full `VERIFIED`:** `REPORT.md` publishes only 3 digests (cert/payload/lean — all 3 match disk!) and lacks the full 8-file SHA-256 + line-count manifest table (2-min `REPORT.md`-only polish; optional nit: pin `CUDA_VISIBLE_DEVICES=""` in `_scrubbed_tool_env`).

---

I'll audit Track S101 read-only: occupancy math, Lean proofs, scrubbed tool paths, forgery resistance, and the REPORT.md hash manifest. Starting with the claim sites and live receipts.

The claim sites are in the verifier, Lean file, and REPORT. Next I’ll run one scrubbed live receipt: hashes, occupancy, Lean, PTX/SASS, FR0 probes, and isolation-mode tests.

Occupancy, FR0, and the hash pins match. Live `lean --stdin`, `ptxas`/`nvdisasm`, the R12 scan, and the isolation-mode tests are next.

**PARTIAL/FRAGILE overall.** Items 1–4 are verified live. Item 5 is partial: the three SHA-256 pins in `REPORT.md` match disk, and there is no local file line-count manifest to check.

## 1. PTX/SASS and GA10x occupancy — VERIFIED

`_audit_occupancy` (`verify_s101_compiler_loom.py:490-510`) enforces `alloc = ((regs*32+255)//256)*256`, `active = min(48, 65536//alloc)`, and `occupancy = active/48`.

| regs/thread | alloc/warp | resident warps | ratio |
| ---: | ---: | ---: | --- |
| 16 | 512 | 48 | 48/48 = 100.00% (`24576 ≤ 65536`) |
| 52 | 1792 | 36 | 36/48 = 75.00% |

Same figures are Lean witnesses at `CompilerAndLoomTomography.lean:378-381` and the architectural note at `REPORT.md:49`.

Live `verify_ptx_kernels_live()` (`verify_s101_compiler_loom.py:1210-1300`, opcode checks at `1285-1298`) returned `PTX_SM86_VERIFIED` for 3 kernels. Counts match `REPORT.md:45-47`:

| kernel | regs | cmem[0] | SASS |
| --- | ---: | ---: | ---: |
| `s101_atomic_cas_reduce_f32` | 10 | 372 | 32 |
| `s101_det_warp_shfl_reduce_f32` | 16 | 368 | 32 |
| `s101_fused_blockh4_dp4a_int32` | 16 | 376 | 40 |

The 48/48 figure is the 16-reg kernel class. The atomic kernel is 10 regs.

## 2. Lean 4.36.0 — VERIFIED

Scrubbed `lean --stdin` (Lean 4.36.0, rc=0, stderr 0 bytes, 0 `warning:`). **18/18** theorems, **4 `[]` + 14 `[propext]`**, 0 `sorryAx`, 0 `Classical.choice`, 0 `Quot.sound`. Names match `LEAN_THEOREMS` and `REPORT.md` §5.1 one-to-one, including `s101_compiler_and_loom_anchored_witnesses`.

## 3. R12 scanner and scrubbed env — VERIFIED

`audit_lean4_source_r10` (`verify_s101_compiler_loom.py:1307`, called at `1712`) returned `[]` on the Lean file. There is no symbol named `audit_lean4_source_r12`; the R12 ruleset is that function.

`_scrubbed_tool_env` (`1147-1157`) is applied on all four tool paths: `git show` `1167-1172`, `ptxas` `1228-1234`, `nvdisasm` `1245-1251`, `lean --stdin` `1715-1722`. The child env is `PATH`, `LANG`, `LC_ALL`, and `HOME` only (`LD_PRELOAD`, `LEAN_*`, `ELAN_*`, `GIT_*` dropped). `CUDA_VISIBLE_DEVICES` is not pinned inside that dict. This run still used CPU `ptxas --gpu-name=sm_86` and `nvdisasm` only.

## 4. FR0, DoS, aliasing, tests, copies — VERIFIED

`verify_certificate_dict(..., full_replay=False)` runs `secondary_audit_payload` before the oracle branch (`876-918`).

- Semantic: 16-reg `occupancy_pct_dec="50.00"`, re-signed, FR0 rejected with `BAD_OCC_INV`. The suite’s tamper list is `test_s101_r5.py:477-556`.
- Narrative: all **92** string leaves set to `FORGED_NARRATIVE` and re-signed were rejected (0 accepted).
- DoS: `_parse_capped_int_token` (`393-398`) caps digits at **617** (`65`) and bits at **2048** (`s101_compiler_loom_oracle.py:32`). `9×617` → `INT_BIT_LIMIT`. `618`, `4300`, `4301`, and `5000` digits → `INT_DIGIT_LIMIT`.
- Aliasing: a second `build_certificate()` did not keep a poisoned theorem list, `sorryAx`, or `registers=999`. Fresh theorem lists are not the same object. No module-level `list`/`dict` globals in the oracle or verifier.
- Tests: `python3 -I -B`, `python3 -I -B -E -s`, and `env -i PATH=/usr/bin:/bin` each ran **8 tests, OK** (about 4.6 s, 4.3 s, 4.0 s).
- Copies: the only `CompilerAndLoomTomography.lean` and `s101_compiler_loom_oracle.py` under `expedition/` are in this track. The track is 8 files, no nested checkout, no `bendtt.lean`.

## 5. Manifest — PARTIAL

`REPORT.md` publishes three digests, and all three match:

- Certificate `8fcd705a0993e9c195a4fc9b243d88380b511805ea73043d9f88d4e5c043ac51`
- Payload `5a440b29fece5e58d07b2dd91e73b859156e419b1e25133add1443a8868d3c71`
- Lean `9aa1cdc0595a786d8eae8def400ff4e7c4776fa345337864b68d778e3376f427`

Disk certificate bytes equal the oracle’s canonical JSON. `REPORT.md` has no per-file line-count table (`REPORT_SHA256_COUNT=3`). Live line counts:

| file | lines | SHA-256 |
| --- | ---: | --- |
| `CompilerAndLoomTomography.lean` | 420 | `9aa1cdc0…f427` |
| `REPORT.md` | 123 | `d4c5d451…3a8b` |
| `lakefile.toml` | 6 | `e60360f0…6c7a` |
| `lean-toolchain` | 1 | `582a63f8…774a` |
| `s101_compiler_loom_certificate.json` | 1 | `35ebb9a1…fa8b` |
| `s101_compiler_loom_oracle.py` | 721 | `d96c78e6…b5f2` |
| `test_s101_r5.py` | 1290 | `35ff6ac6…83cc` |
| `verify_s101_compiler_loom.py` | 1830 | `c9b336b4…2254` |

Tree left clean: 8 files, no `__pycache__`, `.pyc`, or `.olean`. The directory is not a git checkout.
