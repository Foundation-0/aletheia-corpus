# External & Deterministic Audit — `Moissanite-Labs/holosphere` `v4_monarch2` (`#3925` / `#3944`)

- **Target Repository & Commit:** `Moissanite-Labs/holosphere` (`isPrivate == false`) at `b039865007e21118282807b48d888c6a34cfcc34` (`9` files, `3,171` lines / `145,785` bytes)
- **Overall Verdict:** **`NEEDS-FIX`**
- **Audit Scope:** Read-only external cross-family code & CUDA engineering review combined with isolated `/dev/shm` deterministic checks (`3x -I` gate parity, cold CPU-only `nvcc 13.4.92` compilation & `cuobjdump` SASS inspection, `aletheia audit-check` & `safety-scan`, AST mutation, whole-file `BoolOp` flip sweep, ReDoS benchmark, symlink/JSON/AST tamper probes). Zero GPU kernels executed; zero repository files modified.

---

## External Model & CLI Provenance

| Slot | Harness & Version | Model | Status & Notes |
| :--- | :--- | :--- | :--- |
| Primary Structural CUDA + Python Review | `claude 2.1.332` (plan/read-only CLI) | `sonnet` | Completed (`9.5 KiB` review); zero model/harness identity in prompt |
| Secondary CUDA/Systems Slots | `grok 1.0.92`, `qwen` (`qwen4-max`), `hermes v0.23.4` | — | Timed out before emitting findings (`grok RC=124`, `qwen 210s`, `hermes RC=124`); all CUDA claims independently verified directly via cold `nvcc 13.4.92`, `cuobjdump --dump-sass`, and Python/bash probes |

---

## Deterministic Gate Summary

| Check | Result | Details |
| :--- | :--- | :--- |
| Clean Merge Preview (`git merge-tree --write-tree`) | **PASS (`RC=0`)** | Conflict-free merge tree verification |
| `3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS (`RC=0` x3)** | `verify_holosphere_v4_monarch2.py --check --repo-root . --json` (`status: PASS`, `verdict: CONFIRMED`, `summary_sha256 = ebf508ab102209a1166dadfb41621c77294e177039e8077394ddf1ab0b62554d`) x3; `tests/test_holosphere_v4_monarch2_r5.py` `OK` (`RC=0`) x3 |
| Cold CPU-Only `nvcc 13.4.92` & `cuobjdump` SASS Check | **PASS (`RC=0`)** | `CUDA_VISIBLE_DEVICES=""` `--Werror all-warnings --ptxas-options=-v` confirmed `55` registers, `1` barrier, `26292`/`14004` B SMEM, `0 B` stack/spills; `cuobjdump --dump-sass` (`10` lines) confirmed `ATOMG.E.CAS.STRONG.SYS=1`, `RED.E.OR.STRONG.SYS=1`, `ATOMS=3` x2, `0` `LDL`/`STL` |
| Static & Safety Audit (`aletheia audit-check`) | **PASS** | `cuda/v4_monarch2 --scripts .../test_holosphere_v4_monarch2_r5.py` `PASS` (`clean=True`, `finding_count=0`); `safety-scan` `clean=True` (`0` findings) on all `4` delta targets (repo-wide `safety-scan .` flags only pre-existing root `Makefile:60-61` `clean:`) |
| Mutation Testing (`aletheia mutate`) | **PASS (`100.0%`)** | `147 / 147` mutants KILLED |
| Whole-File AST `BoolOp` Sweep | **PASS (`100.0%`)** | `57 / 57` `and`/`or` flips KILLED |

---

## Findings

### 1. [HIGH] Symlink Bypass on Artifact Reads (`verify_holosphere_v4_monarch2.py:241, :310`)
Live tamper testing confirms replacing a checked artifact with a symlink passes validation (`HOLO_TAMPER sym RC=0 PASS`) because path validation at `:241, :310` does not enforce fail-closed `is_symlink()` rejection (or `O_NOFOLLOW`) prior to reading.

### 2. [HIGH] Unhandled `ValueError` on `>4300`-Digit Rationals & Pure-Q AST Gate Gaps
- **Integer String Digit Limit Traceback:** Passing a `4400`-digit rational string into `parse_q("9" * 4400 + "/1")` raises an uncaught `ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 4400 digits` (whereas the structured document loader handles `real_big4400` cleanly with `RC=2 READ_OR_PARSE_ERROR`).
- **AST Purity Bypasses:** Synthetic AST probing (`HOLO_AST`) confirms `Fraction` aliasing (`F_alias`), walrus expressions (`walrus_F`), floor division (`floordiv`), and float-formatted f-strings (`fstring_float`) exit `ALLOWED` (while `Fraction(*a)`, `sys.modules`, and invalid syntax exit `BLOCKED`).

### 3. [MEDIUM] Quadratic Regex Backtracking ReDoS & Energy Filter Precision Gaps
- **Live ReDoS Timing:** Stressing the energy-prose scanner shows superlinear quadratic latency growth: `n=1000` in `0.0597s`, `n=3000` in `0.4649s`, and `n=6000` in `2.3208s`.
- **Precision False Positives & Evasions:** Live probes confirm benign strings `j = 3` and `3 w/o pinning` trigger false positives (`True`), while bypass phrasing `forty-five watts` and `energy: 12` evaluate to `False`.

### 4. [MEDIUM / LOW] CUDA Kernel Scaling / Makefile / CI Workflow Hygiene (`claude 2.1.332` `sonnet`)
- **`fwht256_bent4_8warp_raw` Scaling Contrast:** The kernel applies `0.176776695f` (`1/sqrt(32)`, consistent with `cuda/v4_monarch2/holosphere_v4_monarch2_live_bench.cu:92`) rather than orthonormal `0.0625f` (`1/16`) / Python `256`-Parseval scaling; ensure code comments, docs, and verifier bindings match `.mk`, CI workflow tag pinning, and `G1` / `T512` notes cleanly.

---

## Verified File Manifest (`9` Files, `3,171` Lines / `145,785` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `.github/workflows/verify-holosphere-v4-monarch2.yml` | 84 | 3,463 | `b6fcd45947572cf375c6dddfc88c683a364781e76e8ce3103975a34f3b39cfb9` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_e2e_sm86.cu` | 716 | 28,594 | `579a3ec186f655f918eabba3b3b9dc0e1ca9660a19b6836c6d57b90565e35b79` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_live_bench.cu` | 497 | 22,599 | `6896672dc7f9719341864dc44181d87cdbe2882843b6b47a770a1b4749c93397` |
| `cuda/v4_monarch2/holosphere_v4_monarch2.mk` | 43 | 1,808 | `2be35a69d64603d2e9b64d9ea7e1f3b4164946b04402c715d403f4171e355b9f` |
| `cuda/v4_monarch2/README_V4_MONARCH2.md` | 55 | 5,776 | `f77e99f9862cc13367fa243f9e07832aed3470f831af214c2a3ff0837344b6e7` |
| `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py` | 859 | 38,941 | `9568084db87afe2acc67ada0f312a2865ebdc46603daeb542edaf179f1bf89c1` |
| `receipts/v4_monarch2/holosphere_v4_monarch2_ptxas_receipt.json` | 41 | 1,584 | `93900fb13a8d0ac2311ca1567272d210e105b8cac14bbfcc2ed4e6415cd1aaa6` |
| `receipts/v4_monarch2/holosphere_v4_monarch2_results.json` | 450 | 16,294 | `6992504dea36a023317d65a95af8efc3323f4bafd83414ef6b3c9fdd3c680b11` |
| `tests/test_holosphere_v4_monarch2_r5.py` | 426 | 26,726 | `37131b90d4b26fedd2469508253e927a19cc65068dc5e12f5d82f6f2abc65719` |

Pinned Digests Verified: `result_sha256 = 6b0ac68606305a12ba53e17c1304f32af0f805b3587b29b70f6bc79743f8689a`, `ptxas_receipt_sha256 = 3a84f241d34dea21c696077605adad54cbc89428384c66996013721745c18506`.

## Verdict & Remediation Checklist
1. Reject symlinks cleanly across all checked artifact paths (`:241, :310`) so symlink substitution fails closed (`RC=2`).
2. Wrap `>4300`-digit integer parsing in `parse_q` into structured domain errors (`RC=2`, zero unhandled `ValueError`), and block `Fraction` aliasing, `NamedExpr`, floor division, and float-spec f-strings in the AST purity check.
3. Make energy-prose regexes linear-time (eliminate quadratic backtracking) and align boundary matching so benign `j = 3` / `3 w/o pinning` pass while energy bypass phrases are caught.
4. Reconcile CI workflow tag pinning, `.mk` hygiene, `fwht256_bent4_8warp_raw` scaling documentation, and `G1`/`T512` notes.
