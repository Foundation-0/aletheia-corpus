# External & Deterministic Delta-2 Audit — `holosphere` `HoloSphere-V4` Monarch-2 E2E (`#4115`)

- **Timestamp (UTC):** `2026-11-26T20:08:00Z`
- **Target Repo & Branch / Commit:** `publish/holosphere-v4-monarch2-e2e` (`feat/holosphere-v4-monarch2-e2e @ eb9682239747dfb03d8de78360396ad754346c27`, parent `06d9113d815a3a8055acd87c9ceee09be6c330f0`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `11` audited repo/study files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `hermes v0.23.4` (`-t file --ignore-rules`, read-only archive snapshot, `6,111 B`, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`, `3× -I` parity, `5/5` R5 suite, `200/200` dual `aletheia mutate`, `83`-site whole-file AST `BoolOp` sweep, and live symlink-root probe
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 1` non-blocking docstring precision note)

---

## 1. Audited Artifact SHA-256 Manifest (`11` Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-holosphere-v4-monarch2.yml` | `41c07ade5e571291bbd66d0d703c2c5eb61d3d1ff4397badd2f1965e8a783659` |
| `README.md` | `ed45d645ba8de0e4cca9f34129e0147713dca7b6f2566a4bdb8993d22baa5751` |
| `cuda/v4_monarch2/README_V4_MONARCH2.md` | `bf3e252fa4c558390feb5535295cc1f6e21e135c773255183740f49e2c3a5f7a` |
| `cuda/v4_monarch2/holosphere_v4_monarch2.mk` | `1b71a1cefeaa0bc6e2893429324132b0b6d4c044ee895e1d90f96774ee330d50` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_e2e_sm86.cu` | `579a3ec186f655f918eabba3b3b9dc0e1ca9660a19b6836c6d57b90565e35b79` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_live_bench.cu` | `6896672dc7f9719341864dc44181d87cdbe2882843b6b47a770a1b4749c93397` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_bpb_study.py` | `7b1c2e4f2135bf1a4e5e8a5edba76ae0f1bcb21cda49fa743ce80f906dcfa81c` |
| `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py` | `1d9d0337f3d1f7a88d1ed081bad21b6d6b7b29f88c2636c469f6312b45b43d7b` |
| `receipts/v4_monarch2/holosphere_v4_monarch2_ptxas_receipt.json` | `93900fb13a8d0ac2311ca1567272d210e105b8cac14bbfcc2ed4e6415cd1aaa6` |
| `receipts/v4_monarch2/holosphere_v4_monarch2_results.json` | `d4fd35c60423f27e142f468890ec2b6222f6c4bad061a90cac41d112ca523f1b` |
| `tests/test_holosphere_v4_monarch2_r5.py` | `4424eb5a844b197f6e5616f051b274c7ce891476aa43aa54accf474dc29202f4` |

---

## 2. Deterministic, Mutation, & Live Probe Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts cuda/v4_monarch2/verify_holosphere_v4_monarch2.py` | **`PASS`** (`passed: True`) |
| `3× -I` CLI & R5 Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`verify_holosphere_v4_monarch2.py --repo-root . --json`, `tests/test_holosphere_v4_monarch2_r5.py`) | Bit-identical stdout SHA-256 `36e5d7a9454898df1a6b92474dafbf40e35a2327c4a63ae0bedf7cacfcae0732` ×3; **`5/5 OK ×3`** (`16.757s`, `13.246s`, `9.380s`) |
| Dual `aletheia mutate` | `mutate cuda/v4_monarch2/verify_holosphere_v4_monarch2.py --max-mutants 0 --timeout 30 --workers 4` (`default` & `--guards require_ok`) | **`200/200 = 100.0%` KILLED** (`default`) & **`200/200 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `verify_holosphere_v4_monarch2.py` | **`83/83 = 100.0%` KILLED** (`0` survived) |
| Live Symlink Root Probe | `--repo-root <sym_root> --json` | Exits **`RC=2`** (`{"code": "SYMLINK_FORBIDDEN", ...}`), zero tracebacks |

---

## 3. External Review Summary (`hermes v0.23.4`, `Verdict: PASS`)

- **CUDA / Monarch-2 / FWHT / SECDED Parity (`NONE`):** Verified scale factors (`0.0625f`, `0.17677669529663688f`, `1/sqrt(32)`), `H256` involution `H^2 = 256 I`, `Parseval`, `6` impulse KATs, `monarch16_transpose_matvec_16warp_raw` B/z indexing, SMEM totals (`26,292 B` V4 / `14,004 B` V3), `[16,11,4]` SECDED parity masks & `16/16` SEC + `3` DED pairs, and exact V3/V4 mangled kernel symbol strings (`ptxas_receipt.json:8,:21` vs `e2e_sm86.cu:682-705`).
- **`BOS=256 == byte 33` Proof & Disclosure (`NONE`):** Hand-verified `popcount(33 & (d ^ ((d&7)<<5))) & 1 == (d>>5) & 1` and consistent full-injection propagation across CUDA `.cu`, `bpb_study.py`, `README_V4_MONARCH2.md:20`, and `README.md:39-41`.
- **Fail-Closed I/O, JSON, CI & R5 Non-Vacuity (`NONE`):** `dir_fd` `O_DIRECTORY | O_NOFOLLOW | O_NONBLOCK` traversal (`verify_holosphere_v4_monarch2.py:66-67,:353-389`), `fstat(S_ISREG)` FIFO refusal, self-audit via `__file__` (`:1266`), strict JSON depth (`32`) / `1024`-digit / float / dup-key guards (`:399-464`), `actions/checkout@11bd719...` (`v4.2.2`) & `actions/setup-python@a26af69...` (`v5.6.0`), `CUDA_VISIBLE_DEVICES=""`, and re-signed R5 tamper controls (`test_holosphere_v4_monarch2_r5.py`).
- **Non-Blocking Observation (`1 LOW`):** `verify_holosphere_v4_monarch2.py:12-13` docstring phrases `"Exact sm_86 ptxas & cuobjdump SASS zero-spill verification"`, whereas `verify_ptxas_receipt` (`:981-1040`) validates committed receipt JSON against pinned kernel constants without invoking `ptxas`/`cuobjdump` directly (the Makefile `holosphere_v4_monarch2.mk:28-42` runs compile checks locally, and `README.md:6` accurately labels the gate Self-Bound On-Disk Verification).

---

## 4. Verdict

**`PASS`** — Zero HIGH or MED findings across math/CUDA/SECDED parity, `BOS=256` disclosure, fail-closed I/O/CI hygiene, `3× -I`, `5/5 OK ×3`, `audit-check` (`PASS`), **`200/200` dual mutation**, **`83/83 BoolOp`**, live symlink refusal, and `hermes v0.23.4` external audit (`0` blockers).
