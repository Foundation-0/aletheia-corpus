# External & Deterministic Delta-4 Audit — `silikernels` `S156b` Monarch-2 + FWHT Head (`#4120`)

- **Timestamp (UTC):** `2026-11-26T20:12:00Z`
- **Target Repo & Branch / Commit:** `publish/silikernels-s156b-monarch2-fwht-head` (`feat/monarch2-fwht-head @ 7ee64c57062678d698a1307a39e05b4f65777e2e`, parent `958bc04deeaeeae5cd26eb33e4fd9f8443e8b31f`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `10` files; CUDA `.cu`, `.mk`, `bpb_study.py`, and receipts untouched relative to Delta-3)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-2 `grok 1.0.92` & Delta-3 `muse-wonder-full-1.0`): `claude 2.1.332` (`Read,Grep,Glob`, read-only archive snapshot, `6,803 B`, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`, `3× -I` parity, `5/5` R5 suite, `210/210` dual `aletheia mutate`, `86`-site whole-file AST `BoolOp` sweep, live `gh api` Action SHA pin verification, closed stdout pipe `EPIPE`, and symlinked `--repo-root` probe
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 6` non-blocking notes)

---

## 1. Audited Artifact SHA-256 Manifest (`10` Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-monarch2-fwht-head.yml` | `20fb7e30cde6b964f5b343bef91c7d95f6368b636cc5f59dc5c0bba486933b32` |
| `cuda/sm86/README_MONARCH2_FWHT_HEAD.md` | `7b558f270badee9bfb33d12d783ae282f66b692a613e98b479a1c1f8706da710` |
| `cuda/sm86/holosphere_monarch2_fwht_head.mk` | `f256a3115478e94a21ce51a2b0ad24818d1ed36ddbc8b10ce682ce9b704c7861` |
| `cuda/sm86/holosphere_monarch2_fwht_head_bench.cu` | `80a0bcdc0f43106282cff33ce77af9feb84470d93805277100c40645ec0c8d8e` |
| `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu` | `eb8a6e5a7ca5f4e5974b27a094a296b894ffc4718084a1d62bb9766a0a10ebc6` |
| `cuda/sm86/monarch2_fwht_head_bpb_study.py` | `1d1d662099a0cc48229c21d6d532c7fbfe62a28b96ff1e508cda20cb3e921341` |
| `receipts/monarch2_fwht_head_ptxas_receipt.json` | `1311ffcfacd97ab6b0d06a0a8ff2691a8d099afff8bc1054f811177d3eaaa3e7` |
| `receipts/monarch2_fwht_head_results.json` | `20c77e8ef8502818e2eb0cab099890c887a9bc667ff1a9d64f019d08ad892fea` |
| `verify/verify_monarch2_fwht_head.py` | `aa838afed0562e4fa5010a01914e164dc4c0d94198e717f67c15bcb8ba485a37` |
| `verify/test_monarch2_fwht_head_r5.py` | `bc2e9b8a82c628750b28c3be828d8fba28e0064d669883c45aae389a3dd0023c` |

---

## 2. Deterministic, Mutation, & Live Probe Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts verify/verify_monarch2_fwht_head.py verify/test_monarch2_fwht_head_r5.py` | **`PASS`** (`passed: True`) |
| `3× -I` CLI & R5 Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`--repo-root . --json`, `--check --require-verdict CONFIRMED --json`, `test_monarch2_fwht_head_r5.py`) | Bit-identical stdout SHA-256 `fa03c4be284d07ac3272ce97713f80c526a1450a441d7e2f89b5945b21f689f6` ×3 across both invocations; **`5/5 OK ×3`** (`6.672s`, `7.056s`, `6.819s`) |
| Dual `aletheia mutate` | `mutate verify/verify_monarch2_fwht_head.py --max-mutants 0 --timeout 30 --workers 4` (`default` & `--guards require_ok`) | **`210/210 = 100.0%` KILLED** (`default`) & **`210/210 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `verify/verify_monarch2_fwht_head.py` | **`86/86 = 100.0%` KILLED** (`0` survived) |
| CI Action SHA Pins & Probes | `gh api` pin lookup + closed stdout pipe (`EPIPE`) + symlinked `--repo-root` | `actions/checkout` (`11bd7190...`, `v4.2.2`) & `actions/setup-python` (`a26af69be951a2d3d4f4a4d46e2408b437fe374c`, `v5.6.0` commit ref) verified; live `EPIPE` exits **`RC=2`** (`0` stderr traceback); live symlink root exits **`RC=2`** (`SYMLINK_FORBIDDEN`) |

---

## 3. Closure of Prior Delta-3 Findings (`claude 2.1.332`, `Verdict: PASS`)

- **Prior `F1`–`F7` & `L1`–`L5` Closed:** Verified closed-allowlist `verify_pure_q_ast` (`verify/verify_monarch2_fwht_head.py:501-664`), single top-level `def run_bpb_study` + non-overwritable `h256_fp64`/`inv_sqrt32` + immutable top-level corpus pins (`:894-990`), comment/string/preproc-conditional-stripped CUDA checks (`:77-81,:828-872`), energy policy (`99` bad incl. `'5000mAh'`/`'j=5'` vs `55` good incl. `'empowerment_score'`/`'grad_W_q'`), root-to-leaf `dir_fd` `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` traversal (`:386-434`), `EPIPE -> dup2(/dev/null) -> RC=2` (`:1432-1479`), 40-hex CI Action pins + workflow hygiene greps, Python `>= 3.11` docstring match (`:35,:302`), and non-vacuous R5 negative controls (`test:584-611,:840-1063`).
- **CUDA, SMEM, Params, & BPB Cross-Check (`NONE`):** Butterfly stages & `__syncthreads()`, SMEM sums (`3072`/`3072`/`12288`/`20480 B`), `9,115,648` backbone params + `6` `total_params`, `92.63%` gap closed, FP32-vs-FP64 error, `G1`/`G2`/`CONFIRMED`, and receipt bindings all match cleanly.
- **Non-Blocking Low Observations (`6 LOW`):**
  1. `nonzero_spill_kernels == 0` (`:1128`) & `hbm_vocab_table_bytes == exp_hbm` (`:1259`) use `==` rather than `type(...) is int` (guarded upstream by `total_kernels == 4 and zero_spill_kernels == 4`, and non-zero `exp_hbm` for all arms).
  2. `total_params` checked `> 0` (`:1260-1261`, iso-budget verified in `study:376`) and `unbiased_scalar_ref_bpb_q` (`:1213`) not re-pinned directly against `study:42`.
  3. Exotic variable binding forms (`with as`, `except as`, `match`) absent from `monarch2_fwht_head_bpb_study.py`.
  4. Root-to-leaf `dir_fd` walk refuses symlinked OS ancestors and `chmod 000` test expects non-root user.
  5. Non-`EPIPE` stream write errors (e.g. `ENOSPC`) or Python `< 3.11` import-time regex error fail without custom `RC=2` wrapper.
  6. Workflow lacks `timeout-minutes`; `.cu:4` prose `"Orthonormal"` (`README:6` clarifies `1/sqrt(32)`); oracle uses `8448`/`16896` dimension constants (`:1066-1067`).

---

## 4. Verdict

**`PASS`** — All prior Delta-3 findings are verified closed across code, live `EPIPE`/symlink/CI-pin probes, `3× -I` parity, `5/5 OK ×3`, `audit-check` (`PASS`), **`210/210` dual mutation**, **`86/86 BoolOp`**, and disjoint `claude 2.1.332` external audit (`0 HIGH · 0 MED`).
