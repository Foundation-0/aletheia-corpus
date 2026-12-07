# External & Deterministic Delta-3 Audit — `silikernels` `S156b` Monarch-2 + FWHT Head (`#4083`)

- **Timestamp (UTC):** `2026-11-26T19:05:00Z`
- **Target Repo / Commit:** `publish/silikernels-s156b-monarch2-fwht-head` (`1dd822a90939b1cc039933758a0a687194d2a491`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `10` modified files)
- **External Auditor Provenance:** `muse-wonder-full-1.0` (`-p` read-only static audit in isolated chmod-locked snapshot; zero prompt leakage of model/harness identity), independently verified via deterministic gates and live AST, CUDA-stripper, BPB-rebind, energy-policy, and EPIPE exploit reproductions under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
- **Verdict:** **`NEEDS-FIX`** (`3 HIGH`, `4 MED`, `5 LOW` — all key escapes live-reproduced)

---

## 1. Audited Diff Manifest (`10` Files at `1dd822a90939b1cc039933758a0a687194d2a491`)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-monarch2-fwht-head.yml` | `dea2585b96e5b697d93c7c5664158d8a6f407bddf6483f3225d524800f6f9cfc` |
| `cuda/sm86/README_MONARCH2_FWHT_HEAD.md` | `7b558f270badee9bfb33d12d783ae282f66b692a613e98b479a1c1f8706da710` |
| `cuda/sm86/holosphere_monarch2_fwht_head.mk` | `f256a3115478e94a21ce51a2b0ad24818d1ed36ddbc8b10ce682ce9b704c7861` |
| `cuda/sm86/holosphere_monarch2_fwht_head_bench.cu` | `80a0bcdc0f43106282cff33ce77af9feb84470d93805277100c40645ec0c8d8e` |
| `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu` | `eb8a6e5a7ca5f4e5974b27a094a296b894ffc4718084a1d62bb9766a0a10ebc6` |
| `cuda/sm86/monarch2_fwht_head_bpb_study.py` | `1d1d662099a0cc48229c21d6d532c7fbfe62a28b96ff1e508cda20cb3e921341` |
| `receipts/monarch2_fwht_head_ptxas_receipt.json` | `1311ffcfacd97ab6b0d06a0a8ff2691a8d099afff8bc1054f811177d3eaaa3e7` |
| `receipts/monarch2_fwht_head_results.json` | `20c77e8ef8502818e2eb0cab099890c887a9bc667ff1a9d64f019d08ad892fea` |
| `verify/test_monarch2_fwht_head_r5.py` | `396be3a13a2e61677f55742285405f5247cf735612d8b3d1bd3d3a22174282e1` |
| `verify/verify_monarch2_fwht_head.py` | `0b3315ef2c8fbd830972729cbc8e0490c26381b5d0fd5a5b5d981a7a6a67bbad` |

## 2. Deterministic Gates

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` | `audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts verify/verify_monarch2_fwht_head.py verify/test_monarch2_fwht_head_r5.py` | **`PASS`** (`passed: True`) |
| `3× -I --check --json` | `-I -B`, `-I -O -B`, `-I -B -W error` on `verify/verify_monarch2_fwht_head.py --check --require-verdict CONFIRMED --json` | **Bit-identical** (`fa03c4be284d07ac3272ce97713f80c526a1450a441d7e2f89b945b21f689f6` ×3) |
| R5 Test Suite | `python3 -I -B verify/test_monarch2_fwht_head_r5.py` | **`5/5 OK`** (`8.193s`) |
| Git Mergeability | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** |

## 3. Blocking Findings (`HIGH` + `MED`, Live-Reproduced)

### F1 (`HIGH`) — Two-Step `type()` Alias Bypasses Pure-Q `verify_pure_q_ast` (`verify/verify_monarch2_fwht_head.py:231, 542`)
- **Mechanism:** `type` is absent from `_FORBIDDEN_AST_NAMES` (`:231`), and only the direct chained call `type(...)()` is rejected (`:542`). Splitting `T = type(Fraction(1, 1))` and calling `T('1.5')` passes untouched.
- **Live Repro:** `verify_pure_q_ast(orig_src + "\nT = type(Fraction(1, 1))\nx = T('1.5')\n")` **`PASSED`**.

### F2 (`HIGH`) — Float Objects Reachable via Allowlisted `unicodedata` / `sys` / `ast` + `int()` Laundering (`verify/verify_monarch2_fwht_head.py:221, 238, 451, 503`)
- **Mechanism:** `ast`, `sys`, and `unicodedata` are allowlisted imports with no attribute allowlist beyond `_FORBIDDEN_AST_ATTRS` (`:238`), and `_is_safe_int_ast_expr` (`:451-458`) accepts any single-argument `int(...)` call.
- **Live Repro (4/4 `PASSED`):**
  - `unicodedata.numeric('\u00bd')` -> `PASSED`
  - `sys.float_info.max` -> `PASSED`
  - `ast.parse('1.5').body[0].value.value` -> `PASSED`
  - `Fraction(int(sys.float_info.max), 1)` -> `PASSED`

### F3 (`HIGH`) — BPB Corpus Pin & `run_bpb_study` Rebind Bypasses (`verify/verify_monarch2_fwht_head.py:103-105, 770-822`)
- **Mechanism:** `verify_cuda_scale_tokens` only checks direct `ast.Name` targets on `Assign`/`AnnAssign` (`:815-820`), omits `globals` from `_FORBIDDEN_BPB_SCRIPT_NAMES` (`:103-105`), ignores attribute calls (`globals()[...]`), and allows multiple `def run_bpb_study` definitions (`:781`).
- **Live Repro (3/3 `PASSED` against `verify_cuda_scale_tokens`):**
  - `CORPUS_ID, _unused = ('evil', 0)` (tuple unpacking) -> `PASSED`
  - `globals()['CORPUS_ID'] = 'evil'` -> `PASSED`
  - Appending `def run_bpb_study(): return 'tampered'` -> `PASSED`

### F4 (`MED`) — Sticky-`True` BPB Scale Booleans Accept Post-Assignment Scale Overwrites (`verify/verify_monarch2_fwht_head.py:781-790, 822`)
- **Mechanism:** `has_h256_scale` and `has_inv_sqrt32` latch `True` once any statement in `run_bpb_study` assigns them with matching tokens (`:785-790`), never blocking a subsequent overwrite inside `run_bpb_study`.
- **Live Repro:** Injecting `h256_fp64 = [999]` and `inv_sqrt32 = 999` later inside `run_bpb_study` **`PASSED`** `verify_cuda_scale_tokens`.

### F5 (`MED`) — CUDA Disabled-Code Filter Misses Non-`#if 0` Conditionals & Uses Regex Stripper (`verify/verify_monarch2_fwht_head.py:78-88, 750-759`)
- **Mechanism:** `_C_DISABLED_IF0_RE` (`:79`) matches only `#if 0` / `#if (0)`. Preprocessor conditionals such as `#if 1-1` or `#ifdef NEVER_DEFINED` are left intact; `_C_STRIP_RE` (`:78`) omits raw string literals (`R"(...)"`), line splices, and cross-function matching (`[\s\S]*?`).
- **Live Repro:** Appending `#if 1-1\nfloat fake = 0.0f;\n#endif` and `#ifdef NEVER_DEFINED\nfloat fake2 = 0.0f;\n#endif` to the CUDA kernel source both **`PASSED`** `verify_cuda_scale_tokens`.

### F6 (`MED`) — Compact `5000mAh` Escapes Both Value & Key Energy Guards (`verify/verify_monarch2_fwht_head.py:250-300`)
- **Mechanism:** `mah` requires a non-alphanumeric lookbehind at `:300` and is absent from the number-first unit list at `:266`. (Bare `j=5` also escapes value guard `False`, though blocked as key `True`; `empowerment_score` and `grad_W_q` pass cleanly as values `False`, though flagged as keys `True`—mitigated in receipts by strict key allowlists.)
- **Live Repro:** `is_forbidden_energy_value('5000mAh')` == **`False`** and `is_forbidden_energy_key_name('5000mAh')` == **`False`**.

### F7 (`MED`) — Self-Read Leaf-Only Traversal & Unhandled Closed-Pipe EPIPE (`verify/verify_monarch2_fwht_head.py:1207-1210, 1281-1292`)
- **Mechanism:** `verify_on_disk` reads `Path(__file__)` via leaf-only `_read_regular_bytes_nofollow` (`:1209`) rather than `dir_fd`-anchored traversal, following ancestor symlinks above `verify/` for the verifier itself. Separately, `main()` (`:1273-1292`) catches `Monarch2HeadVerifyError` only around `verify_on_disk`, leaving `sys.stdout.write` / `sys.stderr.write` unguarded.
- **Live Repro:** Closed stdout (`SK_STDOUT_EPIPE`) and closed stderr (`SK_STDERR_EPIPE`) both exit **`RC=120`** with interpreter-flush `BrokenPipeError` / silenced diagnostics.

## 4. Non-Blocking `LOW` Notes & Test-Gap Alignment

1. Workflow `.github/workflows/verify-monarch2-fwht-head.yml:14,:19,:21` uses mutable major tags (`actions/checkout` `v4`, `actions/setup-python` `v5`) on `ubuntu-latest` (permissions `contents: read` at `:9` is minimal).
2. BPB import guard (`:100`) uses a 5-module denylist rather than an allowlist.
3. `_read_rel_bytes_nofollow` opens `repo_root` directly (`:393`), following symlinks above `repo_root` (narrower than header phrasing).
4. Possessive quantifier `\d++` (`:270`) requires Python >= 3.11 (matching CI matrix); doc header claims strict `O(N)` and `91/91` / `52/52` vs actual bounded-backtracking patterns and `97` / `55` assertions in `test_monarch2_fwht_head_r5.py:245`.
5. Negative tests do not yet cover F1–F7 (`type()` alias, `unicodedata`/`sys`/`ast` float escapes, tuple/`globals`/override BPB rebinds, sticky-True scale overwrites, `#if 1-1`/`#ifdef`, `5000mAh`, EPIPE).
