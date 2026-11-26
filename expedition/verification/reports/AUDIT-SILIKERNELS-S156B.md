# External & Deterministic Audit — `Moissanite-Labs/silikernels` `S156b` (`cfd0167f`)

- **Target Repository:** `Moissanite-Labs/silikernels` (`isPrivate == false`, branch `feat/monarch2-fwht-head`, commit `cfd0167f093a1ea038f93774042b56c18c9fd8dd`)
- **Provenance:** Dual read-only external audits (`grok 1.0.92` `grok-4.7-build-fast` on CUDA/headers + `claude 2.1.332` `sonnet` on verifier/receipts) paired with isolated `/dev/shm` `3× -I` `--check` & R5 tests, `aletheia audit-check`, `aletheia mutate`, whole-file `ast.BoolOp` inversion, and live Python reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Bundle SHA-256 Manifest (`cfd0167f093a`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `.github/workflows/verify-monarch2-fwht-head.yml` | 84 | 3323 | `39be188d4756948145998a40ee11c43d1da186654d573b91b291129fb2a4adb6` |
| `cuda/sm86/README_MONARCH2_FWHT_HEAD.md` | 54 | 6599 | `cd4e829550424f74836026a0a661436997721045bed5b2d9c8bae6e56466963b` |
| `cuda/sm86/holosphere_monarch2_fwht_head.mk` | 44 | 1848 | `f256a3115478e94a21ce51a2b0ad24818d1ed36ddbc8b10ce682ce9b704c7861` |
| `cuda/sm86/holosphere_monarch2_fwht_head_bench.cu` | 313 | 13542 | `80a0bcdc0f43106282cff33ce77af9feb84470d93805277100c40645ec0c8d8e` |
| `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu` | 274 | 10027 | `eb8a6e5a7ca5f4e5974b27a094a296b894ffc4718084a1d62bb9766a0a10ebc6` |
| `receipts/monarch2_fwht_head_ptxas_receipt.json` | 55 | 1899 | `1311ffcfacd97ab6b0d06a0a8ff2691a8d099afff8bc1054f811177d3eaaa3e7` |
| `receipts/monarch2_fwht_head_results.json` | 275 | 10503 | `9505122567efafde555fc36d43494d5e0777192ac440fd935fe86af5a351988f` |
| `verify/test_monarch2_fwht_head_r5.py` | 436 | 28234 | `6e4f947a4f48d46fee847f1c0c10183e8be8299c7e626ceb23345320d0391ef2` |
| `verify/verify_monarch2_fwht_head.py` | 826 | 38573 | `b8c1b1b8ee8d4a20f352ccffb1f7c43d8ad9e87727d78846e855039610a99c98` |

- **Total Audited Target:** `2,361` lines / `114,548` bytes (`9` files).

---

## 2. Verified Checks & Disproved External Claims

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--check` (`PASS`, `CONFIRMED`, `result_sha256 = f350ee43...`) and R5 suite passed **×3**.
- **Static & Hygiene Gate:** `aletheia audit-check` returned `PASS` (`clean: true`, `finding_count: 0`).
- **Exhaustive Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` on `verify/verify_monarch2_fwht_head.py`: **`152 / 152 = 100.0%` KILLED** (`0` survivors, `null_mutant: "passed"`, `truncated: false`).
  - Whole-file `ast.BoolOp` inversion on `verify/verify_monarch2_fwht_head.py`: **`48 / 48 = 100.0%` KILLED** (`0` survivors).
- **CUDA Shared-Memory & Barrier Audit:** Confirmed race-free CTA shared-memory indexing (`warp_id < 8` fences, disjoint `B*` slices, bank-conflict-free warp/Monarch/bent4 swizzles, zero `cp.async` races, exact head byte counts `514 / 2,560 / 8,704 / 16,896` B).
- **External False-Positive Claims Disproved Live:**
  - Resigning `verdict = "FALSIFIED"` in `monarch2_fwht_head_results.json` **does fail closed** (`RC=2`, `{"code": "RESULTS_VERDICT_MISMATCH", "message": "expected=CONFIRMED", "status": "ERROR"}`) even without `--require-verdict` (`verify/verify_monarch2_fwht_head.py:753-759`).
  - `parse_q("1/0")` **fails closed** (`Monarch2HeadVerifyError [BAD_RATIONAL]`), `NaN` JSON **fails closed** (`RC=2`, `NON_FINITE_JSON`), and `(2).__pow__(-1)` / `pow(2, -1)` / `from fractions import Fraction as F` are all blocked by `verify_pure_q_ast`.

---

## 3. Blocking Findings (Live-Reproduced & Code-Verified)

### Finding 1 (HIGH/MED): `bent4` Kernel Scaling (`1/sqrt(32)`) vs. Orthonormal `1/16` Documentation & Unbound `.cu` Scaling in Python Oracle
- **Locations:** `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu:4, 14-15, 48, 86`; `cuda/sm86/holosphere_monarch2_fwht_head_bench.cu:58`; `verify/verify_monarch2_fwht_head.py:460-491`
- **Details:** While `fwht256_plain` scales by orthonormal `0.0625f` (`1/16`, preserving `||y||_2^2 = ||u||_2^2`), both `holosphere_monarch2_fwht_head_sm86.cu:86` and `holosphere_monarch2_fwht_head_bench.cu:58` scale `bent4` by `0.17677669529663688f` (`1/sqrt(32)` — the per-warp 32-element scaling without an outer `1/sqrt(8)` factor), yielding `sum y^2 = 8 * sum u^2` rather than orthonormal `1/16`. Meanwhile, the Python oracle checks unscaled Parseval `sum y^2 == 256 * sum u^2` on a single input vector without binding or verifying the `.cu` scale constant or explicit `1/sqrt(32)` convention.
- **Required Fix:** Align docstring/README scaling specification with the kernel (`1/sqrt(32)` vs orthonormal `1/16` — if `1/sqrt(32)` is intentional logit gain matching PyTorch eval, document `8 * ||u||_2^2` norm explicitly rather than "orthonormal", or update kernel + receipt + benchmark to `0.0625f`), and strengthen the oracle with `.cu` constant binding and sign-sensitive / multi-vector checks.

### Finding 2 (MED): Uncaught 4400-Digit Integer `ValueError` Traceback (`RC=1`) on `--check` JSON Ingestion
- **Location:** `verify/verify_monarch2_fwht_head.py` (`load_strict_canonical_json`, `main`)
- **Live Reproduction:** Writing a formatted JSON receipt containing a 4,400-digit integer into a temporary copy of `receipts/monarch2_fwht_head_results.json` and running `verify_monarch2_fwht_head.py --check --repo-root <dir>` crashed with **`RC=1` and an uncaught `ValueError` traceback** instead of structured `RC=2` fail-closed JSON output.

### Finding 3 (MED/LOW): `verify_pure_q_ast` Bypassable via Local `Fraction` Alias, `*args`, `//`, & F-String Formatting + Provenance Polish
- **Locations:** `verify/verify_monarch2_fwht_head.py:257-297, 628-631`
- **Live Reproduction:** Calling `verify_pure_q_ast` passed all `4/4` snippets without error:
  - `from fractions import Fraction\nF = Fraction\nx = F('0.5')`
  - `from fractions import Fraction\na=(1,); b=2\nx=Fraction(*a, b)`
  - `x = 1 // 2` (`ast.FloorDiv` / `ast.Mod` un-gated)
  - `x = f'{1:.3f}'`
- **Additional Polish Items:** Enforce `is_strict_int` on `eval_chunks`, `seq_len`, `batch_size`, and `steps_per_seed` (`:629, 631`); verify `.cu` scale tokens and record `ptxas` compilation provenance (`ptxas` log / cubin hash or explicit self-attestation wording).
