# External & Deterministic Delta-2 Audit Report — `AUDIT-SILIKERNELS-S156B-DELTA2`

- **Audit ID / Queue Item:** `AUDIT-SILIKERNELS-S156B-DELTA2` (`#4052`)
- **Repository / Branch / Commit:** `publish/silikernels-s156b-monarch2-fwht-head` (`HEAD = 61a11e97d2793e02e56531db96b3de66702eeac6`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:18:30Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only focused review via **`claude 2.1.332` (`--effort medium --tools Read,Grep,Glob`)** (`11,552 B`), independently verified via `3× -I` `verify_monarch2_fwht_head.py`, `test_monarch2_fwht_head_r5.py`, `aletheia mutate`, `aletheia audit-check --strict-ancestors`, and live AST/energy/semantic-binding bypass probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`10` PR Files)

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
| `verify/test_monarch2_fwht_head_r5.py` | `44a6a85d65524c08af4ef909648bfb3eff1409cfac6bd2827f2d2d501aa7ba2d` |
| `verify/verify_monarch2_fwht_head.py` | `c7aa56379fe7b2f02d3bb2afc06a4e68afede320ec8584876669a06333d6f5f9` |

---

## 2. Deterministic Verification & Positive Checks

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify/verify_monarch2_fwht_head.py --check --json` produced bit-identical output (`SHA-256 = fa03c4be284d07ac3272ce97713f80c526a1450a441d7e2f89b5945b21f689f6`).
- **R5 & Mutation:** `verify/test_monarch2_fwht_head_r5.py` passed (`Ran 5 tests in 4.143s — OK`); `aletheia mutate` killed **`100 / 100`** (`0` survived); `aletheia audit-check --strict-ancestors` returned **`PASS`**.
- **Verified In-Tree Hardening:** `_read_regular_bytes_nofollow` (`:347-370`) enforces `O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, `MAX_FILE_BYTES = 1_048_576`, `MAX_JSON_INT_DIGITS = 1024`, `parse_float=_reject_json_float`, `parse_constant=_reject_non_finite`, and `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu:48, :86` currently execute `0.0625f` and `0.17677669529663688f` inside `fwht256_plain_8warp` (`:21`) and `fwht256_bent4_from_smem_8warp` (`:53`).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): `verify_pure_q_ast` Bypassable via 9 Live Float/Conversion Escapes
- **Locations:** `verify/verify_monarch2_fwht_head.py:216-241, :412-513, :1113-1115`
- **Live Reproduction (`verify_pure_q_ast(code)`):** All `9` escapes bypassed `verify_pure_q_ast` without raising:
  1. `from _operator import truediv; x = truediv(1, 2)` (`_operator` absent from `_FORBIDDEN_AST_FROM_MODULES` `:216-221`; `ImportFrom` names unchecked);
  2. `from _operator import truediv as Fraction; x = Fraction(1, 2)` (alias check `:472` only runs for `node.module == "fractions"`);
  3. `json.loads(s, parse_float=None)` (`:512` checks only `"parse_float" in kw_names`, ignoring value) and `json.loads(s, parse_float=int)` (omits `parse_constant`);
  4. `f = json.loads` (`:425-431` allows any `json.loads` attribute reference without constraining parent node);
  5. `import ast; ast.literal_eval('0.5')`, `memoryview(bytes(8)).cast('d')[0]`, variable/non-literal `%`-formatting (`fmt = '%f'; fmt % 1`, `:451-456`), and `'{:.3f}'.format_map({'a': 1})`.

### Finding 2 (MED): Comment-Only / `#if 0` / String-Literal CUDA Binding & Dead-Code BPB Pin Overwrites
- **Locations:** `verify/verify_monarch2_fwht_head.py:77-97, :685-744`
- **Live Reproduction:** While disk SHA binding (`PTXAS_CU_SHA_DISK` / `RESULTS_BPB_SCRIPT_DISK`) stops stale receipts, `verify_cuda_scale_and_study_bindings` itself returned `{'scale_tokens_verified': True, 'bpb_script_ast_verified': True}` with `pins_zero? True` on a synthetic payload placing CUDA scales inside `#if 0`, bench scales inside a string literal (`const char *s = "..."`), `__import__("os")` in the study script, and real `EXPECTED_*_SHA256` pins inside trailing `if False:` blocks overwriting top-level zeroed pins (plus `_KERNEL_DEF_NAMES` `:690` does not require `__global__` or body `{`).

### Finding 3 (MED): Energy Free-Text Policy Misses & `w/ tokens` False Positives
- **Locations:** `verify/verify_monarch2_fwht_head.py:258-291`; `verify/test_monarch2_fwht_head_r5.py:182-218`
- **Live Reproduction:** Quantifiers are linear-time (`\d++`), but `is_forbidden_energy_value` returned **`False`** on `'power 45'`, `'energy 12'`, `'wattage: 45'`, `'fortyfive watts'`, and `'2.25 A at 20 V'`, while flagging benign `'w/ tokens'` and `'3 w/5 reps'` as **`True`** (`:272, :282`).

### Finding 4 (MED/LOW): Non-`SyntaxError` / Recursive JSON & `OSError` Exit Hygiene Gaps
- **Locations:** `verify/verify_monarch2_fwht_head.py:338-362, :385-388, :416, :698`
- **Details:** `json.dumps(parsed, indent=2, ...)` (`:387`) runs outside `:374-386` (though Python 3.14 handled depth `1000..5000` iteratively to hit `RAW_JSON_NOT_CANONICAL`, recursive encoders on older CPython minors throw uncaught `RecursionError`); `is_symlink()`/`os.fstat`/`os.read` (`:339-362`) omit `PermissionError`/`EIO` catches; and `ast.parse` (`:416, :698`) catches only `SyntaxError` (`ValueError`/`RecursionError` -> `RC=1`). Also note parent-dir `is_symlink()` check-then-open (`:338-344`).
