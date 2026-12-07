# External & Deterministic Delta Audit — `silikernels` `H19D` Folded-FWHT SMEM Canary (`PR #12` / `#3976`)

- **Queue ID / Board Ref:** `#3976` (Queue `#3`, `AUDIT-SILIKERNELS-PR12-R2-DELTA`)
- **Commit / Branch:** `publish/silikernels-h19d-smem-canary` (`b58e15dc857885d1b944709cbc34270e7da007ce`, clean merge-tree with `origin/main`, `SK12 MERGE_RC=0`)
- **External Reviewer:** `grok 1.0.92` (`grok-4.7-build-fast`, low reasoning, read-only `read_file,grep,list_dir`)
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Inventory (`6` Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-smem-canary-folded-fwht.yml` | `76363501fde7b5cca7ab7578b691e501a2604caeaf1be44658ceaf0713dcd31d` |
| `cuda/sm86/README_SMEM_CANARY_FOLDED_FWHT.md` | `071fb23f79dc5e06c73ed9d0836dffd364702b6dc821b1fbda6a13c99a21875d` |
| `cuda/sm86/run_smem_canary_folded_fwht_bpb_study.py` | `2f31cba742b52a0af6741e569da5b8b3109b7ec753e3e19d10153ea00c4b50f2` |
| `receipts/smem_canary_folded_fwht_results.json` | `36953f904f68517423bf897457b304582a0ccf5b87975455b7a7f82f388efb8f` |
| `verify/test_smem_canary_folded_fwht_r5.py` | `ed4a845a4aedf6114ac2ceeb9239dce303a49af5a8c9b4ea0eb6d6b8dbf2c8bf` |
| `verify/verify_smem_canary_folded_fwht.py` | `156e12e1d0fb0fe7f00a75462d346ed7e2ae5cc1445fdce2a152f96cba9a5fe3` |

---

## 2. Deterministic & Adversarial Checks Executed

| Check | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **PASS** | `SK12 MERGE_RC=0` |
| `aletheia audit-check . --safety-scan --json` | **PASS** | `passed=true`, `leak_count=0`, `safety_findings_count=0` |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --json` | **PASS** | Identical stdout SHA-256 `9a2297c392a6d88cb6d5a5ac0c913eadd281bb0b496242ee1fddd070371df79a` |
| `verify/test_smem_canary_folded_fwht_r5.py` | **PASS** | `Ran 5 tests in 1.946s OK` |
| `aletheia mutate verify/verify_smem_canary_folded_fwht.py` | **PASS** | `160/160` killed (`100.0%`, both default & `--guards require_ok`, `0` survived, `null_mutant: passed`, `truncated: false`) |
| Whole-file AST `BoolOp` flip sweep | **PASS** | `71/71` killed (`100.0%`, `0` survived) |
| Live adversarial probes (ReDoS / energy regex / symlink / 4400-digit int) | **FAIL** | See blocking findings below |

---

## 3. Blocking Findings (Live-Reproduced & External Verified)

1. **[HIGH] Quadratic ReDoS in `_FORBIDDEN_ENERGY_VALUE_RE` (`verify/verify_smem_canary_folded_fwht.py:202-220, :400-402`):**
   - `_ENERGY_NUM` uses `\d[\d.,]*`, causing quadratic backtracking across unmatched digit/dot runs:
   - Live repro: `is_forbidden_energy_value("1" * 8000)` took **`8.6410s`**; `is_forbidden_energy_value("1." * 3000)` took **`4.7626s`**.
2. **[HIGH] False Positives & Misses in Energy Guard (`verify/verify_smem_canary_folded_fwht.py:203-218`):**
   - Live repro false positives (`True`): `'j = 3'` -> **`True`**, `'3 w/o pinning'` -> **`True`**.
   - Live repro misses (`False`): `'forty-five watts'` -> **`False`**, `'energy: 12'` -> **`False`**. (`'nvml_power'` -> `True`.)
   - `verify/test_smem_canary_folded_fwht_r5.py:114-147` omits all four shapes (`j = 3`, `3 w/o pinning`, `forty-five watts`, `energy: 12`).
3. **[HIGH] Symlinks Followed on Receipt & Hashed Inputs (`verify/verify_smem_canary_folded_fwht.py:273-274, :343-345`):**
   - Live repro: replacing `receipts/smem_canary_folded_fwht_results.json` with a symlink returned **`SK12_R2 sym RC=0`** (no `lstat`/`S_ISLNK`/`O_NOFOLLOW` rejection; `Path.is_file()` and `.open()`/`.read_bytes()` dereference symlinks on both receipts and `sha256_file` inputs).
4. **[HIGH] Unhandled `ValueError` Traceback on >4300-Digit JSON Integer (`verify/verify_smem_canary_folded_fwht.py:275-281, :358-361, :1018`):**
   - Live repro: injecting a `4400`-digit integer into `receipts/smem_canary_folded_fwht_results.json` exited **`SK12_R2 big4400 RC=1`** with an unhandled `ValueError` (`...Exceeds the limit (4300 digits) for integer string conversion...`) instead of structured fail-closed `SmemCanaryVerifyError` / `RC=2`.
5. **[MED] Pure-Q AST Guard Escape Vectors (`verify/verify_smem_canary_folded_fwht.py:178-186, :287-327, :958` — via `grok 1.0.92`):**
   - `__getattribute__` is absent from `_FORBIDDEN_AST_ATTRS` (`:178-186`), permitting `(1).__getattribute__("__truediv__")(2)`; `json`, `struct`, `array` are not disallowed imports (`json.loads("1.5")`, `struct.unpack("d", ...)`); and `Fraction(str)` check (`:316-327`) only matches direct name/attribute `Fraction` (bypassed by `Q = Fraction; Q("1/2")` or `[Fraction][0]("1/2")`).

---

## 4. Required Fixes Before Ready

- Anchor `_ENERGY_NUM` without overlapping `[\d.,]*` quantifiers (preventing quadratic ReDoS so 8k inputs complete in `<5 ms`), drop bare ambiguous single-letter `j = <n>` / Fix `w/o` negative lookahead vs `w/` while catching spelled quantities (`forty-five watts`) and `energy: <num>`.
- Refuse symlinks/non-regular files via `O_NOFOLLOW`/`lstat`/`S_ISREG` across all JSON and hashed source/CUDA/script reads (`sha256_file`), and catch `ValueError` from integer-string limits (both `json.loads` and `int(...)` / >1024-digit guard) as structured `SmemCanaryVerifyError` (`RC=2`, zero tracebacks).
- Close AST escapes (`__getattribute__`/`__getattr__`/`__class__`, `Fraction` alias tracking, `json`/`struct`/`array`) and add negative R5 tests for ReDoS, symlinks, `4400`-digit integers, `j = 3`, `3 w/o pinning`, `forty-five watts`, and `energy: 12`.
