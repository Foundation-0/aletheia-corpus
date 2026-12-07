# External & Deterministic Delta-2 Audit — `Track S159` & External HF Release Stage (`#4065`)

- **Timestamp (UTC):** `2026-11-26T18:47:00Z`
- **Target Workspaces:** `track-s159-holosphere-v4-15m-flagship/` (`8` files) and external HF staging `holosphere-v4-monarch2-sm86-15m/` (`11` files, `19` total)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - External collaborators (disjoint families): `muse-wonder-full-1.0` (`track-s159-holosphere-v4-15m-flagship/`, `9,554 B` after full 19-file workspace timeout) and `hermes v0.23.4` (`-t file --ignore-rules` on `holosphere-v4-monarch2-sm86-15m/`, `8,452 B`)
  - Independent local deterministic & adversarial verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check --strict-ancestors`, `3× -I`, R5 unit suite, `aletheia mutate`, Torch CPU reference probes, and direct Python AST/regex/I/O repros
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited File SHA-256 Manifest (`19` Files)

| Surface | File | SHA-256 |
|---|---|---|
| `track_s159` | `PREREG_S159.md` | `6e14ec9c783cffc422cbe785b137ff75e10fea75fa81956b0318e13ce47accde` |
| `track_s159` | `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `track_s159` | `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` | `cf4f739b8a0ef59d47f2e857fffeabdfd6ad9ac907f073c22210ca2a3780e9d3` |
| `track_s159` | `run_s159_flagship_v4_train_and_export.py` | `d2f7028a677d10adb27fbd4ccc0c2863a0e1fddf19d4b10add654f0fda93b470` |
| `track_s159` | `s159_holosphere_v4_15m_flagship_results.json` | `2323d3734e2c6da7467e3629476c32b31a7abec8f3a3cac1c84e1b5aa71f565c` |
| `track_s159` | `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `track_s159` | `test_s159_r5.py` | `475c66b27fad6a025e38551cb21182b4efc533fc991817164e50aaad78d7c6f0` |
| `track_s159` | `verify_s159_holosphere_v4_15m_flagship.py` | `90d5094c0f989609ed34a42fb8c7b9ce57d13f704ef3d8dc39c330d78af96b40` |
| `hf_stage` | `config.json` | `3dcd938395dbd7083a9aecd7d9745cff813d8e8ce618fd88870bd74d450fc741` |
| `hf_stage` | `modeling_holosphere_v4.py` | `adc799a647bf44c6d58a53e209fbaec48307279b9e2361d18faaaecd53a33d49` |
| `hf_stage` | `model.safetensors` | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| `hf_stage` | `README.md` | `7257b1abf27196f62687cdc7e89d75c358b2e099a385431a30c62293fb97f173` |
| `hf_stage` | `run_e2e_inference.py` | `94032061d3fab781fa40fc1ce71db4ffeffca513124fab701df9dc5c22b17875` |
| `hf_stage` | `verification_receipt.json` | `b59eac61f618271963eaaeaa8f36b01748f482dce2a4d4b9d4cb5edbdd296a15` |
| `hf_stage` | `kernels/holosphere_v3_infer_sm86.cu` | `e491702054a05bad01727ad1378a1eb88419c16d638b11a34f69d2c8d0b5f66e` |
| `hf_stage` | `kernels/holosphere_v4_monarch2_e2e_sm86.cu` | `cfde5389e00048a06a5e551c970d442a80b92ff8a255ad91e98e1ead85abd54c` |
| `hf_stage` | `kernels/holosphere_v4_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `hf_stage` | `kernels/ptxas_v4_head_zero_spill_receipt.json` | `fe87eb307cb9adc91b86099138639e5e489ccb6d2d44cf9c5c287772267d70b2` |
| `hf_stage` | `kernels/razor_abi_4byte_sys.h` | `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c` |

---

## 2. Deterministic, Mutation & Live HF Verification Gates (`PASS` Baseline)

| Gate | Result | Evidence |
|---|---|---|
| `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** | `status: PASS`, `passed: True` on `track-s159-holosphere-v4-15m-flagship` |
| `3× -I` `verify_s159_holosphere_v4_15m_flagship.py --check --require-verdict CONFIRMED --json` | **`PASS`** | Bit-identical stdout SHA-256 `f6a9c3c2554e73ee72cb41471064255bd394603978c05f1e8125187f551ee095` across `-I -B`, `-I -O -B`, `-I -B -W error` |
| `python3 -I -B test_s159_r5.py` | **`PASS`** | `Ran 5 tests in 3.988s` -> `OK` |
| `aletheia mutate` (`verify_s159_...py`, `--max-mutants 0 --workers 6`) | **`PASS`** | `killed = 140`, `survived = 0`, `passed = True` |
| HF `run_e2e_inference.py --verify` & `--weft-rollback-demo` (CPU PyTorch) | **`PASS`** | Both `RC=0`; `syndrome_errors: 0` across `936,960` `[16, 11, 4]` `A_16` blocks (`54` layers); `receipt_sha256_match: true` |
| HF fail-closed controls (live PyTorch probes) | **`VERIFIED`** | `--backend sm86` exits `RC=2` (choices `auto, pytorch`); `tok=260` & `tok=-1` rejected (`INPUT_ID_OUT_OF_RANGE`); Hub `snapshots/<rev>/* -> ../../blobs/*` accepted only when `allow_hf_hub_cache_symlinks=True` while out-of-cache symlinks rejected (`SYMLINK_OUTSIDE_HF_HUB_CACHE`); tampered weights rejected (`MODEL_SAFETENSORS_SHA256_MISMATCH`); `config.json` `1e999` rejected (`CONFIG_SHA256_MISMATCH`); `256..259 == 33,32,35,34` (`max_diff=0.0`) explicitly documented in `hf_stage/README.md:53` & `config.json` |

---

## 3. Confirmed Findings (Cross-Family Review + Live Repro)

1. **[HIGH] `verify_pure_q_ast` bypassed live via `type()` and `.__class__` (`track_s159/verify_s159_holosphere_v4_15m_flagship.py:171,:178,:406-417`):**
   - `type` is absent from `_FORBIDDEN_AST_NAMES` (`:171`) and `__class__` is absent from `_FORBIDDEN_AST_ATTRS` (`:178`), while `Fraction` call enforcement (`:406-417`) inspects only literal `Name`/`Attribute` `"Fraction"`.
   - **Live Repro:** `verify_pure_q_ast("from fractions import Fraction\nx = type(Fraction(1, 1))('1.5')\n")` AND `verify_pure_q_ast("from fractions import Fraction\nx = Fraction(1, 2).__class__('1.5')\n")` both return `None` (`PASSED`).

2. **[HIGH] `json.loads(..., parse_float=None)` bypasses `verify_pure_q_ast` (`track_s159/verify_s159_holosphere_v4_15m_flagship.py:397-405`):**
   - Line `:402` requires only `any(kw.arg == "parse_float" for kw in node.keywords)` without checking that the keyword value is non-`None`.
   - **Live Repro:** `verify_pure_q_ast("import json\nx = json.loads('1.5', parse_float=None)\n")` returns `None` (`PASSED`).

3. **[HIGH] Unhardened self-read and uncaught traceback exits in `verify_on_disk` / `main()` (`track_s159/verify_s159_holosphere_v4_15m_flagship.py:1059,:1109`):**
   - Line `:1059` self-audits via `Path(__file__).resolve().read_text(encoding="utf-8")`: follows symlinks via `.resolve()`, skips `O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, and any byte cap, and introduces TOCTOU relative to the loaded module.
   - Because `main()` (`:1109`) catches only `S159VerifyError`, any `OSError`/`UnicodeDecodeError` in `:1059` (as well as `OSError` at `:286` or `RecursionError` in `contains_any_float`/`:459`, `has_forbidden_energy_claim`/`:500`, or `ast.parse`/`:335`) escapes `main()` as a Python traceback rather than structured `RC=2`.

4. **[MED] Unbounded `fh.read()`, FIFO error code, ancestor symlinks, and missing explicit nesting-depth constant (`track_s159/verify_s159_holosphere_v4_15m_flagship.py:280-308,:1067-1083,:1100`, `hf_stage/modeling_holosphere_v4.py:54-97,:128-144`):**
   - Both `track_s159` `_read_regular_bytes_nofollow` (`:290`) and `hf_stage` `_read_regular_bytes_safe` (`:97`) call unbounded `fh.read()` with no `st_size` or streaming byte cap.
   - `track_s159` `_read_regular_bytes_nofollow` (`:288`) raises `[MISSING_FILE]` instead of `[NOT_REGULAR_FILE]` on a FIFO (`S159VerifyError [MISSING_FILE] my.fifo` observed live), follows grandparent symlinks (`GP_SYMLINK: FOLLOWED` observed live), and re-hashes JSON files at `:1082-1083` after reading at `:1067-1068`.
   - `hf_stage` `_reject_symlink_dir` (`:54-61`) checks only the leaf directory (while `:74-79` calls `.resolve()` on symlinked ancestors of `snapshots/`) and `_loads_strict_json` (`:128-144`) relies implicitly on `RecursionError` (`:141`) without an explicit depth bound.

5. **[MED] Energy regex/key gaps and `PYTHONINTMAXSTRDIGITS=0` test gap (`track_s159/verify_s159_holosphere_v4_15m_flagship.py:194,:205,:217,:224,:497`):**
   - Live repro confirmed value misses on `'wattage: 45'` (`is_forbidden_energy_value -> False`, key check catches it) and `'2.25 A at 20 V'` (`val=False`, `key=False`), alongside false positives on `'empowerment_score'` (`is_forbidden_energy_key_name -> True` via compact substring `'power'` at `:497`), `'100 W/ token'` (`val=True` via `:224`), and `'j'` key (`:194`).
   - `test_s159_r5.py` never executes a subprocess under `PYTHONINTMAXSTRDIGITS=0` / `-X int_max_str_digits=0` to regression-test `_parse_strict_json_int` (`:270-273`).

6. **[MED] `REPORT_S159` lacks the `9`-row infra table and lies outside verified receipts (`track_s159/REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md`, `run_s159_flagship_v4_train_and_export.py:1307,:1311`, `hf_stage/run_e2e_inference.py:100,:117`, `hf_stage/kernels/*`):**
   - While `hf_stage/README.md:81-91` includes the `9`-row Custom Infrastructure Stack table, `track_s159/REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` omits it and is never read/pinned by `verify_on_disk` or `test_s159_r5.py` (while exporter `run_s159...py:1307,:1311` hardcodes `15110144`/`936960`).
   - `hf_stage/run_e2e_inference.py:100` help states `'pytorch' forces PyTorch CPU/CUDA`, while `:117` selects `"cpu"` for `--backend pytorch`; standalone `kernels/ptxas_v4_head_zero_spill_receipt.json` (`cu_sha256` verified matching `c31ec24d...`) lists `"barriers": 1` (allocated hardware barrier resource vs `10` static `__syncthreads()` call sites `:38..:165`), and kernel sources lack device-side token bounds checks (`hf_stage/README.md:57` discloses CLI never invokes `.cu` kernels).

---

## 4. Required Fixes Before Ready

- Block `type`, `__class__` (plus all forbidden dunders/`object.__getattribute__` paths), and `parse_float=None` (plus lambda/identity `parse_float`) in `verify_s159_holosphere_v4_15m_flagship.py:verify_pure_q_ast`, and switch self-audit at `:1059` to hardened `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + byte cap (with `main()` catching `OSError`, `UnicodeDecodeError`, and `RecursionError` to `RC=2`).
- Add bounded `st_size` + streaming byte caps in both `track_s159` (`:280-290`) and `hf_stage/modeling_holosphere_v4.py` (`:97`), return `[NOT_REGULAR_FILE]` for non-regular files/FIFOs (`:288`), check ancestors / eliminate JSON double-read TOCTOU (`:1082-1083`), and add explicit nesting-depth + `PYTHONINTMAXSTRDIGITS=0` subprocess coverage.
- Fix energy misses (`'wattage: 45'` value form, V/A) and false positives (`'empowerment_score'`, `'100 W/ token'` vs `'w/o'` policy alignment), add the `9`-row Custom Infrastructure Stack table to `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md`, and align `run_e2e_inference.py:100` help text with `:117`.
