# External & Deterministic Delta Audit — `aletheia` `S151` Multimodal Historical Interposition (`PR #124` / `#3981`)

- **Queue ID / Board Ref:** `#3981` (Queue `#2`, `AUDIT-ALETHEIA-PR124-R2-DELTA`)
- **Commit / Branch:** `publish/aletheia-s151-multimodal-interposition` (`4a1620e64c348be0dc3d82cb6afa67565bccb4d1`, clean merge-tree with `origin/main`, `PR124 MERGE_RC=0`)
- **External Reviewer:** `grok 1.0.92` (`grok-4.7-build-fast`, low reasoning, read-only `read_file,grep,list_dir`)
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Inventory (`4` Files)

| File | SHA-256 |
|---|---|
| `studies/multimodal_historical_interposition/README.md` | `b2a30bbc460ec49f002a862c58a63cd4750a39699f50d724b8207351f04511a4` |
| `studies/multimodal_historical_interposition/REPORT.md` | `4ffc0874a7e5b42068362214358f56f7a445c4097399cc82130effd3def33868` |
| `studies/multimodal_historical_interposition/verify_multimodal_interposition.py` | `e0a4f87600b84257f05ff5f1109da8d7df7a358e603e3e9c5b4d1591752ce207` |
| `tests/test_study_multimodal_historical_interposition.py` | `d7c68dfd6708357a92df97da096a2ac7df0f30da579cba9facd23a648f84a707` |

---

## 2. Deterministic & Mutation Verification Executed

| Check | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **PASS** | `PR124 MERGE_RC=0` |
| `aletheia audit-check studies/multimodal_historical_interposition --safety-scan --json` | **PASS** | `passed=true`, `status="PASS"`, `leak_count=0`, `safety_findings_count=0` |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check-bundle` | **PASS** | Identical stdout SHA-256 `71ee3aefeabb2cbdc1fcd320df5a8b8d34436fa9c927c726615205df90824d4a` |
| `3× -I` parity `--check studies/multimodal_historical_interposition/open_room_interposition_results.json` | **PASS** | Identical stdout SHA-256 `302b6e16097de9562043b75f888762ebcc2c460e2534191f326e396e0727ddde` |
| `tests/test_study_multimodal_historical_interposition.py` | **PASS** | `Ran 11 tests in 2.352s OK` |
| `aletheia mutate verify_multimodal_interposition.py` | **PASS** | `156/156` killed (`100.0%`, both default & `--guards require_ok`, `0` survived, `null_mutant: passed`, `truncated: false`) |
| Whole-file AST `BoolOp` flip sweep | **PASS** | `57/57` killed (`100.0%`, `0` survived) |
| Live adversarial probes (ReDoS / energy regex / symlinks / AST escapes) | **FAIL** | See blocking findings below (`big4400` exits `RC=2`) |

---

## 3. Blocking Findings (Live-Reproduced & External Verified)

1. **[HIGH] Quadratic ReDoS in `is_forbidden_energy_value` (`studies/multimodal_historical_interposition/verify_multimodal_interposition.py:132-145`):**
   - Live repro: `is_forbidden_energy_value("1" * 8000)` took **`10.5558s`**.
2. **[HIGH] Energy Filter Misses & False Positives (`verify_multimodal_interposition.py:135-145, :271-274`):**
   - Live repro misses (`False`): `'J/token'` -> **`False`**, `'forty-five watts'` -> **`False`**, `'energy: 12'` -> **`False`**, `'nvml_power'` -> **`False`** (bare `_UNIT` `j`/`w` omitted from per-token clause `:142`; spelled words omitted from `_NUM`; `_UNIT` lacks `energy` + colon/num; underscore prevents `\bpower\b`).
   - Live repro false positives (`True`): `'j = 3'` -> **`True`**, `'3 w/o pinning'` -> **`True`** (`(?!/\s)` allows `w/o` to match `3 w`).
3. **[HIGH] Symlinks Dereferenced on Both `--check` and `--check-bundle` (`verify_multimodal_interposition.py:1047-1051, :1084-1096`):**
   - `check_results_file` and `check_study_bundle` call `Path.read_bytes()` with no `O_NOFOLLOW`, `O_NONBLOCK`, `lstat`/`S_ISREG`, or size cap.
   - Live repro: replacing `open_room_interposition_results.json` with a symlink under `--check` returned **`RC=0`**, and replacing `ANALYSIS_PLAN.md` with a symlink under `--check-bundle` returned **`RC=0`**.
4. **[HIGH] Multiple `audit_exact_operators_ast` Escapes Returning All-`True` Dict (`verify_multimodal_interposition.py:98-128, :307-377, :1084`):**
   - Live repro on `EXACT_OPERATOR_FUNCS[0]` (`_int_gcd`): inserting any of the following returned the all-`True` dict (`{'zero_float_literals': True, 'zero_ast_div': True, 'zero_ast_pow': True, 'zero_unsafe_fraction_calls': True, 'zero_transcendental_calls': True}`):
     - `(1).__truediv__(2)` -> **ALLOWED**
     - `(1).__getattribute__('__truediv__')(2)` -> **ALLOWED**
     - `g = Fraction; g('0.5')` -> **ALLOWED**
     - `import ctypes` -> **ALLOWED**
     - `1 // 2` (`ast.FloorDiv`) -> **ALLOWED**
     - `f'{1:.3f}'` (`ast.FormattedValue.format_spec`) -> **ALLOWED**
5. **[MED] Structural/Semantic Witness Gaps (`grok 1.0.92`, `verify_multimodal_interposition.py:601-610, :697-708`):**
   - Haynsworth/Hermitian inertia check verifies componentwise addition of stored triples and `in_f[2] == 0` with `exact_q_haynsworth_inertia_additivity is True` echoed, without checking non-negativity or invariant sum or recomputing a quadratic form; Panini compression checks summary counts (`n_tg * n_sp`) rather than decoding/checking the bitset. (`exact_nearest_tet_step_z:516-519` also allows `k_lo + k_hi` up to `2 * MAX_POWER_EXP` if `n_tet = MAX_POWER_EXP`, though current bundle witnesses use `53` and `12`.)

---

## 4. Required Fixes Before Ready

- Harden JSON and bundle reads (`ANALYSIS_PLAN.md`, `open_room_interposition_results.json`, `--check` targets) with `os.open(..., O_RDONLY | O_NOFOLLOW | O_NONBLOCK)` + `fstat`/`S_ISREG` + byte cap (refusing final-component and ancestor symlinks + FIFOs fail-closed with `RC=2`).
- Rewrite `ENERGY_VALUE_RE` without overlapping quantifiers (fixing the `10.5558s` ReDoS), drop bare `j = <n>` & `3 w/o` false positives, and catch `J/token`, `W/token`, `forty-five watts`, `energy: 12`, and `nvml_power` (plus matching R5 tests).
- Replace denylist gaps in `audit_exact_operators_ast` with allowlist AST enforcement banning `ast.FloorDiv`, `format_spec`, `import` outside allowlist (blocking `ctypes`), dunder calls (`__truediv__`, `__pow__`, `__getattribute__`), and `Fraction` aliasing (`g = Fraction; g('0.5')`), and tighten Haynsworth/Panini witness verification & negative tests.
