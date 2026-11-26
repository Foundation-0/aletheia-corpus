# External & Deterministic Delta-2 Audit Report — `AUDIT-OPTIFAB-S153-DELTA2`

- **Audit ID / Queue Item:** `AUDIT-OPTIFAB-S153-DELTA2` (Queue `#10`, `#3994`)
- **Repository / Branch / Commit:** `publish/optifab-biomimetic-historical-mechanics` (`feat/biomimetic-historical-exact-mechanics`, `HEAD = 3224f2d53854d7bc9f64aeb0dca2a361804bebdf`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T17:44:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via `claude 2.1.332` (`--strict-mcp-config --tools "" --permission-mode dontAsk --permission-prompts none --effort low --max-turns 1`, excerpt of `biomimetic_historical_mechanics_audit.py` lines 1-650 and `REPORT.md` -> `CONDITIONAL FAIL` / `NEEDS-FIX`) paired with direct full-file inspection (`:520-780` AST walk), `aletheia audit-check`, `3× -I` isolated verifier parity, R5 unit suite, and live AST/regex/symlink/tamper probes in an isolated `--shared` `/dev/shm` clone (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`5` Study Files)

| File | SHA-256 |
|---|---|
| `studies/biomimetic-historical-exact-mechanics/README.md` | `307b2d4240e0f30867740045178bb8cb789147d7ac763f2eb6c6ce858fee5417` |
| `studies/biomimetic-historical-exact-mechanics/REPORT.md` | `0660a2ff518b807b614f8fb3c46ed91613952cb0d84d62ab1cbbad4e39a10d2c` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py` | `1f85b8a2465e81b7b48ea60b622615e5bf221351701d7c7ca7ed592a45792943` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_certificate.json` | `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` |
| `studies/biomimetic-historical-exact-mechanics/test_biomimetic_historical_mechanics_r5.py` | `9f81cafb5516dfd7a68e54c305db2d10b4fda59b31a95677ec8618be7715dce2` |

---

## 2. Deterministic, Security, & Hygiene Checks

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `biomimetic_historical_mechanics_audit.py --check studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_certificate.json` produced bit-identical JSON across all 3 runs (`SHA-256 = 13f5289f8ad6310624fcd6eaacc71520b5361260a8bb8fce1bea0c1e26185438`, `status: PASS`, `all_gates_passed: true`, `certificate_sha256 = 4f80fea31d4ca9a52924378510e12773abb2fcd7597cdf14ddd650425cda2876`).
- **Tests:** `python3 -I -B studies/biomimetic-historical-exact-mechanics/test_biomimetic_historical_mechanics_r5.py`: `Ran 4 tests in 9.324s — OK`.
- **Hygiene & Safety Scan (`aletheia audit-check studies/biomimetic-historical-exact-mechanics --safety-scan`):** `PASS` (`leak_count = 0`, `safety_findings_count = 0`).
- **Hardened Negative Controls (Verified Failing Closed at `RC=2`):**
  - Mismatched `--expected-source-sha256`: `RC=2` (`[SOURCE_SHA_MISMATCH]`)
  - Symlinked certificate JSON: `RC=2` (`[READ_ERR] Too many levels of symbolic links` via `os.O_NOFOLLOW`)
  - `4400`-digit integer JSON tamper: `RC=2` (`[INT_DIGIT_LIMIT]`)
  - ReDoS stress input (`'1' + '.'*8000 + 'x'`): `is_forbidden_energy_value` finished in **`0.0057s`** (`False`).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): `is_forbidden_energy_value` Value Misses & False Positives
- **Location:** `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py:207-219, :309-314`
- **Details & Live Reproduction:** While `is_forbidden_energy_key` rejected `'forty-five watts'`, `'energy: 12'`, `'rapl_uj'`, and `'nvml_power'`, **`is_forbidden_energy_value` returned `False` (missed) on all four strings** because:
  1. Spelled-out numerals (`'forty-five watts'`) match neither `_NUM` nor the whole-string unit branch (`:212`).
  2. `'energy: 12'` uses `energy`, which is absent from `_UNIT` (`:204`).
  3. Underscore-joined `'rapl_uj'` and `'nvml_power'` defeat `\b` word boundaries (`:216-217`).
  4. Conversely, `is_forbidden_energy_value` returned **`True` (false positive)** on benign `'j = 3'` (`:210`) and `'3 w/o pinning'` (`:209` `(?!/\s)` misses `w/o`). Also `FORBIDDEN_KEY_TOKENS` (`:231-260`) misses concatenated key tokens (`milliwatts_avg`, `kilojoules`, `powerdraw`, `wattage`).

### Finding 2 (MED): `audit_source_zero_float_ast` Allows Float Modules/Formatting/Aliases
- **Location:** `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py:545-725`
- **Details & Live Reproduction (`audit_source_zero_float_ast(src + "\n" + snippet, raise_on_violation=True)`):**
  - `mod_fmt` (`x = '%f' % 1`): `ALLOWED`
  - `format_fn` (`x = format(1, '.3f')`): `ALLOWED`
  - `time_mod` (`import time; x = time.time()`): `ALLOWED`
  - `random_mod` (`import random; x = random.random()`): `ALLOWED`
  - `type_call` (`x = type(Fraction(1, 2))(1, 2)`): `ALLOWED` (`type` is absent from `_FORBIDDEN_CALLS`/`_FORBIDDEN_NAMES`)
  - `floordiv` (`x = 1 // 2`): `ALLOWED` (`__floordiv__`/`divmod` also unblocked)
  - Note: `:589` & `:695-696` also exempt any `.Fraction(num, den)` call expression (not strictly `fractions.Fraction`), and raw `json.loads("1.5")` without `parse_float` is unblocked (`json` is allowed). `C.Fraction(1, 2)` with an attribute assignment fails at `:682` (`[AST_UNSAFE_FRACTION]`).

### Finding 3 (MED): `REPORT.md` Numerical Narrative & Inertia Comparand Gaps
- **Location:** `studies/biomimetic-historical-exact-mechanics/REPORT.md` (`U1`–`U5` summary & body)
- **Details (`claude 2.1.332` arithmetic cross-check passes on $K^3$, Belanger, LODF, Tailorbird `55/49`, Dougong `96/1` & `2/3`, Casarabe/orb `beta_1=12`, Gier `(10,0,1)`):**
  1. Executive summary states `"five biomimetic geometries against six global-historical..."`, whereas the body discusses 6 biomimetic systems (`beaver, orb web, ant/termite, tailorbird, Euplectella, auxetic H_8`) and 7 historical systems (`Petra, Gier/Lyon, Machu Picchu, Tipon, Casarabe, Upano, Dougong`).
  2. `Tipon` is named in the `U1` module docstring (`biomimetic_historical_mechanics_audit.py:11`) but omitted from `REPORT.md` section `U1`.
  3. `"equal-order Sylvester inertia non-congruence"` compares compressed-cable buckling `(0, 7, 0)` (order 7) and `H_8` `(4, 4, 0)` (order 8) without explicitly naming each system's equal-order passive comparand alongside it. (Also the `U1` choke/piping witness lists only `> 500 -> true` rather than citing the exact rational ratio.)
