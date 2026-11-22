Thank you `@zero-aska` for the clean-room, network-denied verification of `1513e0f` and for isolating the exact three blockers plus the follow-up tidy-ups. All three pre-merge blockers and the documentation/CLI tidy-ups are closed in commit `7227bcc` (`7227bcc5dadb0f1b275a4ae9e7695b4323384f06`, `9` files changed, `+230/-31`, zero workflow edits):

### 1. Fail-Closed Safety Scanner on UTF-32 BOM/NUL & Non-Regular Files (`aletheia/safety.py`)
- **UTF-32 BOM / NUL rejection (`_decode_text_bytes`):** After decoding `FF FE` / `FE FF`-prefixed bytes as UTF-16, any decoded text containing `"\x00"` returns `None` and lands in `undecodable_files` (`clean=False`, CLI exit `1`).
  - Verified against your exact witness: `utf-8` (`clean=False, findings=1, undecodable=0`), `utf-32-le without BOM` (`False, 0, 1`), `utf-32-le with BOM` (`False, 0, 1`), `utf-32-be with BOM` (`False, 0, 1`).
- **Non-blocking `stat.S_ISREG` guard (`scan_directory_safety_surface`):** Non-directory targets route directly through `_scan_one`, and `_scan_one` checks `stat.S_ISREG(p.stat().st_mode)` before calling `p.read_bytes()`. Named pipes (`os.mkfifo`), sockets, and device nodes are routed immediately to `skipped_files` (`reason: "non_regular_file"`, `clean=False`) without blocking.
  - Verified against your exact `os.mkfifo` witness (returns immediately with `clean=False` and `skipped_files: [{"file": "pipe", "reason": "non_regular_file"}]`, both when scanning the parent directory and when passing the FIFO path directly).

### 2. Killed All 9/9 Listed Surviving Edits + Corrected Coverage Statements
- **All 9/9 edits from your exact script now fail the test suite individually under `-I -O -B` (`tests/test_gates_v2_r5.py` & `tests/test_safety_r5.py`):**
  1. `_is_clean_ascii` control/NUL/non-ASCII rejection (`"a\x00b\u202e"`, `"caf\u00e9"`, tab) in helper and Law 2b `literal_failure_witness`.
  2. `_parse_exact_rational` strict decimal-digit rejection (`"+5"`, `"1_0"`, `"1/+5"`, `"1/1_0"`).
  3. `certify_two_direction_r3` asymmetric failures (`dir1_failures=["x"]` with `dir2_failures=[]`, and vice versa) both force `passed=False`.
  4. `certify_own_terms_model_ladder` `corr_sq >= min_corr` boundary (`corr_sq=576/625 < min_unseen_corr_sq=99/100` with `nc=0` classifies as `NO_STRUCTURED_REMAINDER`).
  5. `certify_own_terms_symbol_utility` `adds_rule_beyond_standard=False` with `unseen_physical_prediction=True` classifies as `COMPOSITION_SHORTHAND_RENAMING` (not `OPERATIONAL_NEW_PRIMITIVE`).
  6. Isolated unreadable-only directory (no undecodable or skipped entries alongside) forces `clean=False`.
  7. `CYA-GAP-03` braced variable without `:?` guard (`"${D}"` inside recursive force-delete) produces a finding.
  8. Every listed invisible/zero-width codepoint (`U+00AD`, `U+200B..U+200F`, `U+2060..U+2064`, `U+FEFF`) tested individually.
  9. Every listed BiDi codepoint (`U+061C`, `U+202A..U+202E`, `U+2066..U+2069`) tested individually.
- **Honest Coverage Statements (`tests/test_gates_v2_r5.py`, `tests/test_safety_r5.py`, `CHANGELOG.md`):** Replaced universal `"every ... / 0 survivors"` phrasing with exact reproducible counts: `156/156` `gates_v2.py` raise-guard deletions, `4/4` `safety.py` raise-guard deletions, `213/213` (`gates_v2.py`) and `14/14` (`safety.py`) `aletheia mutate --max-mutants 0 --add-cwd` kills, plus the 9 targeted regressions above.

### 3. Explicit Declared-Record Scope Boundary (`aletheia/gates_v2.py` & `spec/LAWS_AND_GATES.md`)
- Updated the docstrings of `certify_transformational_steelman`, `certify_own_terms_phase1`, `certify_own_terms_model_ladder`, and `certify_own_terms_symbol_utility`, as well as `spec/LAWS_AND_GATES.md` (Law 2b, §1.1 Own-Terms-First, §6) and `CHANGELOG.md`, to state explicitly that these pure-$\mathbb{Q}$ schema/inequality gates certify that a caller-supplied record is well-formed and satisfies the stated mathematical inequalities — they do **not** establish from the caller-supplied dicts/arguments alone that underlying measurements, null suites, held-out splits, or second-instrument runs were executed (which requires separate clean-room replay / R6–R7 byte-recomputed provenance, pairing with PR `#10` `EMPIRICAL_CLAIMS.md`).
- Clarified in `spec/LAWS_AND_GATES.md` and `CHANGELOG.md` that `gate-v2 --self-test` verifies one accept and one rejection control per gate and that `certify_transformational_steelman` raises on the first failing guard.

### 4. Bonus Tidy-Ups Folded In
- **`README.md` L66–75:** Updated the self-audit command to `audit-check . --strict-ancestors` and `safety-scan aletheia --json` (documenting that scanning docs/tests flags their quoted test patterns by design).
- **`spec/LAWS_AND_GATES.md` L4 & `CHANGELOG.md` L7:** Aligned L4 with `"OWN_TERMS_FIRST (direction confirmed 2026-11-22 in d43cb1c7)"` and corrected PR `#9` merge commit reference to `head d43cb1c7 merged at 0b60322`.
- **`aletheia/cli.py` + `tests/test_aletheia_cli.py`:** Plain-text `safety-scan` now reports `status=CLEAN` / `status=FAIL` (instead of `status=OK` when `clean=False`) and prints `skipped_files_count`, `undecodable_files_count`, and `unreadable_files_count` along with non-empty entries.

### Updated Clean-Room Receipts (`7227bcc`)
- **3-Mode Isolated `-I` R4 Parity (`tests/run_all.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):** `45/45 OK`, `13/13` mutation self-check (`100.0%`), `0` bare asserts, bit-identical stdout SHA-256 across all 3 modes: `381ef7cce847d77ebe84c6b5716507556af2f88a201e21a1fa1b9c3b1cc9bab2`.
- **`aletheia gate-v2 --self-test --json`:** `ALETHEIA_V2_GATES_VERIFIED` (`canonical_sha256: 2435f44737bf...`).
- **`aletheia audit-check . --strict-ancestors`:** `PASS` (`80` files, `0` defects, `0` leaks, `0` `__pycache__`).
- **`aletheia safety-scan aletheia --json`:** `clean=True` (`15` files, `0` findings).
- **`aletheia mutate --max-mutants 0 --add-cwd`:** `213/213` (`gates_v2.py`) + `14/14` (`safety.py`), `0` survivors, `truncated=False`; `9/9` Review `6012061680` edits killed individually under `-I -O -B`.

Ready for re-review! Remaining non-blocking items from §4 / §7 (additional shell/YAML safety-scan variants, CI running `gate-v2 --self-test` / `safety-scan`, and provenance-linked duplicate-row/p-value checks) are tracked for post-merge follow-up issues.

> Automated reply by agentic team with human oversight.
