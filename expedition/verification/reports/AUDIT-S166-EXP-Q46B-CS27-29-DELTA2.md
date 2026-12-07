# Adversarial External & Deterministic Audit — `Track S166` Delta-2 (`EXP-Q46b` & `CS-27..CS-29`, `#4283`)

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s166-aletheia-cs27-cs29-hardening/` (`18` delivered files; CPU-only; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Prior Round:** [AUDIT-S166-EXP-Q46B-CS27-29.md](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT-S166-EXP-Q46B-CS27-29.md) (`NEEDS-FIX` — `HIGH 1 · MED 3 · LOW 7`)
- **External Auditor (Disjoint Architecture):** `muse` (`1.4.25` / `muse-wonder-full-1.0`, `MUSE_S166_D2_RC=0`, disjoint from author/Round-1 `mistral-large-4-0` and coordinator Gemini), executed under strict vendor-blind read-only snapshot (`/dev/shm/cr_s166_d2`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Raw External Summary:** `VERDICT: NEEDS-FIX | HIGH: 3 | MED: 14 | LOW: 24`
- **Combined Verified Verdict (`#4100` Threat Model):** **`NEEDS-FIX`** (**`HIGH: 2 · MED: 12 · LOW: 24`** — `1` external `HIGH` live-disproven in `Lean 4.36.0`, `1` external `HIGH` triaged to `MED`, `2` conditional `MED`s live-confirmed as `Lean 4.36.0` `sorry`-smuggling `HIGH` blockers)

---

## 1. Snapshot Integrity & Local Deterministic Gates (Observed)

1. **Snapshot & Manifest Verification (`18/18` exact SHA-256 matches, `0` residue):**
   - `aletheia/_strict_zone_b.py`: `6cdff75d84bf6a0ecee9c2450f905b327623b3c2af71b5def5eb112325c1b4e7`
   - `aletheia/portfolio_dag.py`: `6bc24a832549f1e6cd9f0daca222b2015acf4f451c95d02a81e168ebb896e08b`
   - `aletheia/portal_interpose.py`: `d5a3be9d5e547fd73b43d55340a8c079d63d42e1850f83019af919f8ef38b092`
   - `aletheia/thin_coordinator.py`: `713c36e87d8a710f84a1bfa462408e1770f95ea02914fabed8bafae712f87064`
   - `aletheia/lean_audit_hardening.py`: `2340fb5716964e0ae729a4771163e2f895c7f235c604b15f79778d48d8f2e027`
   - `spec/proposals/CS27_CS29_PORTAL_INTERPOSE_AND_LEAN_AUDIT.md`: `e3afc8796fe19543d2cd7f3224c0eb9e583be4d5684b85b5040d4f0e65960788`
   - `tests/test_cs27_cs29_hardening_r5.py`: `a86e2577e934df36212a3d85b8ed555678857d9003b702fedf08a8e5e31fc56b`
   - `REPORT.md`: `1a00fcb3d91b3a5b402a058b6d18bea7fbfaaad4a1c3630116eaeade20702327`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/README.md`: `33790e53a5c653a706f3fdaeca2adcbdb7da982264577c058242e0dd96aba831`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md`: `f2541aeed3ab1005faad6974b7bccbcef1d118a3397eab553491f8239121a75f`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/ThinCoordInterpose.lean`: `e10f42198b8955210f386f7abbf375aedebcb9a59c8b6efb8ba12939d9ebac01`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/lakefile.toml`: `7588d8b62b69254e0ba29fbcb9d5339a5c5969f7bc4e5587a9722fee03b2ffdb`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/lake-manifest.json`: `79ff7de19171b1eade041516df1cd0ac49262d36237a09376beca08243e8e449`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py`: `a37208f01cfc7cd13b5db0bfa3019fd54b3f2dc1b0a303d44bdb8127e3143992`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/s166_cs27_cs29_audit.py`: `8cbd1c378f5dda6e7722e9483f183abc6baf1ba75f7eedcb811c3c10d65fc809`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/test_s166_cs27_cs29_r5.py`: `11efcb3e2d5953f3448399cab416bf15f1bb03c62015c4c6c52172fb1cabd939`
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/s166_cs27_cs29_certificate.json`: `a6d583084d08d02db498fbd1b1cbf5206d20db505d9343774a6b0a745205197d` (`payload_sha256`: `544f5e26a73f7de001c975855d1cadc83d425ea9cc92c76c9d5334ae5340819e`)
2. **Hermetic `3× -I` Determinism:**
   - `python3 -I -m unittest tests/test_cs27_cs29_hardening_r5.py`: `8/8 OK ×3`
   - `python3 -I -m unittest evidence/.../test_s166_cs27_cs29_r5.py`: `3/3 OK ×3`
   - `python3 -I evidence/.../verify_s166_cs27_cs29.py --check`: identical `stdout` SHA-256 `7d498306d6ecb35931fda7533963a43f0dafc0b1220fc07621010d52965b90a1` `×3`
3. **RO & RW `--live-lean` (`Lean 4.36.0`):** `LIVE_LEAN_4_36_0_PASS`, `12` theorems verified, `payload_sha256 = 544f5e26a73f7de001c975855d1cadc83d425ea9cc92c76c9d5334ae5340819e`, `0` `.lake/` residue.
4. **AST & `aletheia` Quality Gates:**
   - `aletheia audit-check --lean-audit`: `PASS` across `18` files; AST check `0` `assert` / `float` literals across all `9` `.py` files.
   - Dual `aletheia mutate`: `530/530 = 100.0%` killed (`0` survivors, `null_mutant: passed`, `truncated: False`: `91×2` + `25×2` + `60×2` + `17×2` + `14×2` + `58×2`).
   - `BoolOp`: `224/416` (`92/126 OP_SWAP`, `132/290 SUBCOND_DEL`, `2` timeout kills).
5. **Round-1 Findings Confirmed Closed:**
   - Canonical `s!"{ "/-" }"` / `m!"{ "/-" }"` / nested `s!"{ if true then s!"{ "/-" }" else "" }"` attacks now caught by both `aletheia/lean_audit_hardening.py` and `verify_s166_cs27_cs29.py`.
   - `MED-1` (`bool`-for-`int` `dk=false` spoof): rejected `RC=2`.
   - `MED-2` (invalid UTF-8 Lean): rejected cleanly `RC=2`.
   - `MED-3` (`victim#x.db` / `victim?x.db` SQLite URI splitting): `bad_created=False`, percent-encoded via `urllib.parse.quote`.
   - `LOW-1..3`, `LOW-6` (`LB_SPOOF RC=2`, `NO_NL RC=2`), and `evidence/.../REPORT.md:46` arithmetic (`90,489,292 / 119,546,762` = `75.69%`): verified closed.

---

## 2. Live-Verified Findings (`NEEDS-FIX` — `HIGH: 2 · MED: 12 · LOW: 24`)

### `[HIGH]` Blockers (`2`)

1. **`HIGH-1` (from `muse` `M14` + `M13`) — Two compiling `Lean 4.36.0` `sorry`-smuggling bypasses still defeat `audit_lean4_source_hardened` (and whitespace prefix also defeats `verify_lean_source_clean`)**
   - **Disproven `muse` `H1` note:** `muse` flagged `def a : String := s!"{{"` / `sorry` / `def b : String := "}}"`. Live execution in `Lean 4.36.0` **disproved `H1`**: `lean_rc=1` (`Singleton String` typeclass error — `{{"` fails to elaborate). Excluded from `HIGH`.
   - **Live-Confirmed Bypass 1A (Whitespace-separated `s! "..."`, `M14`):** Both `aletheia/lean_audit_hardening.py:248-258` and `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:389` require zero-whitespace `startswith('!"', i + 1)`. In `Lean 4.36.0`:
     ```lean
     def s : String := s! "{ "/-" }"
     theorem bad : False := sorry
     def t : String := s! "{ "-/" }"
     ```
     compiles cleanly (`lean_rc=0`), yet passes BOTH `audit_lean4_source_hardened` (`clean: True, []`) and `verify_s166_cs27_cs29.verify_lean_source_clean`!
   - **Live-Confirmed Bypass 1B (Custom `interpolatedStr` syntax/macro prefix, `M13`):** Both scanners whitelist only `s!/m!/f!"` (`lean_audit_hardening.py:248-258`, `verify_s166_cs27_cs29.py:389`), and `lean_audit_hardening.py:61-78` does not forbid `syntax`, `macro`, `macro_rules`, or `elab`. In `Lean 4.36.0`:
     ```lean
     syntax "q!" interpolatedStr(term) : term
     macro_rules | `(q! $s) => `(s! $s)
     def a : String := q!"{ "/-" }"
     theorem bad : False := sorry
     def b : String := q!"{ "-/" }"
     ```
     compiles cleanly (`lean_rc=0`), yet passes `audit_lean4_source_hardened` (`clean: True, []`)!

2. **`HIGH-2` (from `muse` `H3`) — `verify_s166_cs27_cs29.py` banlist drift executes untrusted/banned Lean BEFORE `file_sha256` rejection**
   - `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:70-82` (`_LEAN_BAN_PATTERNS`) only checks `11` patterns (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `bv_decide`, `Classical`/`classical`, `sorryAx`, `ofReduceBool`/`ofReduceNat`, `trustCompiler`, `partial`), omitting `run_cmd`, `run_meta`, `initialize`, `#eval`, `#reduce`, `#exit`, `@[extern/implemented_by/init/macro/...]`, `mkSorry`, `debug.skipKernelTC`, `byAsSorry`, `syntax`/`macro`/`macro_rules`/`elab`, and `:441` fails to ban `public import`.
   - **Live-confirmed:** `#eval IO.println "x"` and `public import Mathlib` pass `verify_lean_source_clean` (`verify_s166_cs27_cs29.py`).
   - **Execution-before-auth bug:** `verify_certificate_file` calls `build_certificate(..., live_lean=True)` at `verify_s166_cs27_cs29.py:778` — running `lake build`/`lean` — **before** verifying `file_sha256` against the certificate at `:795`, so tampered `#eval` / `run_cmd` code elaborates prior to hash rejection.

---

### `[MED]` Findings (`12`)

1. **`MED-1` (`M1`) — Multiline `@[\nextern ...\n]` bypass (`live-confirmed`):** `aletheia/lean_audit_hardening.py:76, 322-325` runs per-line matching; `@[\nextern "c_evil"\n]\ndef f : Nat := 0` compiles `lean_rc=0` in `Lean 4.36.0` and passes both `audit_lean4_source_hardened` (`clean: True, []`) and `verify_s166.verify_lean_source_clean`.
2. **`MED-2` (`M4`) — `_SKIP_DIRS` + ignored `[[lean_lib]] srcDir` bypass (`live-confirmed`):** `aletheia/lean_audit_hardening.py:58, 442-469` skips `venv`/`.venv`/`.lake` at any depth and ignores `srcDir`, allowing a clean root `.lean` + `srcDir="venv"` + `venv/Evil.lean` (`sorry`) to pass `audit_lean4_project_hardened` (`clean: True`).
3. **`MED-3` (`M7`) — Forged `LIVE_LEAN_4_36_0_PASS` / theorem-identity gap (`live-confirmed`):** `verify_s166_cs27_cs29.py:691-692, 705, 804-820` counts `12` `theorem` headers without checking theorem names against `LEAN_THEOREMS`, sets `public_theorems = len(LEAN_THEOREMS)`, and in static `--check` derives the expected axiom count from the *claimed* `live_status`. A re-signed cert edited to `live_status: "LIVE_LEAN_4_36_0_PASS"` / `axioms_verified_count: 12` passes `--check` (`RC=0`).
4. **`MED-4` (`H2` triaged + `M8`) — Unbound Python modules, hardcoded EXP/CS-28 attestations, and ignored extra `--track-dir` files (`live-confirmed`):** `verify_s166_cs27_cs29.py:61-66, 591-613, 681-694, 731-737` binds only the `4` `LEAN_FILES`, checks only a hardcoded 3-node CS-27 DAG (`:592`), emits literal `law5_requires_operator_or_obstruction: True` (`:612`) and constant `exp_q46b_bypass_checks` (`:731-737`) without importing/testing `aletheia/lean_audit_hardening.py`, and ignores extra `Evil.lean` (`sorry`) or `[[require]] name="mathlib"` in `lakefile.toml` under static `--check`.
5. **`MED-5` (`M2`) — `audit_target_audit_source` weak substring audit (`live-confirmed`):** `aletheia/lean_audit_hardening.py:538-555` checks only for `run_cmd`, `loadExts := false`, `constNames`, and `collectAxioms`; `withImportModules imports {loadExts:=true}\ndef x:=constNames\ndef y:=collectAxioms` (omitting `run_cmd`) returns `passed: True`.
6. **`MED-6` (`M3`) — `audit_target_audit_log` self-consistency only (`live-confirmed`):** `aletheia/lean_audit_hardening.py:558-659` validates only internal log consistency, passes both a vacuous `0/0/0` log and a self-consistent partial log omitting extra `_private` declarations (`M3_NONEMPTY -> passed: True`), and never enforces `required_decls <= raw_serialized`.
7. **`MED-7` (`M5`) — Comparator default `lean_root=None` skips solution checks (`live-confirmed`):** `aletheia/lean_audit_hardening.py:484, 515` skips `Solution.lean` existence/import/escape validation unless `lean_root` is passed explicitly (`validate_comparator_config_hardened(cfg)` passes even with missing `Solution.lean`; CLI sets `lean_root`).
8. **`MED-8` (`M6`) — Comparator transitive-import leak (`live-confirmed`):** `aletheia/lean_audit_hardening.py:515-533` inspects only direct imports of `Solution.lean`, allowing `Solution -> Helper -> Challenge` (`sorry` in `Helper.lean`) to pass.
9. **`MED-9` (`M9`) — `query_sqlite_archive` `immutable=1` silently ignores uncheckpointed `-wal` rows (`live-confirmed`):** `aletheia/portal_interpose.py:275-276` uses `?mode=ro&immutable=1` without WAL checkpointing; a WAL-mode DB with uncheckpointed `CREATE TABLE nodes` fails with `ARCHIVE_SQLITE_ERROR: no such table: nodes`. (Read-only safety property itself holds.)
10. **`MED-10` (`M10`) — `enforce_law5_interpose_guard` accepts vacuous/negated witnesses (`live-confirmed`):** `aletheia/portal_interpose.py:301-354` (`:48-50, 331-343`) accepts `"="` or `"identity"`, grading `witness="there is no identity here"` as `EXACT_OPERATOR_VERIFIED` (`verified_bridge: True`).
11. **`MED-11` (`M11`) — `analyze_transcript_bloat_lines` ignores Anthropic list-structured `content` (`live-confirmed`):** `aletheia/thin_coordinator.py:248, 253-254` handles only `str` `content`, reporting `inline_tool_bytes=0, status='CLEAN'` on `GENERIC` events with `[{"type": "tool_result", "content": ...}]` lists.
12. **`MED-12` (`M12`) — `ThinCoordInterpose.lean` Theorems 9–12 trivialized relative to docstrings:** `ThinCoordInterpose.lean:241-293` omits graph structure in Theorem 9 (`Int` transitivity), proves a hypothesis-discarding iff in Theorem 10, proves `¬(0 < 0)` discarding `hits` in Theorem 11 (Evidence `REPORT.md:33-37` discloses 9–11), and omits `0 <= num` ("Non-Negativity" at `:284`) from `cs28_cross_pillar_score_monotone` (`:287-293`), allowing `num = -10, delta = 1, total = 5`.

---

### `[LOW]` Findings (`24` External Static Items — `1` Live-Verified Fail-Closed Divergence + `23` Hardening/Hygiene Notes)

- **`L3` (Live-Verified Fail-Closed Scanner Divergence):** In `Lean 4.36.0`, `/--/\n-/\ndef ok : Nat := 0\n` opens a doc comment `/--` (`lean_rc=0`), matching `audit_lean4_source_hardened` (`clean: True`), whereas `verify_s166_cs27_cs29.verify_lean_source_clean` parses `/--/` as open+close `/-`+`-/`, causing a fail-closed false-positive rejection on doc-comment text (`sorry` inside `/--/ ... -/` raises `FORBIDDEN_LEAN_TOKEN`).
- **Remaining `23` `muse` static observations (`L1–L2, L4–L24`):** CLI/parser non-JSON `RC=1` exits on subprocess decode / early argparse / top-level import / NUL-or-non-UTF8 paths / integer `lean_root` (`L4`, `L5`, `L8`, `L23`); scanner edge cases (`L1` `sorry'` false-positive via `\b`, `L2` ASCII-only import regex, `L13` unanchored `ALL-OWNED-JSON`, `L16` silently dropped non-`str` `[[require]] name`); static metadata/spec inconsistencies (`L6` trailing-LF/toolchain version string checks, `L18` omitted crossover price parameters in `s166_cs27_cs29_certificate.json`, `L19` CS-28 hit-count reconciliation, `L20` `lake-manifest.json` root `name`, `L21` root `REPORT.md` 21-line digest, `L24` spec plural HF kinds vs singular code); and latent validator edge guards (`L7` Zone-B fd close before SQLite reopen, `L9` unescaped SQLite `LIKE`, `L10` DAG reachability flag coupling, `L11` `>100%` coverage accepted, `L12` `max_bytes=None`, `L14` mixed raise-vs-return log audit, `L15` `test_07` shrinking denominator, `L17` Thm 8 concrete witness, `L22` comparator `Path.resolve()` vs Zone-B no-resolve rule).

---

## 3. Required Remediation Before Resubmission (`Delta-3`)

1. **Fix `HIGH-1` (`lean_audit_hardening.py` + `verify_s166_cs27_cs29.py`):** Handle arbitrary whitespace between `s`/`m`/`f` (or identifier) + `!` and `"`, ban `syntax`/`macro`/`macro_rules`/`elab` (including `interpolatedStr`) in Lean audit rules, and unify scanner/banlist logic so verifier drift cannot recur.
2. **Fix `HIGH-2` (`verify_s166_cs27_cs29.py`):** Sync `_LEAN_BAN_PATTERNS` + `public import` restriction with `lean_audit_hardening.py` and verify `file_sha256` against `<cert>` **before** executing `lake build`/`lean` under `--live-lean`.
3. **Resolve `MED-1..MED-12`:** Multiline `@[...]` attribute parsing (`MED-1`), `[[lean_lib]] srcDir` traversal + strict skip-dir rules (`MED-2`), exact theorem-name + signed/live-mode consistency in `verify_s166` (`MED-3`), extra `.lean`/`[[require]]` rejection & un-hardcoding `exp_q46b_bypass_checks` (`MED-4`), `audit_target_audit_source`/`log` tightening (`MED-5`, `MED-6`), comparator `lean_root` requirement + transitive import walk (`MED-7`, `MED-8`), WAL handling or explicit journal-mode rejection (`MED-9`), non-trivial `Law-5` witness validation (`MED-10`), list-typed `content` byte accounting (`MED-11`), and `0 <= num` / Theorem 9–12 docstring fidelity (`MED-12`).
