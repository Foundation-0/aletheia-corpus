# External, Hardened, & Deterministic Audit — `Track S166` (`EXP-Q46b` & `CS-27..CS-29`, `#4273`)

- **Target Track:** `track-s166-aletheia-cs27-cs29-hardening/` (`18` delivered files; CPU-only, `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Snapshot Integrity:** `16/16` deliverable SHA-256 digests verified verbatim against `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md:92-107`, plus `REPORT.md` (`e320ad6aec9b017a8c680c75f5aa59e28c497c840e7fda269a7fb05cf53248da`) and `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md` (`be9454cee116b26a1d4e3c6ae696f8ac0ceea4f04d4ba897045b9144f99b5e6b`); certificate `0464d3b11c99be8bb649e79d4d160f3cb69b3095b611b7527d2a441e3e65c15d` (`payload_sha256 = a3e0896ca8ae89fc59a69c0a2cbe96f7e121eefaacde237679ae3c50bb516957`). Staged read-only (`chmod -R a-w`) in `/dev/shm/cr_s166` for disjoint external audit.
- **Disjoint External Audit (`mistral-large-4-0`, `vibe` strict read-only `--enabled-tools read_file` on `/dev/shm/cr_s166`):** `VERDICT: NEEDS-FIX | HIGH: 1 | MED: 3 | LOW: 7`
- **Combined External + Live Verdict (`#4100`):** **`NEEDS-FIX`** (`HIGH 1 · MED 3 · LOW 7`; `3× -I` tests & `--check`, RO/RW `--live-lean` `Lean 4.36.0`, and `aletheia audit-check` pass on delivered artifacts, while **`HIGH-1`**, **`MED-1..3`**, and **`LOW-1..3, 6..7`** were directly live-reproduced against the delivered code and `Lean 4.36.0`).

---

## 1. Blocking Findings (`HIGH 1 · MED 3`)

1. **`[HIGH-1]` Lean 4 `s!"..."` String-Interpolation `sorry` Smuggling (`aletheia/lean_audit_hardening.py:189-200, 230-236` & `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:303-314, 325-329`):**
   - Neither `strip_lean4_comments_and_literals` nor `verify_s166_cs27_cs29.strip_lean_comments_and_strings` tracks Lean 4 `s!"...{ ... }..."` interpolation antiquotations. When encountering `"` inside `{ "/-" }`, `in_str` toggles off early, leaving `/-` unstripped to open a block comment across subsequent Lean declarations until a balanced `"-/"` closes it inside a second interpolation.
   - **Live Repro (`Lean 4.36.0` + both static auditors):** Input:
     ```lean
     def s : String := s!"{ "/-" }"
     theorem bad : False := sorry
     def t : String := s!"{ "-/" }"
     ```
     - Real `lean` compiles cleanly with **`RC=0`** (`warning: declaration uses 'sorry'`).
     - `audit_lean4_source_hardened(src)` returns **`{'clean': True, 'findings': [], 'imports': []}`**.
     - `verify_s166_cs27_cs29.verify_lean_source_clean(src, require_pure_init=True)` **passes** (`bad` completely erased).
     - *(Note: single-line `s!"x{ "/-" }y"\ntheorem bad : False := sorry\n-/` with bare `-/` fails real `lean` syntax checking, whereas pairing `s!"{ "/-" }"` and `s!"{ "-/" }"` is valid compiling Lean 4 that defeats both static auditors; only live `#print axioms` catches `sorryAx`.)*
   - **Fix:** Parse Lean `s!"..."` / `m!"..."` interpolated string literals with brace-depth tracking for `{ ... }` antiquotations in both `aletheia/lean_audit_hardening.py` and `verify_s166_cs27_cs29.py`, and add valid-compiling `s!"..."` regression cases to R5 tests.

2. **`[MED-1]` `bool`-for-`int` Type Spoof Bypass in `--check` (`evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:648-649`):**
   - `verify_certificate_file` checks `cert[key] == live_cert[key]`, which equates Python `False == 0` and `True == 1`. Because `payload_sha256` is an unauthenticated digest, any re-signed JSON replacing `0`/`1` integer fields with `false`/`true` passes `--check`.
   - **Live Repro:** Replacing `cs29_crossover_grid[0]["dk"]` (`0` -> `false`) and updating `payload_sha256` passes `verify_s166_cs27_cs29.py --check` with **`RC=0`, `"passed": true`**.
   - **Fix:** Replace `==` with a recursive `_json_exact_equal(lhs, rhs)` helper enforcing `type(lhs) is type(rhs)` at every node (`bool`/`int`/`str`/`dict`/`list`).

3. **`[MED-2]` Unhandled `UnicodeDecodeError` / `OSError` / `SubprocessError` Tracebacks (`RC=1` vs. `RC=2` JSON) (`evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:523-525, 572, 588, 713-715`):**
   - `main` only catches `VerifyS166Error`, while raw `.decode("utf-8")` at lines `572` (`ThinCoordInterpose.lean`) and `588` (`lean-toolchain`) and `subprocess.run` calls inside `default_live_lean_runner` (`:523-525`) raise unhandled `UnicodeDecodeError` / `FileNotFoundError` (`OSError`) / `subprocess.TimeoutExpired`.
   - **Live Repro:** Writing `\xff\xfeinvalid` to `ThinCoordInterpose.lean` in a copied `--track-dir` causes `verify_s166_cs27_cs29.py --check` to crash with **`RC=1` unhandled `UnicodeDecodeError` traceback** instead of clean `RC=2` JSON.
   - **Fix:** Wrap Lean/toolchain UTF-8 decoding and `subprocess.run` (`OSError`, `subprocess.SubprocessError`) into `VerifyS166Error` cleanly.

4. **`[MED-3]` SQLite URI `?mode=ro` Bypass, Arbitrary File Creation & DB Confusion (`aletheia/portal_interpose.py:272`):**
   - `query_sqlite_archive` opens SQLite via raw interpolation `sqlite3.connect(f"file:{safe_p}?mode=ro", uri=True)`. Paths containing `#`, `?`, or `%` truncate or corrupt the URI path before `?mode=ro`, silently dropping read-only mode, **creating a file on disk**, or opening an unintended database.
   - **Live Repro:**
     - Querying valid `nodes` DBs named `bad#1.db` or `bad?1.db` (`pillar_id="optimization_quantization"`) strips `#1.db?mode=ro` / `?1.db?mode=ro`, loses `?mode=ro`, **creates an empty `bad` file on disk (`created_bad= True`)** during a supposedly read-only query, and fails with `ARCHIVE_SQLITE_ERROR: no such table: nodes`.
     - Querying `victim#x.db` when an adjacent `victim` DB exists silently **opens and returns `[{'node_id': 'wrong_db_siliquant', 'kind': 'track', 'title': 'siliquant'}]` from `victim`** instead of `victim#x.db`.
   - **Fix:** Encode the URI safely (`Path(safe_p).as_uri() + "?mode=ro"` or percent-encoded path via `urllib.parse.quote`) AND execute `PRAGMA query_only = ON` immediately after connecting.

---

## 2. Non-Blocking Observations (`LOW 7`)

- **`[LOW-1]` `aletheia/lean_audit_hardening.py:484-488` (`audit_target_audit_source`):** Checks raw unstripped `source` for `"run_cmd"`, `"loadExts := false"`, `"constNames"`, `"collectAxioms"`. **Live-confirmed:** `'-- constNames collectAxioms\nrun_cmd\n-- loadExts := false\n'` returns `passed: True`. Strip comments/strings first.
- **`[LOW-2]` `aletheia/lean_audit_hardening.py:579` (`audit_target_audit_log`):** Uses `!= len(...)` for summary counts; **live-confirmed** `"modules": true, "declarations": true, "raw_declarations": true` passes (`passed: True`) when counts equal `1`. Enforce `type(v) is int`.
- **`[LOW-3]` `aletheia/lean_audit_hardening.py:340, 394, 464`:** `os.scandir` `OSError` and raw `.decode("utf-8", errors="strict")` on `lakefile.toml` / `sol_p` raise uncaught exceptions rather than `LeanAuditHardeningError` (`decode_strict_utf8_bytes`). **Live-confirmed:** invalid UTF-8 `lakefile.toml` raises `UnicodeDecodeError`.
- **`[LOW-4]` `aletheia/lean_audit_hardening.py:381`:** Parses `lake-manifest.json` with `allow_float=True` inside a strict Zone-B trust-boundary validator.
- **`[LOW-5]` `aletheia/_strict_zone_b.py:189`:** `verify_regular_file_path` performs `O_NOFOLLOW` + `fstat` then returns `p.resolve()`, re-introducing a symlink/path resolution race for path-based callers (`portal_interpose.py:258`).
- **`[LOW-6]` `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:203-225, 439, 655-665, 690-715`:** `--check` ignores `lean_bundle.lean_toolchain`, `live_status`, and `axioms_verified_count` (**live-confirmed:** re-signed `"SPOOFED_TOOLCHAIN"`, `"FAKE_LIVE"`, `999` -> **`RC=0`**); missing trailing `\n` passes (`NO_NL RC=0`); `indent=2` JSON CLI output is multi-line instead of single-line JSON; `measure_synthetic_transcript:439` lacks `str` check on `content`/`thinking` (unreached by CLI).
- **`[LOW-7]` `evidence/.../REPORT.md:40` vs `:44-51` & `ThinCoordInterpose.lean:222, 224, 243-277`:** `REPORT.md:40` states `129,650,582 / 173,655,150` (`64825291/86827575`) across 8 sessions, while the 8 session rows at `:44-51` sum to **`90,489,292 / 119,546,762` (`45244646/59773381`)** (bloat events `29,086` and checkpoints `377` reconcile exactly); `ThinCoordInterpose.lean:222-224` docstring quotes `c_hit = 1/10` token units (`4000 > 2640` saving `1360`; `7400 > 2544`) while the theorem operates on `10×`-cleared integers (`inline1 - offload1 = 13600`, `inline2 - offload2 = 48560`); Theorem 10 (`:253`) leaves `hexp`/`hden` unused, Theorem 11 (`:271`) proves `¬(0 < 0 + 0)`, and Theorem 9 (`:243`) proves local strict-depth edge acyclicity (full DFS lives in `portfolio_dag.py`).

---

## 3. Verified Deterministic, Live Lean 4.36.0, & Probe Matrix

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`18` files) & residue | **`PASS`** | `16/16` manifest SHAs match `evidence/.../REPORT.md:92-107` + both `REPORT.md`s; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `tests/test_cs27_cs29_hardening_r5.py` `8/8 OK ×3`; `evidence/.../test_s166_cs27_cs29_r5.py` `3/3 OK ×3`; `verify_s166 --check` `bd09e2d6e78e156686f97ac4d118c3c31027a28e0826a68918c34d9211f92be0` (`×3`) |
| `RO` (`chmod -R a-w`) & `RW` `--live-lean` (`Lean 4.36.0`) | **`PASS`** | Both `RC=0` (`LIVE_LEAN_4_36_0_PASS`, `12` theorems verified, `payload_sha256 = a3e0896c...516957`, `0` `.lake/` residue) |
| `aletheia audit-check` (`--lean-audit --strict-ancestors --safety-scan --strict-unseeded`) | **`PASS`** | `18` files scanned (`9` `.py`, `2` `.json`, `1` `.lean`, `1` manifest, `1` `lakefile.toml`), `0` failures/leaks/findings, `clean: true` |
| Static AST check (`9` `.py` files) | **`PASS`** | `0` bare `assert`s, `0` `float` literals across all `9` `.py` files (`_strict_zone_b.py` has `0` `BoolOp` and `0` `truediv`) |
| Live Zone-B & Bypass Probes | **`NEEDS-FIX`** | `--write <symlink>` -> `RC=2` (`WRITE_TARGET_NOT_REGULAR`, victim intact); `--write <hardlink>` -> `RC=0` (victim intact); `s!"..."` `sorry` compiles `lean RC=0` & passes both Lean auditors (`HIGH-1`); `BOOL_SPOOF RC=0` (`MED-1`); `BAD_UTF8_LEAN RC=1` traceback (`MED-2`); `bad#1.db`/`bad?1.db` creates `bad` & `victim#x.db` reads `victim` (`MED-3`); `LB_SPOOF RC=0` & `NO_NL RC=0` (`LOW-6`) |
| Dual `aletheia mutate` | *Deferred to R2* | Not re-run in Round-1 because `HIGH-1` + `MED-1..3` already block sign-off (pending Round-2 remediation under CPU-isolation alongside concurrent S163) |
