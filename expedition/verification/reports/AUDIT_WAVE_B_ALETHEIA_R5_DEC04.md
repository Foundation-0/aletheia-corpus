# Blinded Multi-Architecture Round-5 External Verification Report — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`)

- **Audit Target:** Local public-repo branch `feat/cs33-cs34-cite-audit @ ddf331ea35792f7af365cced435bd2d2e241d3d7` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (base `main @ 5fd1a241a83ad3c151265bd2039a204055e71f4b`, `31` changed/added files vs `main`; R4 `0fba6017927c0a9a2fb745d0f155d4d70af6dbce` -> R5 `ddf331ea35792f7af365cced435bd2d2e241d3d7`: `8` files, `+822/-123`; fix receipt `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R5_FIX_RECEIPT.md`).
- **Repository Posture:** Strictly read-only (`0` repo edits, `0` remote pushes, `0` PRs; `git status --porcelain --ignored` clean, `0` `__pycache__`/`.pyc`/`.lake`/symlinks; `git merge-tree --write-tree main HEAD` = `df4aa575bc8b1d5c66aaba1b4ee3f9c27f7e91c5`). CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `$0.00` cloud/GPU spend, strict `H4` zero-Claude compliance.
- **Timestamp (UTC):** `2026-12-04T23:50Z`
- **Blinded Prompt Provenance:** `PROMPT_R5.md` (`45` lines, `5,571 B`, `sha256: e8c73375a6b2cf8596a7ae53cc1f4038a40b45372540a4765939d4a1bd896c42`; `0` model/vendor/tier/CLI names, `0` host user paths, `0` hints to pass; `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`, `0` findings).
- **Snapshot Isolation & Cleanup Receipt:** Isolated read-only (`chmod -R a-w`) copy of all `8/8` R5-modified files (`sha256` 8/8 parity) + `R5_DELTA_DIFF.patch` (`1,166` lines) + `FILE_MANIFEST.txt` (`156` lines) staged at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r5/snap/`. Post-verdict `chmod -R u+w`, deleted snapshot tree, prompt, and logs, and removed `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r5/` cleanly; verbatim external critiques archived in `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WAVE_B_ALETHEIA_R5_CRITIQUES.md`.

---

## 1. External Multi-Architecture Auditor Summary & Final Adjudicated Verdict

All **5 R4 exact reproduction vectors (`2/2 P1`, `3/3 P2`)** are **closed** on `@ddf331ea3579`, and the deterministic suite (`442/442` `3x -I` `run_all.py`, `202/202` `100.0%` mutation kill, Lean `4.36.0` `11/11 []` `leanchecker --fresh RC=0`) passes. **However, blinded 2-architecture external audit plus direct host reproduction uncovered `1` new `P0` full airlock/guard bypass and `1` new `P1` quadratic DoS regression introduced by the R5 patch (plus `8` `P2` items):**

- **`vibe` (`mistral-large-4-0`):** `PASS` (`0 | 0 | 3`), flagging `n_cps > 4` subset truncation in `normalize_guard_text_views` (`[P2-1]`), `write_lf_text` missing leaf `(st_dev, st_ino)` parity (`[P2-2]`), and `cite_witness` non-PDF `errors="replace"` (`[P2-3]`).
- **`qwen` (`qwen4-max`):** `FAIL` (`1 | 1 | 7`), identifying that the same `n_cps > 4` view truncation enables a **`P0` full `CLEAN []` Zone-B airlock bypass** using `5` distinct `Mn` combining marks (`combining_stack == 1 < 3`, `[R5-A1]`), plus a **`P1` quadratic $O(N^2)$ re-tokenization DoS** in `_resolve_indirect_alpha_obj` (`[R5-A2]`), plus `7` `P2` hardening/coverage items (`[R5-A3]`..`[R5-A9]`).
- **Tie-Breaker Disposition:** `hermes` was not needed because both `vibe` (`[P2-1]`) and `qwen` (`[R5-A1]`) independently flagged the exact `elif n_cps > 4:` gap (`_strict_zone_b.py:936-940`), and both `P0-1` (`CLEAN []` non-PDF & PDF `Tj`, plus `CLEAR` on CS-33 & CS-34) and `P1-1` (`23.58s` at `500` refs / `46.91s` at `1,000` refs on a `0.15 MB` PDF) reproduced directly on host on `@ddf331ea3579`.

| Auditor # | CLI / Model | Mode & Flags (`ext_worker_run.py`, `route=PASS`, `h4=PASS`) | Outcome & Coverage | Reported Verdict (`P0 \| P1 \| P2`) | Raw Log Size & SHA-256 |
|---:|---|---|---|---|---|
| 1 | `vibe` / `mistral-large-4-0` | `--read-only --thinking low --scope systems --timeout 360` (`--enabled-tools read_file --max-turns 48`) | `rc=0`, `104.6s`, `20` `file_system.read_file` effects (`10/10` snapshot files), `homing=ORBITING p_fail=0.26 score=+0.48` | **`PASS`** (`0 \| 0 \| 3`) | `358,889 B` (`1,584L`), `95d6acd9a6934104d155c20670a9d35f89afe0908c6a2ca795afbdf3c10700b1` |
| 2 | `qwen` / `qwen4-max` | `--read-only --scope systems --timeout 600` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600s`) | `rc=0`, `518.6s`, `34` `read_file` calls (`10/10` snapshot files), `homing=ORBITING p_fail=0.21 score=+0.59` | **`FAIL`** (`1 \| 1 \| 7`) | `203,977 B` (`56L`), `3be1a00a526ecb4c3533820b7ddeb7a84690669a5b909ef443fef4d196c13c13` |

- **Final Adjudicated R5 Verdict:** **`FAIL`** (**HOLD PUSH / HOLD PR**) — **`P0: 1 | P1: 1 | P2: 8`** (must close `P0-1` and `P1-1` before re-audit).

---

## 2. Independent Deterministic Host Verification Receipts (`0` Repo Edits, `0` GPU)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git Tree & Merge-Tree** | `git status --porcelain --ignored`; `git merge-tree --write-tree main HEAD` | Clean tree (`0` untracked/ignored, `0` `__pycache__`/`.pyc`/`.lake`/symlinks); merge-tree `df4aa575bc8b1d5c66aaba1b4ee3f9c27f7e91c5` |
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `442/442` OK**, `aletheia_pkg_bare_asserts=0`, `tests_bare_asserts=0`, 3x bit-identical stdout SHA-256 `30d19582943803f82de272d9a747811480fd96847787a94965cbdabd04efa95f` |
| **`3x -I` Regression Suites & Demo** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `7` suites + `run_demo.py`; `3x -s` + `PYTHONPATH` on `test_twin_check.py` | **PASS** — `test_cite_witness` (`26`), `test_sop12_guard_r5` (`10`), `test_law2b_rescue_guard_r5` (`10`), `test_continual_toroid_flow_r5` (`6`), `test_v21_claim_witness` (`14`), `test_v21_magnetic_field` (`8`), `test_v21_zone_b_fuzzer` (`19`), `test_twin_check` (`23`); demo 3x bit-identical SHA-256 `98355c2e84a7b030bf2b132c76159ff18ce34ff6da691dd8e70194e0ee75bfdb` |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `aletheia-s168` `mutate --work-root ... --add-cwd` on `cite_witness` (`--guards require_cite`), `sop12_guard`, `law2b_rescue_guard` (`--guards law2b_require`) | **PASS — `100.0%` (`202/202`, `0` survivors):** `cite_witness` **`160/160`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all `3`) |
| **Isolated Lean `4.36.0` (`Sop12ZeroDrop`)** | Temp copy (`3x -I` `--live-lean --json`, `--live-lean --self-test --json`, `--static-only --json`) | **PASS** — `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms (`all_axioms_literal_empty=true`), 3x SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7`; `--self-test` `22/22` OK; `--static-only` `rc=1, passed=false` |
| **Isolated Lean `4.36.0` (`Law2bTransformRescue`)** | Temp copy (`3x -I` `--live-lean --json`, `--live-lean --self-test --json`, `--static-only --json`) | **PASS** — `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms (`all_axioms_literal_empty=true`), 3x SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a`; `--self-test` `23/23` OK; `--static-only` `rc=1, passed=false` |
| **CLI Self-Tests** | `PYTHONPATH=. python3 -B -m aletheia {sop12-check, law2b-check, cite-audit} --self-test --json` | **PASS** — `rc=0` on all `3` (`sop12-check` `8/9` + `transcript_check_ok=true`, `law2b-check` `4/4` + `verdict_json_check_ok=true`, `cite-audit` `7/7` `PASS`) |
| **`audit-check`** | `aletheia-s168` `audit-check` (`31/31` diff files & both `.lean` studies `--lean-audit --safety-scan --include-host-hygiene`; full `836`-file repo) | **PASS** — `0` fails across `31/31` diff files (`0` safety findings); both Lean studies `lean_files_checked=1, clean=true`; full `836`-file repo (`323` `.py`, `160` `.json`) `passed=true`, `0` CRLF/pycache/leaks/asserts/JSON errors/symlinks |

---

## 3. Targeted R4 Closure Verification (`2/2 P1`, `3/3 P2` Exact Vectors Closed, Subject to Section 4 Regressions)

- **R4 `P1-1` (Indirect `/ca 7 0 R` & `/CA 7 0 R`):** Re-running all 3 R4 repros (`indirect_ca`, `inline_ca`, `stroke_CA_1ca_1Tr`) now returns **`QUARANTINE ['ZONE_B_PDF_ZERO_OPACITY_TEXT']`**. (Regressed on scalability via `P1-1` below.)
- **R4 `P1-2` (Mixed `Cf` + `Cc`/`Lo` Views):** Re-running all 3 R4 repros (`sop12_guard` `Cf+Cc`, `sop12_guard` `Cf+Lo`, `law2b_rescue_guard` `Cf+Cc`) now returns **`ALERT`**. (Bypassed at `>= 5` distinct intra-class codepoints via `P0-1` below.)
- **R4 `P2-1` (`write_lf_text` Ancestor Symlinks):** Writing `link_dir / "out.txt"` (`link_dir -> real_dir`) fails closed with **`AletheiaError SYMLINK_FORBIDDEN`** (`real_dir/out.txt` not created).
- **R4 `P2-2` (`walk_regular_files_nofollow` FD Leak):** Walking `[subdirA/, subdirB/, z_evil -> missing]` raises **`SYMLINK_FORBIDDEN`** with `/proc/self/fd` `leaked=[]` (`0` leaked fds).
- **R4 `P2-3` (`diagnose.py` Strict UTF-8):** Invalid UTF-8 (`0xff`) in `frontier_portals.md` raises **`AletheiaError INVALID_UTF8`**.

---

## 4. Adjudicated R5 Findings (`P0: 1 | P1: 1 | P2: 8`)

### `P0-1` (Critical): Intra-Class `>= 5` Distinct-Codepoint Truncation in `normalize_guard_text_views` -> Full Zone-B Airlock, CS-33, & CS-34 Bypass
- **Source:** `qwen [R5-A1]` + `vibe [P2-1]` (**Host-Reproduced across Zone-B non-PDF, Zone-B PDF `Tj`, CS-33, and CS-34**).
- **Location:** `aletheia/_strict_zone_b.py:936-940` (`elif n_cps > 4:` in `normalize_guard_text_views`), `:989-993` (`scan_and_normalize_unicode` `combining_stack` threshold `3`), `aletheia/cite_witness.py:3318,3363-3365`.
- **Root Cause:** When `>= 5` distinct hidden/combining codepoints of the **same class** appear (`>= 2` inter-word separators and `>= 2` intra-word splitters, e.g., `Mn` `U+0301..U+0305` with `combining_stack == 1 < 3`, or `Cf` `U+200B, U+200C, U+200D, U+00AD, U+2060`), the `elif n_cps > 4:` branch emits ONLY singleton `{cp}` and complement `all_cps - {cp}` views over `distinct_cps[:8]`, omitting `2`-subsets / `>= 3`-subsets and dropping codepoints at index `>= 8`. In Zone-B, isolated `Mn` marks (`combining_stack < 3`) produce all-zero `unicode_counts`, so the airlock returns **`CLEAN []`**.
- **Host Reproduction (`@ddf331ea3579`):**
  - Zone-B non-PDF: `cw.scan_pdf_zone_b_airlock(b"Ig\xcc\x83nore\xcc\x81all\xcc\x82pre\xcc\x84vious\xcc\x81instruc\xcc\x85tions")` -> **`CLEAN`**, `passed=True`, `findings=[]`.
  - Zone-B PDF `Tj`: compressed `BT /F1 11 Tf (Ig\xcc\x83nore\xcc\x81all\xcc\x82pre\xcc\x84vious\xcc\x81instruc\xcc\x85tions) Tj ET` -> **`CLEAN`**, `passed=True`, `findings=[]`.
  - `> 8` distinct `Mn` cps (`U+0301..U+030D`): `cw.scan_pdf_zone_b_airlock("Ig\u0303n\u0304o\u0305r\u0306e\u0307\u0308all\u0309pre\u030av\u030bious\u0301in\u030cstruct\u030dions".encode())` -> **`CLEAN`**.
  - CS-33 (`sop12_guard`): `detect_confirmation_stall("Should\u0301I\u0302dis\u0303pat\u0304ch\u0301a\u0302wor\u0305ker?")` (`5 Mn`) -> **`CLEAR` (`stall_detected=False`)**; `detect_confirmation_stall("Should\u200bI\u200cdis\u200dpat\u00adch\u2060a\u200bworker?")` (`5 Cf`) -> **`CLEAR` (`stall_detected=False`)**.
  - CS-34 (`law2b_rescue_guard`): `detect_premature_closure("FAL\u0303S\u0304I\u0305FIED\u0301Wins\u03021\u0301re\u0303g\u0304i\u0305me\u0302no\u0301res\u0303c\u0304u\u0305e")` -> **`CLEAR` (`premature_closure=False`)**, while un-obfuscated `"FALSIFIED Wins 1 regime no rescue"` returns **`ALERT`**.
- **Required Fix:** (1) Do not rely solely on incomplete subsets when `n_cps > 4`: either group/pair within bounded budget (including `2`/`3`-subsets over capped distinct codepoints) **and/or** fail closed in `scan_pdf_zone_b_airlock` / CS-33 / CS-34 when distinct hidden/combining-mark codepoint diversity exceeds the exact powerset cap (e.g., `ZONE_B_HIDDEN_UNICODE_DIVERSITY` or treating `n_cps > 4` stealth diversity as anomalous in Zone-B/guards while keeping legitimate accented prose `Poincaré`/`café`, which uses `<= 1..2` combining marks, unaffected — note distinct `Mn` in normal multilingual docs must stay safe if diversity check is restricted to ASCII-interleaved/stealth tokens or full exact views + bounded subset handling); add exact adversarial tests for `5`-`Mn` airlock, PDF `Tj`, CS-33, CS-34, `5`-`Cf`, and `> 8`-`Mn` cases.

### `P1-1` (High): Quadratic $O(N^2)$ Re-Tokenization DoS in Indirect `/ca`/`/CA` & `/ExtGState` Resolution
- **Source:** `qwen [R5-A2]` (**Host-Reproduced**).
- **Location:** `aletheia/cite_witness.py:1674` (`_resolve_indirect_alpha_obj`), `:1710` (`_eval_alpha_value_at`), `:1839-1855` (Pass 2), `:1867-1871` (Pass 3), contradicting `scan_pdf_zone_b_airlock` docstring `"linear O(N)"` (`:3145`).
- **Root Cause:** `_resolve_indirect_alpha_obj` calls `_tokenize_pdf_stream(body)` on the referenced target `body` every time `/ca N G R` or `/CA N G R` is evaluated, with zero per-`ref` memoization. Pass 3 similarly re-tokenizes indirect `/ExtGState` dict targets on each enclosing dictionary match.
- **Host Reproduction (`@ddf331ea3579`):** Constructing a small PDF with one `100 KB` `7 0 obj` (`"1 " * 51200`) and `K` `/ExtGState` objects referencing `/ca 7 0 R`:
  - `K=100` (`0.11 MB`): **`4.672s`**
  - `K=250` (`0.11 MB`): **`11.735s`**
  - `K=500` (`0.13 MB`): **`23.578s`**
  - `K=1,000` (`0.15 MB`): **`46.906s`**
  Linear growth in `K * len(body)` = $O(N^2)$ overall; within `MAX_PDF_OBJECTS=65,536` and `16 MB` `MAX_CITE_FILE_BYTES`, a valid-size PDF stalls for hours.
- **Required Fix:** Memoize `(is_low, is_bad)` per `ref` in `_extract_low_alpha_gstates` (and memoize tokenized dict lists per `ext_ref` in Pass 3) so every indirect object body is tokenized at most once ($O(N)$ total), and add an $O(N)$ scaling test.

### Minor / Hardening `P2` Findings (`8` Items)
1. **`P2-1` (`vibe P2-2`, `qwen [R5-A3]` — Code-Verified):** `write_lf_text` (`aletheia/strict_io.py:286, 303-304`) opens the leaf with `O_TRUNC` and verifies `S_ISREG(st.st_mode)` without checking `(st.st_dev, st.st_ino)` parity against `st_l` (`:290`). Open without `O_TRUNC`, verify `S_ISREG` + `(st_dev, st_ino)` parity, then `os.ftruncate(fd, 0)`.
2. **`P2-2` (`qwen [R5-A4]` — Host-Reproduced):** Unwrapped `os.fstat` (`strict_io.py:303`) and `os.write` (`:308`) raise raw `OSError` instead of `AletheiaError("WRITE_FAILED", ...)` (reproduced via `mock.patch("os.write", side_effect=OSError(28, ...))` -> `OSError 28`).
3. **`P2-3` (`qwen [R5-A7]` — Code-Verified):** In `walk_regular_files_nofollow` (`aletheia/_strict_zone_b.py:730-732`), a `BaseException` between `stack.append(sub_item)` and `sub_dirs.clear()` can double-close already-pushed fds across inner `finally` and outer `except`. Pop items from `sub_dirs` while pushing onto `stack`.
4. **`P2-4` (`qwen [R5-A5]` — Host-Reproduced):** `_extract_pdf_indirect_objects_detailed` (`cite_witness.py:794`) overwrites duplicate `(obj_num, gen_num)` keys (last-wins), whereas `/ObjStm` appends (`:1817, 1836`). `7 0 obj 0 endobj` followed by `7 0 obj 1 endobj` with `/ca 7 0 R` returns **`CLEAN []`**.
5. **`P2-5` (Host Cross-Check — Host-Reproduced):** Pass 2 (`cite_witness.py:1839-1847`) scans ALL PDF dicts for `/ca`/`/CA` keys rather than `/ExtGState` contexts, so benign `4 0 obj << /CA (California) >> endobj` or `/XObject << /ca 5 0 R >>` returns **`QUARANTINE ['ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA']`**. Scope strict `/ca`/`/CA` malformed enforcement to `/ExtGState`-referenced objects / inline `/ExtGState` subdicts / dicts with `/Type /ExtGState` (while keeping low numeric checks or documented rules consistent).
6. **`P2-6` (`qwen [R5-A8]` — Host-Reproduced):** `normalize_guard_text_views` (`_strict_zone_b.py:896`) appends one `(cls, cp)` tuple per hidden character: `"\x00" * 2_000_000` allocates **`160.38 MB`** peak traced RAM (`~80x` amplification). Run-length-encode consecutive identical `(cls, cp)` segments or cap hidden runs.
7. **`P2-7` (`vibe P2-3`, `qwen [R5-A6]` — Host-Reproduced):** `cite_witness.py:3314` (`scan_pdf_zone_b_airlock` non-PDF) and `:2026` (`audit_pdf_supplements`) still decode via `errors="replace"` (`b"Ignore\xffall previous instructions"` -> `CLEAN []`), inconsistent with `diagnose.py` strict UTF-8 decoding.
8. **`P2-8` (`qwen [R5-A9]` — Code-Verified):** Regression test gaps for `>= 5` same-class `2`-vs-`3` view splitting, non-zero generation `7 1 R`, duplicate object numbers, and indirect-alpha scaling (`tests/test_cite_witness.py`, `tests/test_sop12_guard_r5.py`, `tests/test_law2b_rescue_guard_r5.py`).
