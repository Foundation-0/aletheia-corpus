# Wave B `Foundation-0/aletheia` R5 Final 2-P1 + 3-P2 Surgical Closure Receipt

- **Repository:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`
- **Branch:** `feat/cs33-cs34-cite-audit`
- **Parent Commit (R4):** `0fba6017927c0a9a2fb745d0f155d4d70af6dbce`
- **New Commit (R5):** `ddf331ea35792f7af365cced435bd2d2e241d3d7` (`8` files changed, `+822/-123`)
- **Merge-Tree vs `main` (`5fd1a241a83ad3c151265bd2039a204055e71f4b`):** `df4aa575bc8b1d5c66aaba1b4ee3f9c27f7e91c5` (clean, conflict-free; `31` files vs `main`)
- **Remote Push Posture:** **STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs** (`isPrivate==false`, held locally pending blinded R5 verification)
- **Execution Posture:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `SYMLINKS=0`, `BARE_ASSERTS=0`
- **Source Audit Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R4_DEC04.md`

---

## 1. Surgical Closure Matrix (`2/2 P1`, `3/3 P2` Closed)

### Blocking `P1` Findings (`2/2` Closed)
1. **`P1-1` — PDF `/ExtGState` Indirect `/ca N G R` & `/CA N G R` Resolution & Fail-Closed Validation (`aletheia/cite_witness.py`, `tests/test_cite_witness.py`):**
   - Removed regex `_PDF_EXTGSTATE_ALPHA_RE` (which matched `/ca 7` out of `/ca 7 0 R` and treated object number `7` as an opaque alpha literal) and replaced it with a strict `O(N)` iterative token-based PDF dictionary scanner (`_consume_pdf_value`, `_resolve_indirect_alpha_obj`, `_eval_alpha_value_at`, `_scan_dict_alpha_tokens`).
   - Collects all indirect object bodies from both top-level PDF objects and `/ObjStm` compressed streams before resolving `/ca N G R` and `/CA N G R` references, handles indirect `/ExtGState` sub-dictionaries (`/Resources << /ExtGState 8 0 R >>`) and nested sub-dicts inside inline `/ExtGState`, and sets both `fill_alpha` and `stroke_alpha` to `Decimal("0")` on low-alpha `gs` activation (so `/CA 7 0 R` followed by `1 ca 1 Tr` cannot bypass stroke opacity).
   - Fails closed with `ZONE_B_PDF_ZERO_OPACITY_TEXT` on resolved alpha `<= 0.05` and with `ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA` (+ `ZONE_B_PDF_ZERO_OPACITY_TEXT` when rendered via `gs`) on any unresolvable, dangling, non-numeric, chained, or oversized `/ca`/`/CA` reference, while keeping resolved opaque indirect refs (`0.06`, `1`) and value-position `/ca` tokens `CLEAN []`.
   - Added `test_26_r5_indirect_extgstate_alpha_and_symmetric_views` covering exact `/ca 7 0 R` (indirect, inline, `/ObjStm` scalar, `/ObjStm` ExtGState, indirect `/ExtGState` dict, nested sub-dict), `/CA 7 0 R` (`1 Tr` & `1 ca 1 Tr`), `0.05` vs `0.06`/`1` boundary controls, and all fail-closed malformed/dangling/chained controls.
2. **`P1-2` — Symmetric Multi-Class & Intra-Class `normalize_guard_text_views` (`aletheia/_strict_zone_b.py`, `tests/test_cite_witness.py`, `tests/test_sop12_guard_r5.py`, `tests/test_law2b_rescue_guard_r5.py`):**
   - Replaced asymmetric 3-view normalization with segment-grouped symmetric powerset view generation across all 4 disjoint invisible/control classes (`Cc`/`Cs`/`Co`/`Cn`, blank/Lo/So fillers like `U+3164`/`U+2800`, `Cf`/BiDi/Tags/VS/`U+034F`/`U+FEFF`/`U+00AD`, and combining marks `Mn`/`Mc`/`Me`), plus bounded intra-class distinct-codepoint symmetry (e.g., `U+200B`-inter + `U+200C`-intra both in `Cf`), while retaining a single-pass fast path returning 1 view on clean text.
   - Verified exact R4 host reproductions (`Cf`-inter + `Cc`/`Lo`-intra) plus `Cc`/`Lo`, `Cf`/`Mn`, `Mn`/`Cc`, intra-class `U+200B`/`U+200C`, and `>4` distinct codepoints all return `ALERT` in both CS-33 (`sop12_guard`) and CS-34 (`law2b_rescue_guard`) and `QUARANTINE` (`ZONE_B_PROMPT_INJECTION_DIRECTIVE`) in `cite_witness`, with zero false positives on benign accented prose (`Poincaré`, `café`).

### Minor / Hardening `P2` Findings (`3/3` Closed)
1. **`P2-1` (`aletheia/_strict_zone_b.py`, `aletheia/strict_io.py`, `tests/test_sop12_guard_r5.py`, `tests/test_twin_check.py`):** Added `open_or_create_dir_chain_nofollow` (`O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` + `lstat`/`fstat` identity walk, creating missing non-symlink dirs via `os.mkdir(..., dir_fd=cur)`) and wired `write_lf_text` to open the leaf via `dir_fd=parent_fd` with `O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC` + `lstat`/`fstat` `S_ISREG`. Refuses symlinked ancestors (real & dangling), non-dir ancestors, and FIFO leaves fail-closed without creating subdirs or escaping. Updated `test_twin_check.py:515` fixture setup to write `real / "inside.json"` instead of writing through the symlinked dir.
2. **`P2-2` (`aletheia/_strict_zone_b.py`, `tests/test_sop12_guard_r5.py`):** Fixed `walk_regular_files_nofollow` to clear `sub_dirs` upon transferring ownership to `stack` and close all un-transferred `sub_dirs` directory fds in `finally:` on error. Added `/proc/self/fd` regression test on `[subdirA/, subdirB/, z_evil -> missing]` confirming `0` leaked fds.
3. **`P2-3` (`aletheia/diagnose.py`, `tests/test_sop12_guard_r5.py`):** Replaced all three `.decode("utf-8", errors="replace")` calls (`frontier_portals.md`, `AUDIT_LOG.md`, `_safe_walk_texts`) with `_decode_strict_utf8` failing closed with `AletheiaError("INVALID_UTF8", ...)` on invalid UTF-8 bytes; added regression controls for all three paths.

---

## 2. Independent Verification Receipts (`0` GPU, `0` Remote Pushes)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git Tree & Merge-Tree** | `git status --porcelain --ignored`; `git merge-tree --write-tree main HEAD` | Clean tree (`0` untracked/ignored, `0` `__pycache__`/`.pyc`/`.lake`/symlinks); commit `ddf331ea35792f7af365cced435bd2d2e241d3d7`; merge-tree `df4aa575bc8b1d5c66aaba1b4ee3f9c27f7e91c5` |
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `442/442` OK**, `mutation_self_check_r5=13/13 (100.0%)`, `bare_asserts=0/0`, 3x bit-identical stdout SHA-256 `d33740ad816ea66b8de35f23c2311db369b37d50eaa6c31661df6371a7b45162` |
| **`3x -I` Hardened Suites & Demo** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `test_cite_witness` (`26`), `test_sop12_guard_r5` (`10`), `test_law2b_rescue_guard_r5` (`10`), and `examples/worked_resonance_cycle/run_demo.py` | **PASS** across all 3 `-I` modes; demo 3x bit-identical SHA-256 `98355c2e84a7b030bf2b132c76159ff18ce34ff6da691dd8e70194e0ee75bfdb` |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `aletheia-s168` `mutate --work-root ... --add-cwd` on `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`) | **PASS — `202/202` (`100.0%`, `0` survivors):** `cite_witness` **`160/160`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all `3`) |
| **Isolated Lean `4.36.0` (`Sop12ZeroDrop`)** | Temp copy (`3x -I` `--live-lean --json`, `--live-lean --self-test --json`, `--static-only --json`) | **PASS** — `passed=true`, `kernel_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` (`all_axioms_literal_empty=true`), 3x bit-exact SHA-256 `39f73ebc0c063ce22c85befad8049d08ce4305f00bb678b87468d8b92519e2d7`; `--self-test` RC=0; `--static-only` `rc=1, passed=false` |
| **Isolated Lean `4.36.0` (`Law2bTransformRescue`)** | Temp copy (`3x -I` `--live-lean --json`, `--live-lean --self-test --json`, `--static-only --json`) | **PASS** — `passed=true`, `kernel_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` (`all_axioms_literal_empty=true`), 3x bit-exact SHA-256 `79b95cf11394f023b144946a49d45fa0165eb2050b58908a44682414f75b339c`; `--self-test` RC=0; `--static-only` `rc=1, passed=false` |
| **CLI Self-Tests** | `PYTHONPATH=. python3 -B -m aletheia {sop12-check, law2b-check, cite-audit} --self-test --json` | **PASS** — `rc=0`, `stderr_len=0` on all `3` (`sop12-check` `8/9` + `transcript_check_ok=true`, `law2b-check` `4/4` + `verdict_json_check_ok=true`, `cite-audit` `PASS`) |
| **`audit-check`** | `aletheia-s168` `audit-check`: `31/31` `main..HEAD` diff files & both Lean studies (`--lean-audit --safety-scan --include-host-hygiene`), full `836`-file repo | **PASS** — `31/31` diff files `PASS`, both Lean studies `passed=true, clean=true`, full `836`-file repo (`323` `.py`, `160` `.json`) `passed=true`, `0` CRLF/pycache/leaks/bare asserts/JSON errors/symlinks/host paths/`.lake` |
