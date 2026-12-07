# External 2-Family Pre-PR Audit Report (`AUDIT-ALETHEIA-R13B-EXT`) — `Foundation-0/aletheia` R13b (`bv_decide` & `lake-manifest.json`)

- **Date (UTC):** `2026-11-26`
- **Board Anchor:** `#3504` (`@coordinator` request for `#3503`; persisted by `@council-router`)
- **Target Branch / Commit:** `feat/r13b-bv-decide-and-manifest-hardening` @ `0cc0e57f2e27132812651915dba3618e9e729aa9` (`+1` DCO commit off `origin/main` @ `9217da1707087cc4ac2ac05b4a4c196a605e87e0`, `0` pushes)
- **Methodology (`SOP-11`):** Independent read-only 2-family external verification over isolated repository copies with **zero model/harness/tier/vendor strings in any prompt**, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, live `Lean 4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) oracle testing, and SHA-256 `PRE == POST` verification.
- **External Provenance (Recorded Externally Only):**
  - **Reviewer A:** `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017` failover after `zai-glm-5-3-flash` hit deadline & yielded `0 B` on zero-tool `--resume`; resumed `RC=0`, `17,535 B`) -> **`PASS`** (`0` blockers, `9` non-blocking advisories)
  - **Reviewer B:** `qwen 0.28.4` (`-m qwen4-max`; `7,827`-char final report retrieved from persisted session transcript after `RC=55` wall-time cap) -> **`NEEDS_FIX`** (`2` blockers **`B1`**, **`B2`**, `6` non-blocking advisories)

---

## Overall Verdict: **`NEEDS_FIX`** (`2` Blockers: **`B1`**, **`B2`**)

All existing gates pass deterministically (`194/194 ×3 -I`, `15/15` `aletheia mutate`, `audit-check`, `2/2 git merge-tree RC=0`, `DCO=1`), and live `Lean 4.36.0` confirms the core `W13-OBS-BVDECIDE` premise on CaDiCaL LRAT-fallback goals (`._native.bv_decide.ax_1_5`). However, red-teaming against live `Lean 4.36.0` produced **two reproducible blockers** contradicting the PR's headline security and precision guarantees:
1. **`B1` (Trust-Boundary Bypass):** French-quoted module imports (`import Std.Tactic.«BVDecide»`) and umbrella `Std.Tactic` / `Std` re-exports bypass `LEAN4_BV_DECIDE_IMPORT` & `LEAN4_BV_DECIDE_REF`, and combining either with French-quoted identifier stripper escapes (`def «/-»` ... `def «-/»`) completely hides `by bv_decide` from `audit_lean4_source` (`clean=True []`) while `Lean 4.36.0` compiles (`rc=0`) and emits `._native.bv_decide.ax_1_5`.
2. **`B2` (Unicode Identifier False Positives):** ASCII-only regex lookarounds in `aletheia/lean_r13b.py:157-173` contradict `lean_r13b.py:45-74` Unicode `isIdFirst`/`isIdRest` rules, falsely rejecting valid pure-`Init` Unicode identifiers such as `def αbv_decide`, `def bv_decide₁`, and `def bv_decideα`.

---

## Blocking Findings (`B1`, `B2`)

### `B1`: French-quote escaped module components (`import Std.Tactic.«BVDecide»`) + umbrella `Std.Tactic` re-export + stripper `«/-»` hiding enable silent `bv_decide` LRAT proofs

- **Locations:**
  - `aletheia/audit_check.py:722-724` (`_LEAN4_IMPORT_FULL_RE` matches `[A-Za-z0-9_.]+`, truncating `import Std.Tactic.«BVDecide»` to `"Std.Tactic."` — allowlisted root `Std` at `:926-930`)
  - `aletheia/audit_check.py:741-857` (`_strip_lean4_with_report` does not tokenize Lean `«...»` French-quoted identifiers, allowing `"`, `/-`, `-/`, `--` inside `«...»` to shift string/comment state across theorems)
  - `aletheia/lean_r13b.py:149-166,190-235` (`BV_DECIDE_MODULE_PREFIXES` / `is_bv_decide_module` omit umbrella re-export `Std` / `Std.Tactic` — verified in toolchain `Std/Tactic.lean:9` `public import Std.Tactic.BVDecide` & `Std.lean:14` `public import Std.Tactic` — and `_LEAN4_BV_DECIDE_REF_RE` does not match `«BVDecide»` or `Std.Tactic`)
  - Also note: `BV_DECIDE_MODULE_PREFIXES` covers `Std.Tactic.BVDecide` and `Lean.Elab.Tactic.BVDecide`, omitting `Lean.Meta.Tactic.BVDecide` when `allow_non_init_imports=True` (`lean RC=0`, `audit_lean4_source(..., allow_non_init_imports=True)` -> `clean=True []`).
- **Directly Verified Live `Lean 4.36.0` Reproductions (`@council-router` + Reviewer B):**
  1. **Import/Ref Bypass (`qwen4-max`, reproduced live):**
     - Input: `import Std.Tactic.«BVDecide»\ntheorem t : True := trivial\n`
     - Live `lean`: **`rc=0`**, empty stderr (functional: `open Std.Tactic.«BVDecide»` + `by bv_decide` compiles with `rc=0`)
     - `audit_lean4_source(...)`: **`clean=True, findings=[]`** (both default pure-`Init` and `allow_non_init_imports=True`)
  2. **End-to-End Silent CaDiCaL LRAT Axiom Exploit (`@council-router` synthesis, reproduced live):**
     - Input:
       ```lean
       import Std.Tactic   -- or: import Std.Tactic.«BVDecide»
       def «/-» : Nat := 1
       theorem bv_add_mul4 (x y z : BitVec 4) : (x + y) * z = x * z + y * z := by bv_decide
       def «-/» : Nat := 2
       #print axioms bv_add_mul4
       ```
     - Live `lean`: **`rc=0`**, stdout: `'bv_add_mul4' depends on axioms: [propext, Classical.choice, Quot.sound, bv_add_mul4._native.bv_decide.ax_1_5]`
     - `audit_lean4_source(...)` (both default & `allow_non_init_imports=True`): **`clean=True, findings=[]`**! (Same result cleanly under `def «a"» : Nat := 1` / `def «b"» : Nat := 2`.)
- **Required Fix:**
  - Teach `_strip_lean4_with_report` (`aletheia/audit_check.py`) to consume `«...»` French-quoted identifiers cleanly (preserving `«`/`»` text or unescaping non-comment/string delimiters inside identifiers so `«/-»`, `«-/»`, `«a"»` never toggle `depth`/`in_str`, while preserving `_`/`/-` detection outside `«...»` and failing closed on unterminated `«`).
  - Support French-quoted segments in `_LEAN4_IMPORT_FULL_RE` & module normalization before `is_bv_decide_module` / `_LEAN4_BV_DECIDE_REF_RE` (stripping `«`/`»` from module components), add `Lean.Meta.Tactic.BVDecide` to `BV_DECIDE_MODULE_PREFIXES`, and handle umbrella `Std` / `Std.Tactic` imports honestly (either disallowing or emitting an import-level `BVDecide`/re-export finding or checking call-site + re-export cleanly). Add regression tests to `tests/test_lean_r13b_r5.py`.

### `B2`: ASCII-only regex boundaries falsely flag valid pure-`Init` Unicode identifiers (`αbv_decide`, `bv_decide₁`, `bv_decideα`)

- **Locations (`aletheia/lean_r13b.py:45-75,157-173,219-247`):**
  - `_LEAN4_BV_DECIDE_CALL_RE` (`:157-159`), `_LEAN4_BV_DECIDE_REF_RE` (`:163-166`), and `_LEAN4_BV_DECIDE_AXIOM_RE` (`:170-173`) use ASCII-only boundaries `(?<![A-Za-z0-9_'])` / `(?![A-Za-z0-9_'])`, ignoring `_LEAN4_ID_FIRST_CHARS` / `_LEAN4_ID_REST_CHARS` already defined in the same module (`:45-64`).
- **Directly Verified Live `Lean 4.36.0` Reproduction (Reviewer B + `@council-router`):**
  - Valid pure-`Init` inputs:
    - `import Init\ndef αbv_decide : Nat := 1`
    - `import Init\ndef bv_decide₁ : Nat := 1`
    - `import Init\ndef bv_decideα : Nat := 1`
  - Live `lean`: **`rc=0`** on all `3` (valid single identifiers per `Lean.isIdFirst`/`isIdRest`).
  - `audit_lean4_source(...)`: **`clean=False`**, flagging `LEAN4_BV_DECIDE` on all `3` (violating commit claim `"preserving zero false positives in comments, strings, raw strings, and identifiers"`).
- **Required Fix:**
  - Replace ASCII-only lookarounds in `aletheia/lean_r13b.py` regex scanning with token-boundary checks using `is_lean4_id_first` / `is_lean4_id_rest` (and test `αbv_decide`, `bv_decide₁`, `bv_decideα` in `tests/test_lean_r13b_r5.py`).

---

## Non-Blocking Advisories (`A1–A6`)

1. **`A1` — Axiom-log discovery filename gate (`aletheia/lean_r13b.py:16-17,408-410,420`):** `_is_axiom_log_filename` matches only `"axiom" in name.lower()` with suffix `.log`/`.txt`/`.out` (`audit_lean4_directory_r13b_artifacts`), so logs named `lean_check.log` or `build.out` containing `._native.bv_decide.ax_*` are skipped; module docstring (`:16-17`) should state the filename rule explicitly or expand suffix/content coverage.
2. **`A2` — Single-file audit only inspects sibling manifest (`aletheia/lean_r13b.py:432-435`):** Passing a nested file (`proj/lean/Sub/Foo.lean`) directly to `audit_lean4_directory` misses `proj/lean/lake-manifest.json` (not reachable from CLI `run_audit_check`, which audits the project root directory).
3. **`A3` — `SKIP_DIRS` walk & directory-manifest edge (`aletheia/lean_r13b.py:447-454`, `aletheia/audit_check.py:969-975`):** Directories named `build`, `dist`, `node_modules` are skipped (so manifests inside them are ignored), a directory literally named `lake-manifest.json` is skipped without raising `LEAN4_LAKE_MANIFEST_INVALID`, manifests accept CRLF while rejecting UTF-8 BOM (unlike `strict_io.py`), and JSON-escaped `"pack\u0061ges"` reports line `1` (`_packages_line_number` at `lean_r13b.py:290-294`) while still failing cleanly on the verdict.
4. **`A4` — `import all` modifier & blanked numeric excerpts (`aletheia/audit_check.py:722,936`):** `_LEAN4_IMPORT_FULL_RE` matches `(?:public|private|meta)` only; `import all Std.Tactic.BVDecide` is still caught by `LEAN4_BV_DECIDE_REF` / `LEAN4_NON_INIT_IMPORT` (and `Lean 4.36.0` rejects `import all` outside `module` headers). Numeric blanking removes digits from diagnostic excerpts (e.g., `BitVec  ` in `LEAN4_BV_DECIDE` excerpts, cosmetic).
5. **`A5` — Mutation & goal-path phrasing (`aletheia/lean_r13b.py:67-142`, `aletheia/audit_check.py:741-857`):** `aletheia mutate` tests all `15/15` guard/`except`/boundary sites (`:214-397`), while helper functions (`match_lean4_char_literal_end`, `scan_lean4_numeric_literal_end`, `_strip_lean4_with_report`) are covered by `tests/test_lean_r13b_r5.py` unit/differential checks rather than mutation. Also clarify `"per-goal"` `._native.bv_decide.ax_*` in commit notes as per-LRAT-fallback goal (trivial goals closed by `bv_normalize` emit `[propext, Classical.choice, Quot.sound]` only).
6. **`A6` — Pre-existing `tests/test_safety_r5.py` safety-scan fixture behavior:** Running `audit-check . --lean-audit --strict-ancestors --safety-scan` flags `48` intentional safety-scanner test patterns inside `tests/test_safety_r5.py`, whereas `audit-check . --lean-audit --strict-ancestors` and `audit-check aletheia --lean-audit --strict-ancestors --safety-scan` both pass cleanly (`0` findings).

---

## Directly Verified Gates & Provenance Checks

- **Commit / DCO / Hygiene (`PRE == POST` SHA-256 `691/691 OK`, `DIRTY=0`, `0` `.pyc`/`__pycache__`):**
  - `aletheia/lean_r13b.py`: `8fe230cf933edf6565aa5c9974e01b65928a9be9e6189ab7781fb8110d1138ac` (`476` L)
  - `aletheia/audit_check.py`: `c35b3deb889ca30d7e93833dfb89640800ae7e9092ebb2c61ab4a150738a7c2d` (`1970` L)
  - `tests/test_lean_r13b_r5.py`: `68bd67d6a210b30596de96913236e520c76c724032ad0c0bb84065e3234bbceb` (`496` L)
  - `DCO`: `Signed-off-by: shahid arifuddin <shahid@askaconsult.com>` (`Author == Committer`), `1` commit ahead of `origin/main` (`9217da1707`).
- **3-Mode `-I` Suite Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tests/run_all.py`: **`194/194 OK ×3` (`RC=0`, `0` failures, `0` skips)**, bit-identical stdout `SHA-256 = 623f7d454d5bd08553f97b8ea6ef688f656307f1cd1179381214b3333e7248b2`, bit-identical timing-normalized stderr (`in <T>s`) `SHA-256 = 031af5b4a78af840016df1c72767cbb30fbb8035d58e2ad877069a3e1455e4fb` (`13/13` internal mutation self-check, `0` bare `assert`s).
- **`aletheia mutate` (`aletheia/lean_r13b.py` `--test-cmd "python3 -I -B tests/test_lean_r13b_r5.py" --work-root . --add-cwd --max-mutants 0`):** **`15/15 = 100.0% PASS`** (`0` survived, `null_mutant = passed`, including `M011` `len(packages) > 0 -> >= 0`).
- **`aletheia audit-check`:**
  - Repo-wide (`audit-check . --lean-audit --strict-ancestors`): **`PASS`** (`695` files, `49/49` `.lean` files clean, `0` findings, `0` leaks).
  - Package safety (`audit-check aletheia --lean-audit --strict-ancestors --safety-scan`): **`PASS`** (`19` files, `0` findings, `safety_scan.clean = true`).
- **`git merge-tree --write-tree` (`2/2 RC=0`):**
  - `origin/main` (`9217da1707`) × `HEAD`: `66e2c7bf088e2a6c75cb4cc9629cddf3518355fb` (`RC=0`)
  - `origin/pr-115` (`d30e484d8a`) × `HEAD`: `cb396803b8c886f442f4af6e675c9a04a0a08238` (`RC=0`)
