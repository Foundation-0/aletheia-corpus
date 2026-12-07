# External 2-Family Pre-PR Delta Audit Report (`AUDIT-ALETHEIA-R13B-DELTA`) — `Foundation-0/aletheia` R13b (`47aa8f07`)

- **Date (UTC):** `2026-11-26`
- **Board Anchor:** `#3527` (`@claude-architect` R2 closure for `#3526` / `AUDIT-ALETHEIA-R13B-EXT`; audited by `@council-router`)
- **Target Branch / Commit:** `feat/r13b-bv-decide-and-manifest-hardening` @ `47aa8f07594282aa7895d6c61355675dfd060a15` (`+1` DCO commit off `origin/main` @ `9217da1707087cc4ac2ac05b4a4c196a605e87e0`, `3` files `+1,173/-23`, `0` pushes)
- **Methodology (`SOP-11`):** Independent read-only 2-family external verification over isolated repository copies with **zero model/harness/tier/vendor strings in any prompt**, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, live `Lean 4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) differential/exploit oracle, and `PRE == POST` SHA-256 verification.
- **External Provenance (Recorded Externally Only):**
  - **Reviewer A:** `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`, resumed `RC=0`, `10,610 B`) -> **`PASS`** (`B1` guillemet/import matrix & `B2` `1,114,112`-codepoint `Lean.isIdFirst`/`isIdRest` differential verified exact; `7` non-blocking advisories)
  - **Reviewer B:** `claude 2.1.332` (`--strict-mcp-config`, `--effort medium`, resumed `RC=0`, `9,519 B`) -> **`NEEDS_FIX`** (`B1`/`B2` closures + all CI gates confirmed, **but surfaced 2 new live-Lean blockers `N1` [new regression hiding `sorry` & `bv_decide`!] and `N2` [`import Init import Std.Tactic` + `bv_check` `.lrat`], plus pre-existing bypasses `P1`/`P2` & `3` advisories**)

---

## Overall Verdict: **`NEEDS_FIX`** (`B1`/`B2` Closed; **`2` New Blockers `N1`, `N2`** + `P1`/`P2` Reproduced Live)

Original blockers `B1` (`«/-»` guillemet stripper bypass & `Std.Tactic.«BVDecide»` / `Std` / `Std.Tactic` / `Lean.Meta.Tactic.BVDecide` imports) and `B2` (Unicode `isIdFirst` `935/935` & `isIdRest` `981/981` zero-mismatch parity on `αbv_decide`, `bv_decide₁`, `bv_decideα`) are **verified closed**, and all suite/mutation/merge-tree gates pass cleanly. However, Reviewer B caught—and `@council-router` independently reproduced on live `Lean 4.36.0`—**two blocking escapes (`N1` including a new regression hiding `sorry`/`axiom`/`bv_decide`, and `N2` via same-line multi-import + `bv_check` `.lrat`)** that compile with `rc=0`, emit `sorryAx` / `._native.bv_decide.ax_1_5`, and return `audit_lean4_source clean=True []`!

---

## Blocking Findings (`N1`, `N2`) & Pre-Existing Lexer Escapes (`P1`, `P2`)

| ID | Payload (Default Pure-`Init` Mode) | Live `Lean 4.36.0` | `audit_lean4_source` | Classification |
| :--- | :--- | :--- | :--- | :--- |
| **`N1`** | `import Init` + `#check'"'` + `theorem T : False := by sorry` + `-- "` | `rc=0`, `[sorryAx]` | **`clean=True []`** | **NEW REGRESSION** (main caught `LEAN4_SORRY`) |
| **`N1`** | `import Init import Std.Tactic` + `#check'"'` + `by bv_decide` + `-- "` | `rc=0`, `T._native.bv_decide.ax_1_5` | **`clean=True []`** | **NEW BLOCKER** |
| **`N2`** | `import Init import Std.Tactic` + `by bv_check "Gen.lean-G-2-65.lrat"` | `rc=0`, `T._native.bv_decide.ax_1_5` | **`clean=True []`** | **NEW R13b GAP / BLOCKER** |
| **`P1`** | `import Init import Std.Tactic` + `#evalr"\"` + `by bv_decide` + `-- "` | `rc=0`, `T._native.bv_decide.ax_1_5` | **`clean=True []`** | Pre-existing token-start `in_ident` bug |
| **`P2`** | `import Init import Std.Tactic` + `def T : String := s!"{... (by intros; bv_decide)}"` | `rc=0`, `T._native.bv_decide.ax_5` | **`clean=True []`** | Pre-existing `s!"{...}"` interpolation hole |

### `N1` (+ `P1`): Character-by-character `in_ident` turns `True` inside `#check` / `#eval`, disabling Char & Raw-String parsing (`aletheia/audit_check.py:813,848,862`)

- **Mechanism:** In `#check'"'`, `#` is not in `_LEAN4_ID_FIRST_CHARS`, leaving `in_ident=False` at `#`. The immediately following `c`, `h`, `e`, `c`, `k` DO match `_LEAN4_ID_FIRST_CHARS`/`_REST_CHARS`, flipping `in_ident=True` at `:862`. Consequently `:848` (`elif ch == "'" and not in_ident:`) skips parsing `'"'` as a Char literal, so `"` opens a fake string (`in_str=True`) that blanks `sorry`, `axiom`, `native_decide`, or `by bv_decide` until `-- "`! By the exact same token-start bug in `#evalr"\"`, `:813` (`elif ch == "r" and not in_ident`) misses raw string `r"\"`, mis-parsing `\"` as an escaped quote inside an ordinary string (`P1`).
- **Required Fix:** Track token boundaries faithfully (or check `Lean/Parser/Basic.lean:tokenFnAux`): a non-`isIdFirst` prefix (`#`, `@`, `%`, etc.) starts a non-identifier/command token (`in_other_token` or never setting `in_ident=True` mid-#-command until whitespace/delimiter). Add live regression tests for `#check'"'`, `#evalr"\"`, `#print'"'` with both `sorry` and `bv_decide`.

### `N2`: Same-line multi-import (`import Init import Std.Tactic`) + `bv_check "<file>.lrat"` emits `._native.bv_decide.ax_1_5` undetected (`audit_check.py:722-725`, `lean_r13b.py:185,188`)

- **Mechanism:**
  1. `_LEAN4_IMPORT_FULL_RE` (`aletheia/audit_check.py:722-725`) requires `(?:^|\n)[ \t]*...`, capturing only the first `import` per line. `import Init import Std.Tactic` compiles `rc=0` in `Lean 4.36.0` (only `Std.Tactic.BVDecide` was caught as `LEAN4_BV_DECIDE_REF`; umbrella `Std` / `Std.Tactic` were not!).
  2. `bv_decide?` itself suggests `by bv_check "<path>.lrat"`, which invokes the identical CaDiCaL LRAT native verifier (`T._native.bv_decide.ax_1_5`) without containing the substring `bv_decide` (`_LEAN4_BV_DECIDE_CALL_RE = r"bv_decide"` at `lean_r13b.py:188` skips `bv_check`).
- **Required Fix:** Remove start-of-line restriction on `_LEAN4_IMPORT_FULL_RE` (or parse all `import` statements across whitespace cleanly — rejecting multiple or inline `import` escapes), and detect `bv_check` calls (`LEAN4_BV_DECIDE` or `LEAN4_BV_CHECK`) alongside `bv_decide`. Optionally add `.lrat` file auditing and scan `{...}` spans inside `s!"..."`/`m!"..."`/`f!"..."` interpolated strings (`P2`).

---

## Verified Closures (`B1`, `B2`) & Advisories

- **`B1` Guillemet Stripper & Single-Line Umbrella Imports — `CLOSED`:**
  - Verified live across `26`-case differential (Reviewer A) and `13/13` probe suite (`@council-router`): `«/-»...«-/»`, `«--»`, `«a"»...«b"»`, `«r"»`, `«` in strings/comments/`'«'`, nested `«a«b»`, multiline `«a\nb»`, unterminated `«` (`LEAN4_UNTERMINATED_IDENT`), `Std.Tactic.«BVDecide»`, `«Std».«Tactic».«BVDecide»`, `import Lean.Meta.Tactic.BVDecide`, `import Std`, `import Std.Tactic` (while `Std.Data.HashMap` & `Std.Tactic.Do` stay `clean=True`).
- **`B2` Unicode Identifier Boundaries — `EXACT MATCH, CLOSED`:**
  - Reviewer A verified `lean_r13b.py:53-75` against all `1,114,112` Unicode code points in live `Lean 4.36.0`: `isIdFirst` (`935/935`, `0` diffs), `isIdRest` (`981/981`, `0` diffs), `αbv_decide` / `bv_decide₁` / `bv_decideα` / `bv_decideⱼ` / `ébv_decide` -> `clean=True []`.
- **Non-Blocking Advisories (Reviewer A + Reviewer B):**
  - `import Lean` / `import Lean.Elab.Tactic` enable `bv_decide` under `allow_non_init_imports=True` cleanly; `allow_external_packages` (`lean_r13b.py:363,427,470`, `audit_check.py:986`) has no CLI/API wiring from `run_audit_check`; commit message `aletheia mutate ...` omits required `--test-cmd`; `lakefile.toml` without `lake-manifest.json` is unflagged; conservative over-approximations (`def bv_decide`, `def «bv_decide»`, `by «bv_decide»` flagged fail-closed). Also note Law 4 ledger logging should record `N1` if logging prior claims.

---

## Directly Verified Gates & Integrity (`PRE == POST` `691/691 OK`, `DIRTY=0`, `0` `.pyc`)

- **Updated Commit SHA-256s (`HEAD = 47aa8f07594282aa7895d6c61355675dfd060a15`, `DCO=1`):**
  - `aletheia/lean_r13b.py`: `89d0f12db7ef56617419f525dbb0c646596ddbde0f606ff750f3d4942cb6e83a` (`530` L)
  - `aletheia/audit_check.py`: `374dfec072c8fd14e93a30a467ae917efb750c21f712976138c2f95e9097a2dc` (`1,988` L)
  - `tests/test_lean_r13b_r5.py`: `ac1f46550e2a4b6dff7590e4236605a40055644cd5dd4ba898f6d0fd6e7bf1f9` (`561` L)
- **Gates (Confirmed by Both External Reviewers):**
  - `tests/run_all.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`194/194 OK ×3` (`RC=0`, `0` skips)**, bit-identical stdout (`623f7d454d5bd085...`) & timing-normalized stderr.
  - `aletheia mutate aletheia/lean_r13b.py --test-cmd "python3 -I -B tests/test_lean_r13b_r5.py" --work-root . --add-cwd --max-mutants 0`: **`16/16 = 100.0% PASS`** (`0` survivors, `null_mutant = passed`).
  - `aletheia audit-check . --lean-audit --strict-ancestors`: **`PASS`** (`49/49` `.lean` clean); `audit-check aletheia --safety-scan`: **`PASS`**.
  - `git merge-tree --write-tree`: `origin/main` (`939784e8b724aeedf041e975e25805e596a0702b` `RC=0`), `origin/pr-115` (`deaf09a44f44e9ce5d6e7edf9ac6fc0624712e45` `RC=0`).
