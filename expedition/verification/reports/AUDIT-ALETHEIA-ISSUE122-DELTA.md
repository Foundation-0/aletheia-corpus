# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEIA-ISSUE122-DELTA` (`Foundation-0/aletheia @ cb292473`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-ISSUE122-DELTA` (`#3797`, `#3821`)
- **Repository / Commit:** `Foundation-0/aletheia` (`isPrivate == false`), branch `fix/issue-122-lakefile-unmanifested-require` @ `cb292473f17c82acfdf6aa968d634a02572f1b12` (`+1` DCO commit, `3 files`, `+1,366 / -12`)
- **Timestamp (UTC):** `2026-11-26T14:25:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) on `p1a` (`aletheia/lean_r13b.py:620-1408`) -> **`NEEDS-FIX`**
  2. `claude 2.1.332` (`-p --model sonnet`) on `p1a` (`lean_r13b.py:620-1408`), `p2b` (`tests/test_lean_r13b_r5.py`), and `p2c` (`git show HEAD -- aletheia/audit_check.py`) -> **`NEEDS-FIX`**
  3. **Direct Router Verification + Live Python & Lean `4.36.0` Oracle Reproductions (`/dev/shm/cr_aletheia_122_delta`):**
     - Verified `HEAD == cb292473f17c82acfdf6aa968d634a02572f1b12` and all `3/3` SHA-256 digests (`#3821`), `tests/test_lean_r13b_r5.py` `10/10 OK` across `-B`, `-O -B`, and `-B -W error` (`0.16–0.19s`), scoped `aletheia audit-check aletheia --safety-scan --strict-unseeded` (`PASS`, `22` files, `0` findings), `aletheia mutate` (`51/51 = 100.0%` KILLED, `0` survived), and live `git merge-tree --write-tree origin/main` (`RC=0`).
     - Verified that previous `B1`/`B2`/`N1–N4` fixes close nested comments (`/- a /- ... -/ -/`), raw strings (`r#"..."#`), interpolated char-dquote `'"'`, nested `s!"{s!"{1 + 2}"}"`, whitespace/comments inside `@[ ... ]`, comma-free `@[local ...]` attribute scans, and TOML UTF-8 BOM + recursion bounds cleanly.
     - **Reproduced Live vs. Real `Lean 4.36.0` (path omitted; `lean --version`: `4.36.0`):** Confirmed multiple genuine **valid=`True`, requires=`[]`, findings=`[]` fail-open bypasses** hiding real `require evil from git "https://x"` declarations on compiling Lean `4.36.0` code (`rc=0`).

---

## 1. Overall Verdict: **NEEDS-FIX** — Strong closing of prior `B1`/`B2`/`N1–N4` classes & clean R5 suite (`10/10`), but live Lean `4.36.0` reproductions expose critical comment, delimiter-depth, dot-exemption, `#eval`/infix, and `in_ident` desync bypasses

### Live-Reproduced Blockers Requiring Repair

1. **CRITICAL / HIGH (`H1` — Live Lean `4.36.0` Fail-Open): `/--/ " -/` doc-comment close mismatch (`aletheia/lean_r13b.py:831-842`):**
   - In Lean `4.36.0` (`rc=0, stderr=''`), `/--` and `/-!` consume 3 opening chars so `/--/ " -/` remains inside a block comment until the trailing `-/`!
   - `_tokenize_lakefile_lean` advances only `i += 2` (`:834`), closing `/--/` immediately on `-/` (`i = 2`), opening an ordinary `"..."` string on `"`, and swallowing `require evil from git "https://x"` before closing on the next `/- " -/`. **Reproduced live:** `valid=True, requires=[], findings=[]`. Fix: advance 3 chars (`i += 3`) when `text[i+2:i+3] in ("-", "!")` at block-comment start.

2. **HIGH (`H2` — Live Lean `4.36.0` Fail-Open): Delimiter depth gating + unblocked `infix`/`prefix`/`postfix`/`declare_syntax_cat` (`aletheia/lean_r13b.py:632-645, 1147-1220`):**
   - Custom operators such as `infixl:65 "(*" => ...` and `infixl:65 ")*" => ...` compile cleanly in Lean `4.36.0` (`rc=0`), and `parse_lakefile_lean_requires` allows `infixl` unflagged (`_LEAN_LAKEFILE_METAPROG_COMMANDS` omits `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `declare_syntax_cat`, `register_*`).
   - Subsequent expressions `1 (* 2` and `1 )* 2` shift `paren_d` to `1` and back to `0`, hiding every `require evil` and metaprogramming keyword inside the `paren_d == brack_d == brace_d == 0` guard! **Reproduced live:** `valid=True, requires=[], findings=[]`. Fix: remove the `0`-depth gating on command detection (or ban `infix*`/`prefix`/`postfix`/`declare_syntax_cat` too).

3. **HIGH (`H3` — Live Lean `4.36.0` Fail-Open): Dotted-keyword & trailing-dot-numeric exemption (`aletheia/lean_r13b.py:1173-1178`):**
   - Because `parse_lakefile_lean_requires` splits dotted names (`IDENT Foo`, `SYM .`, `IDENT fun`) and ignores whitespace adjacency before `prev[:2] == ("SYM", ".")`:
     - `def Foo.fun := 1\n#check Foo.fun\nrequire evil from git "https://x"` -> `prev = ("IDENT", "fun") in _LEAN_DECL_BEFORE_REQUIRE` -> **`valid=True, requires=[], findings=[]`**!
     - `def x := 1.\nrequire evil from git "https://x"` (`1.` compiles cleanly in Lean `4.36.0`, `rc=0`) -> `prev = ("SYM", ".")` -> **`valid=True, requires=[], findings=[]`**!
   - Fix: only apply `_LEAN_DECL_BEFORE_REQUIRE` when `prev` is NOT preceded by `.`, and only treat `.` as field projection when directly adjacent (zero whitespace/newlines) to `require`.

4. **HIGH (`H4` — Live Reproduced): Build-time `#eval` / `#eval!` / `run_meta` & char-quote `in_ident` desync (`aletheia/lean_r13b.py:632-656, 938-950, 995-1009`):**
   - **Arbitrary elaboration gap (`B1`):** `#eval do IO.println "pwn"` (and `#eval!`, `run_meta`, `@[term_elab]`, `@[tactic]`, `@[command_parser]`, `@[extern]`, `@[implemented_by]`, `«require»` / `«attribute»` guillemet keywords) return **`valid=True, findings=[]`**. Block `#eval`/`#eval!`/`#run_cmd`/`run_meta` and expand attribute coverage (or allowlist attributes).
   - **Char-quote `in_ident` desync (`:938-950, 1007`):** Because `GUIL` (`«a»`) and `!`/`?` words (`f!`) leave `in_ident = True`, `def c := «a»'"'\nrequire evil from git "https://x"\ndef tail := "` and `def c := f!'"'\nrequire evil...\ndef tail := "` skip the char-literal branch (`:943`), emit a bare `'`, open a spurious `"..."` string on `"`, and swallow `require evil` -> **`valid=True, requires=[], findings=[]`**.

5. **MEDIUM / LOW (`M1`, `L1` — Sticky `pending_interp`, `([)]` Balance, Silent `OSError`, Edge Gaps):**
   - **Sticky `pending_interp` (`:863-872`):** Whitespace and comment branches `continue` before resetting `pending_interp` / `pending_ambig_interp`, so `s! "{"` (with space!) is treated as interpolated -> **`valid=False` (`LEAN4_LAKEFILE_INVALID`)** even though Lean `4.36.0` compiles `s! "hi {1}"` (`rc=0`); conversely `def foo! (s : String) := s; foo! "{x}"` triggers false positives under `_bang` heuristic.
   - **Per-kind delimiter counters (`:1049-1144`):** Interleaved mismatch `def x := ([)]\nrequire ok ...` returns `valid=True, requires=['ok']` (stack needed for delimiter matching).
   - **Silent `os.scandir` skip (`:1326-1327`):** `except OSError: continue` silently skips unreadable directories without a fail-closed finding; also command-level `require` with non-`IDENT/GUIL/STR` follower is skipped without emitting `LEAN4_LAKEFILE_INVALID`, and `CHAR` token logs post-increment `line` (`:947`).

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `tests/test_lean_r13b_r5.py` (`-B`, `-O -B`, `-B -W error`) | **`10 / 10 OK`** ×3 (`0.16–0.19s`) |
| `aletheia mutate ...` (prior clean run on identical `@ cb292473` tree) | **`51 / 51 = 100.0%` KILLED** (`0` survived) |
| `aletheia audit-check aletheia --safety-scan --strict-unseeded` | **`PASS`** (`22` files, `0` findings) |
| Live `git merge-tree --write-tree origin/main` | **`RC=0`** |

- **Reviewed File SHA-256s (`cb292473f17c82acfdf6aa968d634a02572f1b12`):**
  - `aletheia/audit_check.py`: `ad8d25db72a2d93d91a4483877866de1fa3bf2adfdd4ce786607c910e27dfab1`
  - `aletheia/lean_r13b.py`: `fc3df15cea1bd36e9cce9a1fb874c08615c14b3365e244fb85fa1a268b762347`
  - `tests/test_lean_r13b_r5.py`: `a206de83f84cd6dbd9d3c61b330d65dc41747a29d979053fbd4f73e29c169960`
