I've read all three files in full and traced both implementations line-by-line. Here is the audit report.

**Audit of 8b21e95 (static, read-only; `git show`/test execution unavailable — bash denied)**

1. **Lexical parity** — Python (`lean_declaration`/`lean_scan` in `src/cops_local_reads.py`) vs C17 (`lean_decl`/`lean_scan` in `native/text.inc`):
   - Nested block comments: depth ±1 on `/-` and `-/` identically; `/-/` opens +1 and does **not** self-close in both (traced char-by-char). Depth can never go negative (decrement only under a nonzero check; C uses `size_t`, guarded) — no underflow.
   - `--` breaks scanning only at depth 0 / outside strings; ignored inside block comments and strings in both.
   - Strings: `\\`/`\"` escapes skip 2 chars in both; `/-` inside `"..."` never opens a comment in both; unclosed string state carries across lines identically; C's `p[1]` guard prevents OOB (Python's unguarded `i += 2` is memory-safe and outcome-equivalent).
   - `@[...]`: balanced nested brackets, multiple blocks, unclosed `@[` → no match in both; no infinite loop (index strictly advances); all `p[1]` reads land on NUL or `\n` at worst — in bounds.
   - Keywords/modifiers: identical 11+7 word lists; C's exact-length+`strncmp` == Python set membership; rejections (`definition`, `theorem_helper`, `example1`, `class_name`, `defeq`) and acceptances (`instance :`, `example :`, `theorem foo`, `instance{`, `example[`, `def(`) agree.
   - Followers: Python set `' \t\r\n:{[('` vs C `" \t\r:{[("` — C lacks `\n`, but divergence is unreachable: Python strips the trailing `\n` (→ `i==len` → false) and C treats EOL as a non-follower in both stream and single-file paths. Benign latent inconsistency.
   - CRLF: `\r` is a valid follower in both; rg preserves `\r` (corroborated by the existing CRLF test for id 110) and native raw reads keep it — parity holds.
   - Callers: Python `lean_match` (rg JSON, per-file `begin` reset) and C `text_prefixes` single-file path + `text_search_stream` lean branch + DEFER→Python fallback are wired consistently; limit and exit-code semantics match.

2. **C17 memory/UB**: every `p[1]` read is guarded by loop conditions; no signed/unsigned UB; no depth underflow; json events decref'd on every path; `data` freed on all paths in `text_prefixes`. No leaks found.

3. **Hygiene**: zero bare `assert`s in `src/cops_local_reads.py`; changes are lean-focused. Tests assert exact (rc, stdout, stderr) Python==native parity for single-file, directory, and in-process modes, covering all keywords/modifiers, nested/multiple attributes, boundary rejections, nested comments, `--` in comments, and escaped quotes with `/-` inside strings. Coverage gaps (not bugs): no test for `/-/`, unclosed `@[`/string/comment at EOF, CRLF lean input, or char literals (neither implementation handles char literals — parity holds).

Not executed: the test suite (read-only environment); `git diff` unavailable, so "zero unrelated changes" was assessed from file contents only.

VERDICT=PASS
