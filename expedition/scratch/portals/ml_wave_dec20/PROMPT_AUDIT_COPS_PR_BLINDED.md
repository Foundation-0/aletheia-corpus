Perform an independent, read-only code & parity audit of commit `8b21e95cde7b0a70f9669656f4eb539a26409c3c` on branch `fix/lean-112-declaration-coverage` in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_cops_lean_112_coverage/repo`

Read the three changed files (`src/cops_local_reads.py`, `native/text.inc`, `tests/test_native_text.py`) around the diff (`git show 8b21e95c` is not available in read-only mode, so use `read_file` directly on the modified sections of those 3 files!).
Verify ALL of the following rigorously:
1. **Exact Python vs C17 lexical parity:**
   - Nested Lean block comments (`/- /- ... -/ -/`): does depth increment/decrement identically in Python and C17? What about `/-/` (3 chars — should open depth +1 and NOT immediately close on the same `/`!)?
   - `--` line comments: ignored inside block comments (`depth > 0`), stop scanning rest of line when `depth == 0`.
   - String literals `"..."` and char literals (if handled): `\"` escape handling, `/-` inside `"..."` doesn't open block comment; does an unclosed string stay bounded to the line or handle escapes safely without OOB reads in C17?
   - Leading `@[...]` attribute skipping: balanced nested brackets, multiple `@[...]` blocks, no infinite loop or OOB read on unclosed `@[`!
   - Modifier tokens (`private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped`, `local`) and declaration keywords (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, `example`): exact boundary checks (rejecting `definition`, `theorem_foo`, `example1`, allowing `instance :`, `example :`, `theorem foo`, etc.).
   - Indentation handling and CRLF (`\r\n`) handling: identical between Python and C17?
   - All callers (single-file and directory/fallback paths): are both Python and C17 wired cleanly?
2. **C17 memory & UB safety:** No buffer over-read (every `s[i+1]` guarded by `i + 1 < len`), no signed/unsigned UB, no integer underflow on `depth`, no leaks.
3. **Code hygiene:** Zero bare `assert`s in `src/cops_local_reads.py`; zero unrelated changes; test coverage genuinely exercises all edge cases and asserts Python == C17 parity.

Finish your response with a concise report (`<=25` lines) ending on its own line with either:
`VERDICT=PASS`
or
`VERDICT=FAIL` (listing every concrete bug with exact `file:line`).
