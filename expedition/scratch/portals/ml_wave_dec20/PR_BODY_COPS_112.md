Closes #211

Both the Python path (`src/cops_local_reads.py`) and the native C17 path (`native/text.inc`) previously only matched bare `theorem`/`lemma` prefixes for `112` on Lean files, so declarations using attributes, visibility/elaboration modifiers, or other Lean 4 keywords were skipped while column-one keywords inside `/- ... -/` block comments produced false positives.

This patch puts the same lexical-state-aware Lean 4 declaration scanner in both `src/cops_local_reads.py` and `native/text.inc`:

- **Lexical state:** tracks nested `/- ... -/` block comments (including `/-/` opening without self-closing), `--` line comments outside block comments, and double-quoted string literals with `\\`/`\"` escapes so `/-` inside strings does not open a comment.
- **Declaration matching:** handles zero or more leading `@[...]` attribute blocks (with balanced nested brackets), zero or more modifiers (`private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped`, `local`), and all 11 Lean 4 declaration keywords (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, `example`), with proper identifier boundaries so prefixes like `definition` or `theorem_helper` do not match while anonymous `instance :` / `example :` do.
- **Tests (`tests/test_native_text.py`):** covers the declaration forms, modifiers, attributes, block/nested/doc/line comment false positives, string-embedded `/-`, and strict `(rc, stdout, stderr)` Python-vs-C17 parity across single-file and directory modes.

### Verification

- `make -B all`: builds cleanly with zero warnings.
- Real Lean files (`112 -n 10000`, full Python and native C17 output byte-identical):
  - `CopsonInequality.lean`: 18 → 28 declarations
  - `CopSOSConvex.lean`: 43 → 91 declarations
- Targeted test suite (`test_bulk_reads`, `test_read_shortcuts`, `test_native_text`, `test_native_search_reads`, `test_codes`): 41/41 passing under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
