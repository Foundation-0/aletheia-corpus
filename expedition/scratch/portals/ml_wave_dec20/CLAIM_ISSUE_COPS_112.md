Running `112` on real Lean 4 files misses most declarations because both `src/cops_local_reads.py` and `native/text.inc` only match bare `theorem`/`lemma` starts without handling the rest of Lean's declaration syntax, modifiers, attributes, or comment state.

On a couple of real Mathlib-style files we tested against, that leaves `112` reporting 18 instead of 28 declarations on `CopsonInequality.lean` and 43 instead of 91 on `CopSOSConvex.lean`, while also false-positiving on a column-one `theorem` inside a `/- ... -/` block comment.

Going to open a PR fixing `112` across both the Python path (`src/cops_local_reads.py`) and the native C17 path (`native/text.inc`) with identical lexical-state scanning (nested `/- ... -/` comments, `--` line comments, string literals, leading `@[...]` attributes, visibility/elaboration modifiers, and the full set of Lean 4 declaration keywords) plus Python-vs-C17 parity tests.
