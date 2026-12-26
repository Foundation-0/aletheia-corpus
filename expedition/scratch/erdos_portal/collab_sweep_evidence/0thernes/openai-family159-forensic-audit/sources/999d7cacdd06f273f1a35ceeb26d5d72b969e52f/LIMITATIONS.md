# Limitations (Pillar 6)

1. **Static Source Scan vs. Full Local Replay:** `audit_family159.py` performs an exhaustive deterministic static analysis across all 4,774 `.lean` files in the local mirror of `openai-math-verify` (`OAI/Combinatorics/Progressions/`). Because compiling 4,774 Mathlib-dependent Lean 4.34.1 files from scratch exceeds single-workstation turnaround and `Conclusions.olean` is absent locally, kernel replay of OpenAI's codebase is outside the scope of this audit.
2. **External Repository Snapshot:** All hashes and line numbers reflect the exact local checkout recorded in `audit_results.json` as of December 14, 2026; upstream updates to `openai-math-verify` may later align `CONTENTS.md` / `overview.tex` with `Model.lean` or strengthen the formalization.
3. **Erdős #142 Status:** Erdős Problem #142 remains OPEN.
