Task: Pure compiler, AST/DAG proof-term compression, and systems engineering audit (read-only, no file edits, working directory is the Verge repository root).
Explore the repository layout using Glob/Grep/Read to understand the `M3` (DAG / hash-consing / definition factoring / `Delta_K` bit-cost compression) and `M9` (certificate reduction / axiom tracking) passes and any CLI/benchmark harnesses.
Deliver a concrete, grounded compiler-engineering audit (under 75 lines) with:
1. Architecture map of the active compression passes (exact `file:line` references you directly read).
2. Top 4 high-leverage, soundness-preserving compression or throughput improvements (e.g., better structural sharing, canonical alpha/beta-normal hashing, tighter subterm factoring, faster serialization, or edge-case soundness bugs) ranked by expected `Delta_K` gain vs implementation risk.
3. Exact verification invariants/tests needed before merging each improvement.
Zero em dashes or en dashes. Never invent file paths or line numbers.
