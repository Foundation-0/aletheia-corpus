# Stage Summary — Generic Many-Term abc + Expansion

- **Branch:** `feat/generic-many-term-abc-and-expansion`
- **Commit:** `89edf01ae1e777518403e4fde7a6a530e4ecec5e`
- **Repo:** `/tmp/pr_math0_generic_abc` (ready for coordinator push + PR)
- **Lean v4.36.0** `-DwarningAsError=true`: **9/9 PASS**
- **leanchecker -v:** **9/9 PASS**
- **#print axioms:** 72/72 theorems, `⊆ [propext, Classical.choice, Quot.sound]`
- **R4 oracle** (3 modes: `-I -B`, `-I -O -B`, `-I -B -W error`): **3/3 PASS**, byte-identical
- **Zero-leak scan** (rg across studies/ + commit msg): **0 hits**
- **Build artifacts:** 0 `.olean`, 0 `__pycache__` in repo
- **PR title:** Generic many-term abc, mixed Fermat–Catalan, and polynomial/Möbius expansion
