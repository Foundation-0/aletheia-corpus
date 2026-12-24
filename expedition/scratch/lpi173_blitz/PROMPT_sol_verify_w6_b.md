# Fast Local `gpt-6.2-sol` Verification & PR Staging: Cloud Wave 6B (`cloud3_w6` 3-Term Egyptian Fraction Thresholds + `cloud4_w6` Min–Max Multiplicity Avoidance Words)

You are running locally on Linux (`gpt-6.2-sol`, speed-optimized verification & clean PR staging). Verify BOTH Pure-`Init` Lean 4.36.0 theorems and stage BOTH clean `Foundation-0/math0` PRs locally (DO NOT PUSH!).

## Track 1: `cloud3_w6` — Two Infinite Families of Exact 3-Term Egyptian-Fraction Thresholds ($M(p(p-2))=p(p-1)$, $M(2p(p-1))=p(2p-1)$)
- Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w6_egyptian_fractions_erdos_straus_2adic/CLOUD_OUTPUT.md`
- Extract Lean file -> compile with Lean 4.36.0 (`-DwarningAsError=true`) -> replay with `leanchecker -v` AND `leanchecker --fresh` (check `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`).
- Extract Python oracle -> verify 0 bare `assert`s, 0 floats, run `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
- Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_egyptian_three_term`, create branch `feat/three-term-egyptian-fraction-thresholds`, place under `studies/three-term-egyptian-fraction-thresholds/` (ZERO `.olean` files!), commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for clean prose (ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `Co-Authored-By`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w6_egyptian_fractions_erdos_straus_2adic/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

## Track 2: `cloud4_w6` — Exact Simultaneous Minimum–Maximum Multiplicity Avoidance Threshold $M(N,k) = (k+1)^{\lfloor N/2\rfloor} + (k+1)^{\lceil N/2\rceil} - 2$
- Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w6_finite_automata_word_combinatorics_thresholds/CLOUD_OUTPUT.md`
- Extract Lean file -> compile with Lean 4.36.0 (`-DwarningAsError=true`) -> replay with `leanchecker -v` AND `leanchecker --fresh` (standard axioms only, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`).
- Extract Python oracle -> verify 0 bare `assert`s, 0 floats, run `3x R4`.
- Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_minmax_avoidance_words`, create branch `feat/minmax-multiplicity-avoidance-words`, place under `studies/minmax-multiplicity-avoidance-words/` (ZERO `.olean` files!), commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w6_finite_automata_word_combinatorics_thresholds/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

Output a concise 10-line summary confirming both branches, commits, theorem counts, axioms, SHA-256s, and zero leaks.
