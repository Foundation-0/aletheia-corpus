# Fast Local `gpt-6.2-sol` Verification & PR Staging: `cloud1_w6` (Even-$k$ Towell's 4th Conjecture — Completing Every Positive Integer $k$!)

You are running locally on Linux (`gpt-6.2-sol`, speed-optimized verification & clean PR staging).

## Sources
- Lean file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w6_towell_even_k_complete/PART1_LEAN.md`
- Summary & Python oracle: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w6_towell_even_k_complete/CLOUD_OUTPUT.md`

## Tasks
1. Extract the complete Pure-`Init` Lean 4.36.0 file from `PART1_LEAN.md` (verify it proves BOTH $R_2^{\neq}(4t) = 4t^2 + 5t + 2$ for $t \ge 2$, $R_2^{\neq}(4t+2) = 4t^2 + 9t + 6$ for $t \ge 3$, equivalently $R_2^{\neq}(2m) = m^2 + \lceil 5m/2 \rceil + 2$ for $m \ge 6$, AND all exceptional cases $R(2)=10, R(4)=14, R(6)=20, R(10)=41$!).
2. Compile with Lean 4.36.0 (`-DwarningAsError=true`) and replay with `leanchecker -v` AND `leanchecker --fresh` (confirm `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`).
3. Extract the exact integer Python oracle from `CLOUD_OUTPUT.md` -> verify 0 bare `assert`s, 0 floats, run `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical PASS).
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for clean external prose (ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs `LPI-*`/`SOP-*`/`CS-*`/`EXP-*`/`cloud*`/`neon-*`/`sol*`, ZERO model/CLI/vendor names, ZERO `Co-Authored-By`). Note cleanly that together with `Foundation-0/math0#213` ($k=4t-1$) and `Foundation-0/math0#222` ($k=4t+1$), this completes Towell's fourth distinct-variable Rado conjecture across every positive integer $k$.
5. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_towell_even_complete`, create branch `feat/towell-fourth-conjecture-even-k-complete`, place cleanly under `studies/towell-distinct-rado-even-k/` (ZERO `.olean` files!), commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w6_towell_even_k_complete/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

Output a concise 8-line summary confirming branch, commit, theorem count, axioms, SHA-256s, and zero leaks.
