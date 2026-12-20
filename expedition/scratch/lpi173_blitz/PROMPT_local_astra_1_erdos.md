# Local GPT-6.3 Astra (`xhigh`) Frontier Strike #1: Settle 2–4 Brand-New Open Erdős Problems End-to-End in Lean 4.36.0

You are running locally on Linux with full access to Lean 4.36.0 (`lean`, `leanchecker`, `lake`), Python 3 (`python3 -I -B`), and `git`.

## Mission
Discover and **formally prove in Lean 4.36.0** **2–4 genuinely OPEN Erdős problems** (or at least 1–2 unconditional full solves + sharp disproofs/counterexamples) with ZERO overlap with our already-shipped solves!

## Anti-Collision Check (DO NOT DUPLICATE!)
Already solved & shipped in `Foundation-0/math0`:
- Erdős #1157 (`#205`), #782 Parts I & II, #373, #939, #52 (`#224`), #977 (Mersenne GPF), plus check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/` to see if `neon-erdos-blitz2` has claimed any specific numbers yet (`ls [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_erdos_blitz2/ 2>/dev/null`)!
- Inspect local clones of `formal-conjectures` / `erdosproblems` if present under `$HOME/Projects` or `/tmp` (or use exact canonical definitions from `erdosproblems.com` / `google-deepmind/formal-conjectures`!).

## High-Yield Weapons You Can Deploy
- Elementary/combinatorial/graph/hypergraph/Ramsey/coloring/local per-block rounding / forcing cores (Pure-`Init` Lean 4.36.0 compiles in <10s!).
- Number-theoretic / $p$-adic / modular / divisibility / unit-fraction / Egyptian / Sidon / B_h / sum-product / shifted-product / superelliptic / `abc`-style arguments (check `$HOME/Projects/expedition` or `Foundation-0/math0` for our `abc` / `UniformHyperelliptic` / `BelyiSyzygy` engines if needed, or keep Pure-`Init` for ultra-fast zero-dependency verification!).
- Always verify open status carefully (`N0` until checked), state clearly whether each result is **unconditional** or conditional, and include **at least 1 completely unconditional full solve or disproof**!

## Strict Verification & Local PR Staging (DO NOT PUSH!)
1. Compile every Lean 4.36.0 file with `-DwarningAsError=true` and replay with `leanchecker -v` AND `leanchecker --fresh` (0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, axioms `⊆ [propext, Classical.choice, Quot.sound]`).
2. Write an independent exact-integer/rational Python oracle (`0` bare `assert`s, `0` floats, positive + negative controls) and pass `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write clean external prose (British spelling, zero fluff, ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs `LPI-*`/`SOP-*`/`CS-*`/`EXP-*`/`astra`/`cloud*`/`neon-*`, ZERO model/CLI/vendor names, ZERO `Co-Authored-By`).
4. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_astra_erdos_wave3`, create branch `feat/erdos-open-solves-wave3`, place files under `studies/erdos-open-solves-wave3/` (ZERO `.olean` files!), commit with author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_1_erdos/{PR_BODY.md,HEADLINER_ENTRIES.json,FINDINGS.md}` (keep `FINDINGS.md` <=25L with exact problem numbers, theorem names, SHA-256s, branch/commit).
