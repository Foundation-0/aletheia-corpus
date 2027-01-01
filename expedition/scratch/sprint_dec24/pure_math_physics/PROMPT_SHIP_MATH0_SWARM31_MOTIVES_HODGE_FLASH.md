# Fast-Ship PR Task: `Foundation-0/math0` — Grothendieck Motives & Hodge Positivity Core Razor + Globular `GrothendieckElementaryExpansion` Proof
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_grothendieck_hodge_razor`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/grothendieck-motives-hodge-core-razor/`
Branch: `studies/grothendieck-motives-hodge-core-razor`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Inspect the source directory (`ls -la`, read the 15-line receipt `.md` and the theorem summaries) to identify the 6 authored deliverable files (DO NOT copy the 5 raw upstream `./refs/` files into the PR repo; copy ONLY our 6 authored deliverables: primary report `.md`, primary verifier `.py`, audit `.md`, independent verifier `.py`, recursive why-peel `.md`, and receipt `.md`!).
3. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_motives_hodge` (depth 1). Create branch `studies/grothendieck-motives-hodge-core-razor` from `main`.
4. Copy the 6 authored deliverable files into `studies/grothendieck-motives-hodge-core-razor/` (rename any `SOP27_` prefix cleanly to `RECURSIVE_WHY_PEEL_`).
5. CRITICAL CHECK ON BOTH `.py` VERIFIERS: if either `.py` file opens `./refs/...` for verbatim quotation/source hashing, make external `./refs/` reads cleanly optional (skipping gracefully when `./refs/` is absent, or gated on `--refs-dir`) while keeping ALL `3,916`+ exact mathematical & negative-control checks running 100% standalone inside the cloned PR folder with RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical 3-mode stdout! DO NOT alter any mathematical check!
6. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings: globular `GrothendieckElementaryExpansion` analysis giving $\pi_j$ bijective through $n+1$ without cellularity of $X$ and split injective above; finite motivic/Hodge positivity razor & exact counterexamples; dual zero-shared-code exact `int`/`Fraction` verifiers; explicit `NO_FORCED_LINK` & `uncompiled_source` scope tags; retain `openai/math` strictly as upstream provenance).
7. Scrub EVERY staged `.md` and `.py` file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`, `BLITZ`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown.
8. Run 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH staged `.py` verifiers inside the staged folder: confirm RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical stdout!
9. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
10. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
11. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_motives_hodge`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM31_MOTIVES_HODGE_PR_RECEIPT.md`!
