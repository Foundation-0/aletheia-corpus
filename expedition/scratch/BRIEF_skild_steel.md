# Brief: Portal Excavation P434 — `https://github.com/skild-ai/steel` Full Excavation + Independent Verification

## Scope & Target Portal (ALL public; zero CAPTCHA bypass; STRICT `WEIGHTS=0`, CPU-ONLY)
- Repo: `https://github.com/skild-ai/steel`

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **STRICT `WEIGHTS=0`, CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets printed, HARD `H4` zero-Claude rule.**
- **License Check First:** Inspect `skild-ai/steel` license immediately (`license:null` => strict zero-copy quarantine, clean-room analysis only!).
- **No bare `assert`s**, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`), keep context `<350K` (`rg -n`, `<=120L` slices).

## Required Protocol Steps (`SOP-9/10/16/18/19/22/23`)
1. **Full Repo, Branch, Open-PR, Author-Graph & Nested-Link Excavation:**
   - Shallow-clone `skild-ai/steel` to `/tmp/skild_steel` (clean up `/tmp/skild_steel` after!) and inspect via `gh api`: license, full file tree, ALL non-`main` branches, ALL open PRs vs `main`, commits, issues, CI (`SOP-9`).
   - Enumerate `skild-ai` public GitHub org repos (`isPrivate==false`) + public HF org (`WEIGHTS=0`) + paper/blog outbound links (`depth 1 -> 2`, cycle-safe, via `tools/tavily_client.py` if needed — NEVER print keys!) (`SOP-10`, `SOP-18`).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `Law 5`):**
   - Strip domain vocabulary to raw mathematical/dynamical/systems primitives and run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "skild-ai steel" --text "<stripped primitives>" --json` across all 7 pillars (including `bayt-al-hikma` `SOP-16` — `NO_FORCED_BRIDGE` if absent!).
3. **Exact-Operator Audit, Bug/Gap Hunt & Independent `$0` CPU Verification (`Laws 2, 2b, 3, 4, 5`):**
   - Audit core mathematical/algorithmic/kernel/control mechanisms directly from full source code.
   - Check novelty honestly (`N0`/`N1`/`N2`), hunt real bugs/vacuities/precision-drift/determinism/security gaps (`SOP-23` upstream PR candidates!).
   - Write an independent zero-shared-code `$0` CPU verification script `$HOME/Projects/expedition/scratch/verify_skild_steel.py` (`3x -I` bit-exact, `0` bare `assert`s) testing the portal's core mechanism AND concrete exact-operator bridges into our verified stack (4-Kingdom Locomotion / `JSAF-Opt` / `D³` Principle `CS-35` / `DetReduce-Core` Fix A / `OptiFab` / `SiliQwen-4` / `HALO`).
4. **Deliverables & Hygiene Gate:**
   - Write report to `$HOME/Projects/expedition/scratch/PORTAL_SKILD_STEEL_EXCAVATION.md` (`SOP-22` `U-1..U-5` forward unlocks included!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_SKILD_STEEL_EXCAVATION.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, license/verdict, catches (`SOP-23`), and strongest bridges, then call `swarm_wait`.
