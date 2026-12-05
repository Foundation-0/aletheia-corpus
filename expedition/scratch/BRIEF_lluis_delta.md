# Brief: Portal Delta P433 — `lluiseriksson` Active Repos Math-Hurdle Claims Excavation & Adversarial Audit

## Scope & Target Portal (ALL public; zero CAPTCHA bypass; STRICT `WEIGHTS=0`, CPU-ONLY)
- Author GitHub profile: `https://github.com/lluiseriksson`
- Context: We previously excavated `lluiseriksson` repos; the author has been very active since and claims to have solved significant math hurdles across their repos.

## Hard Guardrails
- Load worker profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `engineer.md` if needed).
- **STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, `MemAvailable` aware (avoid heavy multi-GB processes!).**
- **NEVER print, echo, or commit any secret.**
- **License Check First:** Inspect EVERY repo's license (`isPrivate==false`, `license.spdx_id`). If `license:null` or restrictive, quarantine strictly (ZERO code copying; clean-room mathematical/formal analysis only!).
- **Keep context `<350K`:** use `rg -n`, `<=120L` slices, scratch parsers; never dump huge files to stdout.
- **No bare `assert`s** in verification scripts; run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Required Protocol Steps
1. **Baseline Recovery (Prior Excavation Delta Anchor):**
   - Search `$HOME/Projects/expedition/cartography/frontier_portals.md`, `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, and `$HOME/Projects/expedition/scratch/` (using `rg -n -i lluiseriksson` + bounded slices) to recover EVERY prior portal ID, prior repo commit SHA, prior mathematical obstruction/gap, and prior verdict we recorded for `lluiseriksson`.
2. **Full Portfolio, Branch, Open-PR & Commit-Delta Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Enumerate ALL public GitHub repos under `lluiseriksson` (`gh api users/lluiseriksson/repos --paginate`), sorted by `pushed_at` descending.
   - For EVERY active / updated / new repo since our prior baseline:
     - Record license, `HEAD` SHA, commit count delta since baseline, ALL non-`main` branches, ALL open PRs vs `main`, recent releases/issues/discussions (`SOP-9`).
     - Trace outbound nested links (arXiv/Zenodo/HF/blogs/linked repos, depth `1 -> 2`, cycle-safe, public-only; use `$HOME/Projects/expedition/tools/tavily_client.py` if needed, NEVER print keys!) (`SOP-18`).
   - Identify EVERY specific "math hurdle solved" claim made in READMEs, commits, papers, issues, or Lean/Python files since our prior pass.
3. **Adversarial Formal & Mathematical Audit (`Laws 2, 2b, 3, 4, 5`):**
   - Shallow-clone changed repos to `/tmp/lluis_delta/<repo>` (clean up `/tmp/lluis_delta` when done) and audit EVERY claimed solved math hurdle directly from full source:
     - **If Lean 4 / formal proofs exist:** check exact theorem statements vs the actual classical mathematical problem (detect vacuous hypotheses, definitional tautologies, weakened targets, `sorry`/`admit`/`axiom`/`native_decide`/`Lean.*`/`set_option`/hidden `opaque`/`unsafe`/metaprogramming). If feasible and fast on CPU (respecting RAM/time), compile/verify target Lean files or run `#print axioms` / `leanchecker`!
     - **If analytic/algebraic/numerical/symbolic proofs exist:** audit step-by-step for hidden gaps, sign/index errors, finite-N vs asymptotic leaps, convergence/measure gaps, circular lemmas, or genuine breakthroughs!
     - **Steelman (`Law 2` + `Law 2b`):** Separate fixable prototype friction from hard mathematical obstructions; test the strongest repaired version before classifying any claim as `FALSIFIED` vs `PARTIAL/FRAGILE` vs `VACUOUS/SPEC-MISMATCH` vs `VERIFIED`.
4. **Independent `$0` CPU Verification + `SOP-19` Interposition + `SOP-22` Forward-Unlock:**
   - Write an independent zero-shared-code verification script `$HOME/Projects/expedition/scratch/verify_lluiseriksson_delta.py` using exact `int`/`fractions.Fraction`/`math.isqrt`/`SymPy` (or formal counterexample / live Lean check) testing each claimed solved hurdle (`3x -I` parity, zero bare `assert`s).
   - Run Turn-0 domain-stripped interposition (`SOP-19`): `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "lluiseriksson Math Hurdle Delta" --text "<stripped mathematical primitives>" --json` across all 7 pillars (including `math0`/`quotient-lp`/`incentre`/`point-charges`/`bayt-al-hikma`/`aletheia-corpus`).
   - Classify each claim honestly (`N0`/`N1`/`N2`, oracle type, scope), check `SOP-22` (`U-1..U-5`) unlocks, and list concrete `SOP-23` upstream PR/issue candidates (exact file+line+minimal counterexample or fix).
5. **Deliverable & Hygiene Gate:**
   - Write full report to `$HOME/Projects/expedition/scratch/PORTAL_LLUISERIKSSON_DELTA_EXCAVATION.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_LLUISERIKSSON_DELTA_EXCAVATION.md --safety-scan --include-host-hygiene` and verify `PASS` (`0` leaks, `0` host paths, `PYCACHE=0`).
   - Print `sha256sum` of report & script.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` + `swarm_wait(since=<latest_seq>)` in the same response.
