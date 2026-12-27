You are shipping the sealed `AsyncCore-ZeroSkip` study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike9_asynccore_zeroskip/deliverable/` as a clean Pull Request to `Foundation-0/silic0n` under `studies/asynccore-zeroskip/`.

MANDATORY FIRST STEP:
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so all authored Markdown and the PR body pass strict external writing standards.

Steps:
1. Inspect `deliverable/` (`ls -la`, `FINDINGS.md`, `SHA256SUMS`, `ENERGY.md`, `METHODS.md`). Confirm `sha256sum -c SHA256SUMS` passes `22/22` in `deliverable/` right now!
2. Clone `https://github.com/Foundation-0/silic0n.git` into `/tmp/ship_silic0n_zeroskip` (fresh clone of `main`), create branch `feat/asynccore-zeroskip-energy-obstruction`.
3. Copy `deliverable/.` into `studies/asynccore-zeroskip/` (exclude any `__pycache__` or `.pyc` files if present).
4. Inside `/tmp/ship_silic0n_zeroskip/studies/asynccore-zeroskip/`:
   - Run `sha256sum -c SHA256SUMS` -> MUST be `22/22 OK`.
   - Check zero `/home/` paths, zero internal IDs (`R4`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`), zero em-dashes (`—`, U+2014) across all `.md` files (`FINDINGS.md`, `METHODS.md`, `ENERGY.md`, etc.)! If any `.md` file has an em-dash or fails `verify_apros_gate.py --dupes --strict`, fix ONLY the formatting cleanly and re-hash `SHA256SUMS` (if untouched by checker digests) — check first!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/asynccore-zeroskip/FINDINGS.md --dupes --strict` (and any other top-level `.md` docs in `studies/asynccore-zeroskip/`).
   - Do NOT re-run the entire 15-minute C++/Yosys SAT suite if it takes >120s — run a quick syntax/sanity check (`python3 -I -B -m py_compile` on all `.py` files + `sha256sum -c SHA256SUMS`).
5. Commit cleanly (`git add studies/asynccore-zeroskip`, single clean commit, NO AI trailers or internal IDs), push branch `feat/asynccore-zeroskip-energy-obstruction` to `origin` (`Foundation-0/silic0n`).
6. Draft `/tmp/zeroskip_pr_body.md` in crisp, honest, technical prose (following `apros`):
   - Lead directly with BOTH results: (1) formal safety/repair (`995/995` Yosys SAT + `16/16` signed-correction SAT, tick-51 premature-ack hazard repaired with `1,776` receiver taps, `12,000` skew runs up to `100x` with `0` faults, `4,392` wire tests, `8,604/8,604` single-cell mutations killed), AND (2) the exact conditional energy obstruction (including encoder, 4-phase dual-rail DI never beats clock-gated CMOS in weighted switching energy; pre-tagged zero tokens cross over only at `99.8295%` zeros [25% tree] / `99.6355%` zeros [50% tree], with exact cubic crossover polynomial, because `3,975` vs `459` gated nodes create an `~11x` per-active-event penalty).
   - Explicitly note model limitations (weighted gate transitions, excludes external store/layout/leakage).
   - Include `> Automated posting by agentic team with human oversight.` exactly once at the bottom.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/zeroskip_pr_body.md --dupes --strict` -> MUST be `0 failure(s), 0 warning(s)`!
7. Open PR against `Foundation-0/silic0n` (`main`), wait up to 90s for CI checks (`gh pr checks`), fetch live PR body back (`gh pr view <url> --json body --jq .body > /tmp/zeroskip_live.md`) and verify `verify_apros_gate.py /tmp/zeroskip_live.md --dupes --strict` is `0/0`!
8. Clean up `/tmp/ship_silic0n_zeroskip` and `/tmp/zeroskip_*.md`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike9_asynccore_zeroskip/PR_SHIP_RECEIPT.md` (`<= 25 lines`) with live PR URL, commit SHA, `SHA256SUMS` count, CI check results, and live `apros 0/0` receipt!
