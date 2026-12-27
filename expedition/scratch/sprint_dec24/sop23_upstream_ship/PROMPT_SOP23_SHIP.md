PI has explicitly signed off on SOP-23 3rd-party upstream contributions for the following verified queue items in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`:
1. `PRQ-HKV-01` & `PRQ-HKV-02` -> `ashhart/HKV` (MIT)
2. `PRQ-KATAGO-01` -> `hzyhhzy/KataGo_Transformer` (MIT)
3. `PRQ-CYBERTOFUE-01` -> `CyberTofue/Superintelligence-4` (Apache-2.0)
4. `PRQ-CYBERTOFUE-02` & `PRQ-CYBERTOFUE-03` -> `CyberTofue/Superintelligence-1` (Apache-2.0)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/sop23_upstream_ship`

STRICT SOP-23 & APROS DISCIPLINE (DO NOT VIOLATE ANY GATE):
1. First read the FULL entries for `PRQ-HKV-01`, `PRQ-HKV-02`, `PRQ-KATAGO-01`, `PRQ-CYBERTOFUE-01`, `PRQ-CYBERTOFUE-02`, and `PRQ-CYBERTOFUE-03` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` and locate their exact local reproduction/audit artifacts in `$HOME/Projects/expedition/scratch/`.
2. For EACH target repository:
   - Check `CONTRIBUTING.md`, license (`MIT`/`Apache-2.0`), default branch `HEAD` commit SHA, and ALL existing open/closed issues & PRs via `gh api` so we NEVER file a duplicate or already-fixed bug!
   - Confirm the exact line numbers and bug STILL exist on current upstream `HEAD` (and run a tiny, standalone, deterministic CPU reproduction script against current upstream `HEAD` — zero floats/GPU needed where possible — to verify every single claim!).
   - Choose the cleanest, most helpful, lowest-friction contribution format for each repo:
     - If a small surgical patch + focused unit test fits cleanly and the repo accepts PRs (no CLA blocker), fork via `gh repo fork --clone=false` (or clone fork), open a tight minimal PR with passing test output, OR if an issue is cleaner (e.g., external HF `config.json` mismatch or non-code config discrepancy like `PRQ-CYBERTOFUE-02`, or if upstream has issues enabled and no PR template), open a crisp, constructive, evidence-led GitHub issue!
     - Never send imperatives/commands ("Please fix X"). State exact file:line, concrete minimal repro, observed vs expected behavior, and ask neutrally if a fix/PR is welcome (or link the clean minimal PR).
3. MANDATORY `apros` + ZERO-LEAK GATE BEFORE POSTING ANY EXTERNAL ISSUE/PR:
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (especially Plain-language floor, Evidence-led technical writing, and `Automated posts say so`).
   - Every outbound title/body MUST contain:
     - ZERO internal IDs (`PRQ-*`, `Portal *`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#8xxx`, swarm/worker/model names).
     - ZERO `/home/<user>` host paths, ZERO secrets, ZERO em-dashes (`—`).
     - Exact ending line: `> Automated posting by agentic team with human oversight.` (once per thread!).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <draft.md>` and confirm **`0 failure(s), 0 warning(s)`** BEFORE posting!
   - After posting each issue/PR, read back the live body via `gh api` / `gh issue view` / `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` on the live body!
4. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` rows for these items with their live GitHub URLs and status (`OPEN (3P)` or `SKIPPED_ALREADY_FIXED` if upstream fixed it).
5. Write `SHIP_RECEIPT.md` (<= 30 lines) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/sop23_upstream_ship/` listing every target, upstream HEAD checked, action taken (PR/Issue/Skipped), live URL, and live `apros 0/0` receipt.

Keep `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`. Do NOT touch GPU.
