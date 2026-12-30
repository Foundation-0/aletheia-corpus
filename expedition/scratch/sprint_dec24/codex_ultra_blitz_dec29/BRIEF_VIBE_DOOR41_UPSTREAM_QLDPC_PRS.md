# Task: Live Freshness Check, Official Verifier Gate, and Clean Upstream PRs to `unitaryfoundation/qldpc-challenge` for Door 41 High-Distance Flagged CSS Frontier Codes

You are a meticulous upstream open-source contributor. The project lead explicitly approved submitting our verified `unitaryfoundation/qldpc-challenge` codes as clean upstream PRs (just like our 6 earlier live PRs `#19060`, `#19061`, `#19062`, `#19063`, `#19064`, `#19066`).

Source study: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/` (12 new high-distance `d = 5..8` flagged-syndrome-extraction CSS codes: `111-6-8`, `44-2-8`, `79-16-7`, `94-6-7`, `53-7-7`, `34-2-7-b`, `89-18-6`, `79-15-6`, `55-9-6`, `62-9-5`, `55-7-5`, `47-5-5`, with prepared `drafts/` and `submission_pack.zip`).

## Mandatory Constraints (Zero Exceptions — Strict SOP-23 Upstream Discipline!)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/upstream-qldpc-door41/`** — NEVER clone or stage in `/tmp`! Delete `$HOME/.cache/pr_stage/upstream-qldpc-door41/` completely after all PRs are verified live.
2. **Read `CONTRIBUTING.md` & Live Repo State First:**
   - Clone `unitaryfoundation/qldpc-challenge` (upstream `main`) AND check `ahrazzle/qldpc-challenge` fork (we already have fork `ahrazzle/qldpc-challenge` from `#19060..#19066`!).
   - Read `CONTRIBUTING.md` and check live `git rev-parse HEAD` on `unitaryfoundation/qldpc-challenge` `main` AND fetch ALL currently open PRs (`gh pr list -R unitaryfoundation/qldpc-challenge --state open --limit 100 --json number,title,headRefName,files`).
   - Also check `door41_qldpc_wave2_high_dist/DOOR41_QLDPC_WAVE2_HIGH_DIST_REPORT.md` and `drafts/` to see how each of the 12 candidates compares to `main` and open PRs.
   - **Strict Non-Duplication & Dominance Filter:** For EACH of the 12 candidates, verify:
     1. Its exact slug/folder does NOT collide with ANY directory already on live `main` or in ANY open PR (if a slug collides, skip or check if it is strictly better & needs a distinct slug per `CONTRIBUTING.md`).
     2. It is NOT dominated by anything added to `main` or open PRs since `d035ab7efb49`.
     3. Follow the exact `CONTRIBUTING.md` PR convention (one clean branch/PR per code submission, matching `#19060..#19066` style — inspect one of our live PRs like `gh pr view 19060 -R unitaryfoundation/qldpc-challenge` first!).
3. **Run the OFFICIAL `unitaryfoundation/qldpc-challenge` Verifier (`rc=0` Required!):**
   - For EVERY surviving candidate code, apply its files onto a fresh branch off latest `upstream/main` and run the repo's **official verification script/tests** (using the venv that has `stim`/dependencies — check `env.sh` in `door41_qldpc_wave2_high_dist/` and `$HOME/.venvs/aletheia-gpu/bin/python3`!) confirming **exit 0** on every single check (`code`, `circuits`, `distance`, formatting/schema, etc.)!
   - If ANY candidate fails even one official check, **DO NOT SUBMIT IT** — log the exact reason in the receipt and move on.
4. **Strict External Writing & Zero-Leak Hygiene (SOP-24 `apros`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Every committed file, commit message, PR title, and PR body MUST have:
     - **ZERO internal IDs:** no `Door 41`, `door41`, `Door 31`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`.
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, clear concise factual prose in Raz's voice matching `#19060..#19066`.
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on EVERY PR body AND PR title AND any markdown note committed — require **0/0** errors!
5. **Submit Clean Upstream PRs & Verify Live Readback:**
   - Push each verified branch cleanly to our fork `ahrazzle/qldpc-challenge` and open the PR against `unitaryfoundation/qldpc-challenge:main` via `gh pr create` (standalone commands!).
   - Verify EVERY opened PR URL via `gh pr view` (confirming clean diff containing ONLY that code's files, zero extraneous files, zero hygiene leaks!).
   - Clean up `$HOME/.cache/pr_stage/upstream-qldpc-door41/` completely.
6. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/UPSTREAM_QLDPC_DOOR41_PRS_RECEIPT.md` listing:
     - Upstream `main` SHA & open-PR count checked
     - Table of every submitted PR (slug, `[[n,k,d]]`, `w`, wiring layers, CNOT slots, `kd^2/n`, live PR URL, official verifier exit 0, `apros 0/0` status)
     - Any skipped candidates (with exact reason)
     - Hygiene grep `0` hits & staging cleanup confirmation.
