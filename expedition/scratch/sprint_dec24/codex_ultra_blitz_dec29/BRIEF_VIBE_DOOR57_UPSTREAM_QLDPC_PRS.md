# Task: Live Freshness Check, Official Verifier Gate, and Clean Upstream PRs to `unitaryfoundation/qldpc-challenge` for Wave 3 High-Distance CSS Codes

You are a meticulous upstream open-source contributor. The project lead explicitly approved submitting our verified `unitaryfoundation/qldpc-challenge` CSS codes as clean upstream PRs. Do NOT use GPU or Lean.

Source study: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door57_qldpc_wave3_high_d/`
(`15` exact-certified Pareto-advancing CSS codes in `candidates/`: `150-30-11-b`, `160-32-10-c`, `128-32-8`, `63-13-8`, `144-18-10`, `136-14-11`, `140-20-9`, `79-17-7`, `118-10-11`, `113-10-9`, `122-6-9`, `132-2-14`, `120-2-13`, `90-2-11`, `78-2-10`).

## Mandatory Constraints (Strict Upstream Discipline)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/upstream-qldpc-wave3/`** — NEVER clone or stage in `/tmp`! Delete `$HOME/.cache/pr_stage/upstream-qldpc-wave3/` completely after all PRs are verified live.
2. **Read `CONTRIBUTING.md`, `SUBMIT.md`, & Live Repo State First:**
   - Clone `unitaryfoundation/qldpc-challenge` (`upstream/main`) and connect our existing fork `ahrazzle/qldpc-challenge`.
   - Fetch live `git rev-parse HEAD` on `unitaryfoundation/qldpc-challenge` `main` AND list ALL currently open PRs (`gh pr list -R unitaryfoundation/qldpc-challenge --state open --limit 100 --json number,title,headRefName,files`).
   - Also inspect one of our recently opened/merged PRs (`gh pr view 19060 -R unitaryfoundation/qldpc-challenge` and `gh pr view 19089 -R unitaryfoundation/qldpc-challenge`) to match the exact file structure, commit format, and prose style expected by the maintainers.
   - **Strict Non-Duplication & Dominance Filter:** For EACH of the 15 candidate directories in `candidates/`, verify against LIVE `main` AND ALL currently open PRs:
     1. Exact slug/code JSON does NOT collide with ANY file already on live `main` or in ANY open PR.
     2. Exact `(n, k, d, w)` tuple is NOT duplicated or strictly dominated by anything added to `main` or open PRs after `31ccd0826fc9`.
     3. One clean branch & PR per surviving code submission (following `SUBMIT.md` / `CONTRIBUTING.md` exact layout: `codes/<slug>.json`, `notes/<slug>.md`, certificate files if required by `SUBMIT.md`).
3. **Run the OFFICIAL `unitaryfoundation/qldpc-challenge` Verifier (`rc=0` Required!):**
   - For EVERY surviving candidate code, apply ONLY its files onto a fresh branch off latest `upstream/main` and run the repo's official CLI verifier, format checker, and certificate checker (check `results/official/receipts.csv` and `official.py` in source dir to see the exact official commands).
   - If ANY candidate fails even one official check, **DO NOT SUBMIT IT** — log the exact reason in the receipt and move on.
4. **Strict External Writing & Zero-Leak Hygiene (`apros`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Every committed note, JSON metadata, commit message, PR title, and PR body MUST have:
     - **ZERO internal IDs:** no `Door 57`, `door57`, `Door 41`, `Door 31`, `Wave 3`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `codex`, `vibe`, `mistral`, `gemini`, `claude`, `opus`.
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, clear concise factual prose in Raz's voice matching `#19060` and `#19089`.
     - Clearly state scope (exact code distances $d_X = d_Z = d$, two-layer locality radius 7, no circuit fault distance claimed).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on EVERY committed markdown note, PR title, and PR body — require `0` failures and `0` warnings!
5. **Submit Clean Upstream PRs & Verify Live Readback:**
   - Push each verified branch cleanly to `ahrazzle/qldpc-challenge` and open the PR against `unitaryfoundation/qldpc-challenge:main` via `gh pr create --repo unitaryfoundation/qldpc-challenge`.
   - Verify EVERY opened PR URL via `gh pr view` (confirming clean diff containing ONLY that code's files, zero hygiene leaks!).
   - Clean up `$HOME/.cache/pr_stage/upstream-qldpc-wave3/` completely (`rm -rf`).
6. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door57_qldpc_wave3_high_d/UPSTREAM_QLDPC_DOOR57_PRS_RECEIPT.md` listing:
     - Upstream `main` SHA & open-PR count checked
     - Table of every submitted PR (slug, `[[n,k,d]]`, `w`, `q`, `kd^2/n`, live PR URL, official verifier exit `0`, `apros 0/0` status)
     - Any skipped candidates (with exact reason)
     - Hygiene grep `0` hits & staging cleanup confirmation.
