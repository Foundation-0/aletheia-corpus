# Mission: Ship 6 Verified qLDPC CSS Frontier Record Candidates (Math0 + Unitary Foundation qLDPC Challenge PRs)

You are executing a verified shipping mission for 6 newly discovered and independently verified quantum LDPC CSS frontier record candidates stored in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door31_qldpc_challenge_records/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before drafting or editing any external-facing markdown, README, commit message, or PR description!

## Hard Rules (Non-Negotiable)
1. **External Writing Gate (`apros` / SOP-24):** EVERY README, PR title, PR body, and commit message MUST pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` errors and `0` warnings.
   - ZERO em dashes (`—`), ZERO en dashes used as sentence breaks, ZERO AI stock phrasing, British spelling where natural, Raz's direct, technically dense voice.
   - ZERO internal tracking IDs (`Door 31`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CLOUD-*`).
   - ZERO `/home/<user>` paths, ZERO secrets, ZERO model/vendor/CLI/agent names anywhere in committed files, diffs, or PR bodies.
2. **NO Lean builds (`lake build`) and NO GPU usage** (`CUDA_VISIBLE_DEVICES=""` everywhere).
3. **Clean Git Hygiene:** Never clone full repos into `expedition/`. Use lightweight `git worktree` (on existing local repos) or a temporary `/tmp/qldpc_pr_stage_<pid>` directory, and remove temporary worktrees/dirs once PRs are opened.

## Part A — Build-in-Public PR on `Foundation-0/math0`
1. Inspect `DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md`, `SUBMISSION_SHA256SUMS`, `audit/`, `certs/`, `drafts/`, `patches/`, and verification scripts (`checks.sh`, `independent.sh`, `flag_order.py`, `make_memory.py`, `package_candidate.py`, `export_pack.py`).
2. Create a clean branch from `origin/main` in `Foundation-0/math0` (use a temporary worktree or shallow clone in `/tmp/math0_qldpc_pr`).
3. Add a clean, self-contained study directory `studies/qldpc-css-frontier/` containing:
   - `README.md` (clean `apros 0/0` summary of all 6 codes: `76-13-5`, `21-9-3-b`, `18-6-3`, `21-7-3`, `9-5-2-b`, `13-9-2`, exact parameters, parity-check & syndrome-circuit facts, verification commands, prior-art table snapshot pinned to `unitaryfoundation/qldpc-challenge@cd3e7d929124`, and honest scope notes).
   - Clean code artifacts (`codes/` / `pr_staging/` JSON/YAML/stim/circuits, independent verification scripts, `certs/` JSON/txt certificates, `SHA256SUMS`).
   - DO NOT commit giant logs (`astra_ultra_door31.log`, `13.9 MB` `OFFICIAL_VERIFIER_OUTPUT.txt`, `.memo/`, `.cli-memo/`, `.bin/`, `__pycache__/`). Keep the committed PR crisp and clean (`< 5 MB` total).
4. Re-verify all 6 codes with the independent Python verifier under R4 3/3 (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) inside the staged study directory (and check no bare `assert`s or host paths exist in committed scripts).
5. Run `verify_apros_gate.py --dupes --strict` on `studies/qldpc-css-frontier/README.md` and the PR body.
6. Push branch and open PR on `Foundation-0/math0` via `gh pr create`. Record the PR URL and commit SHA.

## Part B — Upstream PRs to `unitaryfoundation/qldpc-challenge` (PI-Approved SOP-23)
PI explicitly approved and requested posting these verified qLDPC challenge codes as PRs to `unitaryfoundation/qldpc-challenge`.
1. Fetch the live upstream `unitaryfoundation/qldpc-challenge` repo (`gh api repos/unitaryfoundation/qldpc-challenge/commits/main`, `gh pr list --repo unitaryfoundation/qldpc-challenge --state open --limit 50`, and read upstream `CONTRIBUTING.md` / `README.md` / `TRACKS.md`).
2. **Freshness & Anti-Duplicate Gate:** Compare live upstream `main` + open PRs against the pinned snapshot (`cd3e7d9291242ddd941e505cedd884623107cfc8`). If ANY of the 6 codes (`76-13-5`, `21-9-3-b`, `18-6-3`, `21-7-3`, `9-5-2-b`, `13-9-2`) has been superseded or duplicated by a commit/PR merged or opened since `cd3e7d929124`, SKIP that specific code and document why in the receipt!
3. Check `CONTRIBUTING.md` requirements carefully (branch naming, 1-code-per-PR vs multi-code, required fields, official verifier invocation, file paths, formatting, commit hygiene, license/attribution).
4. Check `drafts/<id>.md` and `drafts/<id>.title.txt` and `patches/<id>.patch` for EVERY surviving code:
   - Inspect every byte of each patch: confirm zero `/home/` paths, zero internal IDs, zero secrets, zero extraneous files, strict conformance to upstream repo schema.
   - Revise each PR body if needed so it passes `verify_apros_gate.py --dupes --strict` with `0/0` AND satisfies every `CONTRIBUTING.md` checklist item.
5. Fork `unitaryfoundation/qldpc-challenge` to `ahrazzle/qldpc-challenge` (if not already forked; sync fork with upstream `main`).
6. For each surviving verified code (in priority order: `76-13-5`, `21-9-3-b`, `18-6-3`, `21-7-3`, `9-5-2-b`, `13-9-2`), on its own clean branch from upstream `main`:
   - Apply the patch cleanly (`git apply --check` then `git apply`).
   - Run the repository's **official verifier** directly inside the forked checkout on that branch and confirm `RC=0` PASS!
   - Commit cleanly, push branch to `ahrazzle/qldpc-challenge`, and open the upstream PR against `unitaryfoundation/qldpc-challenge` `main` using `gh pr create --repo unitaryfoundation/qldpc-challenge --head ahrazzle:<branch> ...`.
   - Confirm each PR opened cleanly (`gh pr view`) and wait ~2s between PR creations so we respect GitHub rate limits.

## Deliverable Receipt
Write a concise, verified receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door31_qldpc_challenge_records/QLDPC_PRS_SHIPPED_RECEIPT.md`
Include:
- `Foundation-0/math0` PR URL, branch, commit SHA, R4 3/3 output, `apros` 0/0 status.
- Upstream freshness check (`main` SHA + open PR count) and table of all 6 codes (`76-13-5`, `21-9-3-b`, `18-6-3`, `21-7-3`, `9-5-2-b`, `13-9-2`) with their `unitaryfoundation/qldpc-challenge` PR URLs, commit SHAs, official verifier exit codes, and `apros` 0/0 status.
- Confirmation that temporary `/tmp` staging directories were cleaned up.
