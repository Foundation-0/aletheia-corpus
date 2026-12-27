# Final Live Submit: 4 Pre-Validated qLDPC Codes to unitaryfoundation/qldpc-challenge

You are a surgical release engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before posting ANY external prose, MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## CRITICAL TIME-SAVING RULE: DO NOT RE-RUN DRY-RUNS OR DISTANCE SEARCHES!
All 4 candidate JSON files ALREADY passed upstream's dry-run validator (`"ok": true`) in `/tmp/qldpc_submit/`:
- `P14_candidate.json` -> `168-28-9` (`[[168, 28, 9]]`, w=6)
- `P17_candidate.json` -> `204-34-10` (`[[204, 34, 10]]`, w=6)
- `P24_candidate.json` -> `288-48-11` (`[[288, 48, 11]]`, w=6)
- `Q20_candidate.json` -> `160-44-10` (`[[160, 44, 10]]`, w=6)

Notes are in `/tmp/qldpc_submit/notes/{168-28-9,204-34-10,288-48-11,160-44-10}.md`.
PR bodies are in `/tmp/qldpc_submit/bodies/{168-28-9,204-34-10,288-48-11,160-44-10}.md`.
Repo clone is at `/tmp/unitary_qldpc_pr`.

## Exact 5-Step Execution Plan (Fast, Clean, Zero Redundant Compute)
1. **Check Existing PRs & Upstream Model/Harness Rules (30s):**
   - Run `gh pr list --repo unitaryfoundation/qldpc-challenge --author ahrazzle --state all --json number,title,state,url` to make sure we don't duplicate any already-opened PR.
   - Inspect `/tmp/unitary_qldpc_pr/SUBMIT.md` and `/tmp/unitary_qldpc_pr/verify/` (specifically model/harness/family validation rules) AND `/tmp/qldpc_submit/P*_dryrun.json` to check exact `--model`, `--harness`, and `--family` flags required by `./qldpc submit`.
   - Note: `/tmp/qldpc_submit/live_submit.sh` currently has `--model "GPT-6 Astra Pro" --harness "ChatGPT agent"` — DO NOT blindly use that unless upstream enforces a strict enum! Check upstream's actual validator: if free-text, use accurate attribution (e.g. `--model "GPT-6.3 Astra" --harness "Codex CLI"` or whatever upstream's validator accepts cleanly — verify with upstream's schema!).
2. **Audit All 4 Notes & PR Bodies Against `apros` Gate (`0/0`):**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every file in `/tmp/qldpc_submit/notes/*.md` and `/tmp/qldpc_submit/bodies/*.md`.
   - Verify ZERO `/home/` paths, ZERO internal IDs (`V3`, `R1`, `R2`, `R4`, `Track S*`, `SOP-*`, `LPI-*`, `EXP-*`, `Wave`, `Round`), ZERO em-dashes (U+2014).
   - Ensure each PR body (or note if `./qldpc submit` builds the PR body directly — check how `./qldpc submit` populates the PR description!) ends cleanly with the single line: `> Automated posting by agentic team with human oversight.` (once per PR!). Fix any file that fails `0/0` until ALL pass `0/0`.
3. **Open 4 Separate Upstream PRs (One Code Per PR via `./qldpc submit --no-deep`):**
   - Check `/tmp/qldpc_submit/P24_dryrun.json` and `P14/P17/Q20_dryrun.json` for whether each code is `"dominates"` / new record / leaderboard entry (read `cat` / `jq` on `P*_dryrun.json`!). Submit every qualifying code cleanly (expecting all 4: `168-28-9`, `204-34-10`, `288-48-11`, `160-44-10`, one PR each!).
   - Before each submission, ensure `/tmp/unitary_qldpc_pr` is on a clean `main` checkout (`git status` clean) so branches don't bleed across PRs!
   - If `./qldpc submit` creates its own PR body, immediately inspect the live PR body (`gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body > /tmp/live_pr_<slug>.md`), verify with `verify_apros_gate.py --dupes --strict`, and if needed update the PR body cleanly via `gh pr edit` so EVERY live PR body passes `0/0` AND preserves all upstream-required machine-parsed fields (NEVER delete required metadata/JSON blocks from upstream's PR template!).
4. **Verify Live PR URLs & Initial CI Checks:**
   - Capture every live PR number, URL, branch, commit SHA, live `apros` gate result, and CI check status (`gh pr checks <num> --repo unitaryfoundation/qldpc-challenge`).
5. **Write Receipt & Clean Up:**
   - Write a crisp (`<=35` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md` with all 4 PR URLs, parameters `(n, k, d, w)`, exact model/harness metadata used, live `apros` gate results, and CI status.
   - Only remove `/tmp/qldpc_submit` and `/tmp/unitary_qldpc_pr` AFTER all 4 PRs are live and verified! (If any code is rejected by upstream, leave its error log noted in the receipt and keep nothing dirty.)
