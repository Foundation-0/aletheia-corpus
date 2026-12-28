# Task: Submit Batch LOCAL32-D (Final 3 CSS qLDPC Codes) to `unitaryfoundation/qldpc-challenge`

You are a meticulous upstream PR engineer. The PI explicitly approved submitting our independently audited, exact-certified qLDPC codes to `unitaryfoundation/qldpc-challenge`.

## Source Data (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable/data/codes/`
- Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable/README.md` (`<=80L`) for exact family details.

## Exact 3 Codes to Submit (Process Synchronously, One Code at a Time — NO background scripts / NO sleep loops!)
1. `528-48-12.json`
2. `506-46-12.json`
3. `484-44-12.json`

## Strict Upstream Protocol
1. **Isolated Workspace:**
   - Work ONLY inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_d/`. Clone `https://github.com/unitaryfoundation/qldpc-challenge.git` (depth 1) and add remote `fork` (`https://github.com/ahrazzle/qldpc-challenge.git`).
2. **Match Proven Format:** Inspect `SUBMIT.md` and `gh pr view 18502 --repo unitaryfoundation/qldpc-challenge --json title,body` to match the exact proven PR format and provenance fields.
3. **Synchronous Per-Code Pipeline (3 codes cleanly within ~20 min):**
   For each of the 3 codes in order:
   - Check `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --search "<slug>"` so we never duplicate an existing PR.
   - Create a fresh branch `submit-<slug>` from `origin/main`.
   - Copy `codes/<slug>.json` (adapting provenance in the copied file only to match PR 18502: authors `@ahrazzle`, origin `submission`, date), write concise `notes/<slug>.md` (following `apros`, zero internal IDs, zero `/home/` paths, zero em dashes, zero vendor/model/CLI names).
   - Run `timeout 120 ./qldpc gate codes/<slug>.json` (if gate times out at 120s on large `n`, log the timeout cleanly and proceed to preflight).
   - Draft the PR body to `/tmp/u32d_<slug>_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's direct voice, zero em dashes, zero internal IDs, zero `/home/` paths, zero `.html`, zero model/vendor/CLI names). End with exactly one footer line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/u32d_<slug>_body.md --dupes --strict` (`0` failures, `0` warnings).
   - Run `timeout 180 ./qldpc preflight --body-file /tmp/u32d_<slug>_body.md` (if skipped/dominated on live `main` + open PRs, log exact reason and skip cleanly without forcing!).
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`), push branch to `fork`, open PR via `gh pr create --repo unitaryfoundation/qldpc-challenge --base main --head ahrazzle:submit-<slug> --title "..." --body-file /tmp/u32d_<slug>_body.md`.
   - Read back the live PR body via `gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body --jq .body > /tmp/u32d_<slug>_live.md` and run `verify_apros_gate.py /tmp/u32d_<slug>_live.md --dupes --strict` (`0` failures, `0` warnings).
   - Pause 3s before next code. Do NOT block waiting for upstream CI if >30s.
4. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_d` (`chmod -R u+w` first) and `/tmp/u32d_*`.
   - Write receipt listing exact PR URLs, `(n,k,d,w,kd^2/n)`, gate/preflight status, and live `apros` `0/0` status to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/NANO_SHIP_UNITARY_QLDPC_LOCAL32_D_RECEIPT.md`
