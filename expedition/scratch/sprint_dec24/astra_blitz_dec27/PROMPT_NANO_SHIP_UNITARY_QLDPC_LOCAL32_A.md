# Task: Submit Batch LOCAL32-A (Top 5 Break-80 CSS qLDPC Codes) to `unitaryfoundation/qldpc-challenge`

You are a meticulous upstream PR engineer. The PI explicitly approved submitting our independently audited, exact-certified CSS qLDPC codes to `unitaryfoundation/qldpc-challenge` (`ahrazzle` already has 4 merged PRs `#18384, #18385, #18386, #18389` and 13+ open PRs `#18451..#18477`).

## Source Data (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable/data/codes/`
- Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable/README.md` for exact verified parameters and method details (already shipped publicly in `Foundation-0/math0#413`).

## Exact 5 Codes to Submit (Process Synchronously, One Code at a Time — NO background scripts / NO sleep loops!)
1. `608-156-18.json` — `[[608, 156, 18]]` weight 8 (`kd^2/n = 3159/38 = 83.13`)
2. `616-158-18.json` — `[[616, 158, 18]]` weight 8 (`kd^2/n = 6399/77 = 83.10`)
3. `612-68-18.json` — `[[612, 68, 18]]` weight 6 (`kd^2/n = 36.00`, 3x Gross code)
4. `640-128-17.json` — `[[640, 128, 17]]` weight 7 (`kd^2/n = 289/5 = 57.80`)
5. `720-60-13.json` — `[[720, 60, 13]]` weight 5 (`kd^2/n = 169/12 = 14.08`)

## Strict Upstream Protocol
1. **Isolated Workspace:** Work ONLY inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_a/`. Clone `https://github.com/unitaryfoundation/qldpc-challenge.git` (`--depth 1`), add remote `fork` pointing to `https://github.com/ahrazzle/qldpc-challenge.git`, and build any local accelerator (`timeout 120 ./qldpc build-accel`) ONCE up front.
2. **Match Proven Format:** Inspect `SUBMIT.md` and `gh pr view 18470 --repo unitaryfoundation/qldpc-challenge --json title,body,files` to match the exact working format (one code per PR, branch `submit-<slug>` pushed to `fork`, PR opened with `--head ahrazzle:submit-<slug>`).
3. **Synchronous Per-Code Pipeline (max ~3 min per code, total ~15 min):**
   For each of the 5 codes in order:
   - Create a fresh branch `submit-<slug>` from `origin/main`.
   - Copy `codes/<slug>.json`, write concise `notes/<slug>.md` (following `apros`, zero internal IDs, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes), and generate/include `certs/<slug>.json` if required by `SUBMIT.md` / `./qldpc`.
   - Run `timeout 180 ./qldpc gate codes/<slug>.json` (MUST exit 0; if blocked/timeout on large n, inspect `./qldpc --help` / `SUBMIT.md` for certificate format; if genuinely blocked, log exact error cleanly and continue to next code).
   - Draft the PR body to `/tmp/u32a_<slug>_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's direct voice, zero em dashes, zero `/home/` paths, zero internal IDs like `LOCAL32`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero model/vendor/CLI names, zero duplicate refs). End with the exact footer line ONCE:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/u32a_<slug>_body.md --dupes --strict` (`0` failures, `0` warnings).
   - Run `timeout 240 ./qldpc preflight --body-file /tmp/u32a_<slug>_body.md` (check live `main` + open PRs, MUST exit 0; if skipped/dominated, log exact reason and move on).
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`), push branch to `fork`, open PR via `gh pr create --repo unitaryfoundation/qldpc-challenge --base main --head ahrazzle:submit-<slug> --title "..." --body-file /tmp/u32a_<slug>_body.md`.
   - Read back the live PR body via `gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body --jq .body > /tmp/u32a_<slug>_live.md` and run `verify_apros_gate.py /tmp/u32a_<slug>_live.md --dupes --strict` (`0` failures, `0` warnings, footer once).
   - Pause 3s before next code. Do NOT block waiting for upstream CI if it takes >30s; just verify PR creation and live `apros` gate.
4. **Clean Teardown:** Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_a/` (`chmod -R u+w` first) and `/tmp/u32a_*` completely before exiting.
5. **Write Receipt (`<= 35 lines`):** Write exact summary to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/NANO_SHIP_UNITARY_QLDPC_LOCAL32_A_RECEIPT.md`
   listing every PR number, URL, `(n,k,d,w)`, `kd^2/n`, gate/preflight status, staged+live `apros` pass status, and any skipped code with exact reason.
