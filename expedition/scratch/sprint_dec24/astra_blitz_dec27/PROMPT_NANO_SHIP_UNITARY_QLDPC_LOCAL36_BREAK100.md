# Task: Submit ALL 5 Break-100 / Break-40 Crown-Jewel CSS qLDPC Codes to `unitaryfoundation/qldpc-challenge`

You are a meticulous upstream PR engineer. The PI explicitly approved submitting our independently audited, exact-certified CSS qLDPC codes to `unitaryfoundation/qldpc-challenge` (`ahrazzle` already has 4 merged PRs `#18384, #18385, #18386, #18389` and 13 open PRs `#18451..#18477`).

## Source Data (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/`
- Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/README.md` and `data/operators.json` for exact verified parameters and method details (already shipped publicly in `Foundation-0/math0#416`).

## Exact 5 Codes to Submit (Process Synchronously, One Code at a Time — NO background scripts / NO sleep loops!)
1. `800-204-20.json` — `[[800, 204, 20]]` weight 8 (`kd^2/n = 102.00`)
2. `952-242-20.json` — `[[952, 242, 20]]` weight 8 (`kd^2/n = 12100/119 = 101.68`)
3. `792-88-19.json` — `[[792, 88, 19]]` weight 6 (`kd^2/n = 361/9 = 40.11`)
4. `810-162-17.json` — `[[810, 162, 17]]` weight 7 (`kd^2/n = 289/5 = 57.80`)
5. `768-64-13.json` — `[[768, 64, 13]]` weight 5 (`kd^2/n = 169/12 = 14.08`)

## Strict Upstream Protocol
1. **Isolated Workspace:** Work ONLY inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local36_b1/`. Clone `https://github.com/unitaryfoundation/qldpc-challenge.git` (`--depth 1`), add remote `fork` pointing to `https://github.com/ahrazzle/qldpc-challenge.git`, sync `fork` `main` if needed, and build any local accelerator (`timeout 120 ./qldpc build-accel`) ONCE up front.
2. **Match Proven Format:** Inspect `SUBMIT.md` and `gh pr view 18470 --repo unitaryfoundation/qldpc-challenge --json title,body,files` to match the exact working format (one code per PR, branch `submit-<slug>` pushed to `fork`, PR opened with `--head ahrazzle:submit-<slug>`).
3. **Synchronous Per-Code Pipeline (max ~3 min per code, total ~15 min):**
   For each of the 5 codes in order:
   - Create a fresh branch `submit-<slug>` from `origin/main`.
   - Copy `codes/<slug>.json`, write concise `notes/<slug>.md` (following `apros`, zero internal IDs, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes), and generate/include `certs/<slug>.json` if required by `SUBMIT.md` / `./qldpc`.
   - Run `timeout 180 ./qldpc gate codes/<slug>.json` (MUST exit 0; if `./qldpc gate` times out or fails on large `n=800..952` because of distance recomputation, inspect `./qldpc --help` / `SUBMIT.md` for how large-n exact-certified submissions pass gate/preflight, e.g. `--witness` or exact `certs/<slug>.json` certificate format, and if genuinely blocked, record the exact error cleanly and continue to the next code without hanging!).
   - Draft the PR body to `/tmp/u36_<slug>_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's direct voice, zero em dashes, zero `/home/` paths, zero internal IDs like `LOCAL36`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero model/vendor/CLI names, zero duplicate refs). End with the exact footer line ONCE:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/u36_<slug>_body.md --dupes --strict` (`0` failures, `0` warnings).
   - Run `timeout 240 ./qldpc preflight --body-file /tmp/u36_<slug>_body.md` (check live `main` + open PRs, MUST exit 0; if skipped/dominated, log exact reason and move on).
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`), push branch to `fork`, open PR via `gh pr create --repo unitaryfoundation/qldpc-challenge --base main --head ahrazzle:submit-<slug> --title "..." --body-file /tmp/u36_<slug>_body.md`.
   - Read back the live PR body via `gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body --jq .body > /tmp/u36_<slug>_live.md` and run `verify_apros_gate.py /tmp/u36_<slug>_live.md --dupes --strict` (`0` failures, `0` warnings, footer once).
   - Pause 3s before next code. Do NOT block waiting for upstream CI if it takes >30s; just verify PR creation and live `apros` gate.
4. **Clean Teardown:** Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local36_b1/` (`chmod -R u+w` first) and `/tmp/u36_*` completely before exiting.
5. **Write Receipt (`<= 35 lines`):** Write exact summary to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/NANO_SHIP_UNITARY_QLDPC_LOCAL36_RECEIPT.md`
   listing every PR number, URL, `(n,k,d,w)`, `kd^2/n`, gate/preflight status, staged+live `apros` pass status, and any skipped code with exact reason.
