You are submitting a single verified, schema-0.8-compatible quantum LDPC code (`[[990,110,22]]`, weight 6, score `kd^2/n = 484/9 = 53.7778`, `4.48x` Gross code) to `unitaryfoundation/qldpc-challenge` (standing PI approval).

### Source Code File (READ-ONLY — do NOT modify!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/data/codes/990-110-22.json`
- Verify before starting that `sha256sum` matches the entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/SHA256SUMS`.

### Exact Submission Protocol
1. Check open/merged PRs in `unitaryfoundation/qldpc-challenge` (`gh pr list --repo unitaryfoundation/qldpc-challenge --state all --search "990-110-22" --limit 10`) to ensure `990-110-22` has not already been submitted.
2. Clone our fork `ahrazzle/qldpc-challenge` (or sync fork from `upstream` `unitaryfoundation/qldpc-challenge` `main`) into `/tmp/unitary_qldpc_990_110_22`. Follow the exact repo submission conventions (`git log -n 5 --stat`, `README.md`, `CONTRIBUTING.md`, `./qldpc`).
3. Create fresh branch `submit/990-110-22-w6` off `upstream/main`.
4. Copy `990-110-22.json` into the exact required submission path in the repo (inspect existing PRs/codes directory layout, e.g. `codes/990-110-22.json` or matching `./qldpc` convention). Ensure all schema 0.8 fields are valid and ZERO internal IDs (`LOCAL51`/`CLOUD37`/`sprint_dec`/`LPI-`/`/home/`/model names) appear anywhere in the JSON or commit!
5. Run the official repo verifier gates cleanly (e.g. `./qldpc gate ...` and `./qldpc preflight ...` — check exact CLI arguments via `./qldpc --help` and recent merged/open PRs!). Confirm BOTH pass with exit code 0! Note: if `./qldpc` expects a specific Python venv or `jsonschema`, check `$HOME/.venvs/aletheia-gpu/bin/python3` or system python / `uv` / repo venv first.
6. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and draft a crisp, honest PR body `/tmp/unitary_990_body.md` matching `unitaryfoundation/qldpc-challenge`'s PR template (Raz's voice, zero em dashes, zero internal IDs, zero `/home/` paths, zero model/vendor/CLI names, exact code parameters `[[990, 110, 22]]`, `w = 6`, `kd^2/n = 484/9 = 53.78`, exact gate/preflight pass details). End with exactly one footer line:
   `> Automated posting by agentic team with human oversight.`
   Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" /tmp/unitary_990_body.md --dupes --strict` (`0/0` required!).
7. Commit with `--author="shahid arifuddin <shahid@askaconsult.com>"` (NO `Co-Authored-By` trailer), push branch to `origin` (`ahrazzle/qldpc-challenge`), and open PR against `unitaryfoundation/qldpc-challenge:main`.
8. Re-fetch live PR body (`gh pr view <PR_NUM> --repo unitaryfoundation/qldpc-challenge --json body -q .body > /tmp/unitary_990_live.md`) and confirm `verify_apros_gate.py /tmp/unitary_990_live.md --dupes --strict` passes `0/0`!
9. Watch CI checks (`gh pr checks <PR_NUM> --repo unitaryfoundation/qldpc-challenge --watch` up to 5 min) and record the exact check outcomes.
10. Clean up `/tmp/unitary_qldpc_990_110_22`, `/tmp/unitary_990_body.md`, `/tmp/unitary_990_live.md`.
11. Write a concise receipt (`<=30` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/NANO_SUBMIT_UNITARY_990_RECEIPT.md`
    containing PR URL, branch, commit SHA, `./qldpc gate` + `./qldpc preflight` results, `apros` 0/0 live check, and CI check status.
