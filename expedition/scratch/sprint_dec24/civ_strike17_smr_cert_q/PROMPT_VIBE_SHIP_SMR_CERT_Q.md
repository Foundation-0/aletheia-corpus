# Ship SMRCert-Q to [REDACTED_SECRET:private_org_ref] (PR #34) — Vibe Mistral 5 Flash

You are shipping the audited, sealed **SMRCert-Q** deliverable to **`[REDACTED_SECRET:private_org_ref]`** on branch `feat/smr-cert-q` and opening a clean Pull Request with verified green CI and `apros 0/0` external prose.

## Verified Source Directory (READ-ONLY — DO NOT MODIFY FILES HERE)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike17_smr_cert_q/deliverable/`
Contains: `FINDINGS.md`, `METHODS.md`, `README.md`, `SHA256SUMS`, `smr_engine.py`, `verify_smr_certs.py`, `mutation_tests.py`, `certs/cert1.json`, `certs/cert2.json`, `certs/cert3.json`, `certs/cert4.json`.

## Exact Steps
1. **Verify Sealed Source First:**
   - Run `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike17_smr_cert_q/deliverable && sha256sum -c SHA256SUMS` — must be `10/10 OK`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so your PR description and any touched markdown satisfy the external writing rules 100%.
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py` against `README.md`, `FINDINGS.md`, and `METHODS.md` (`--dupes --strict`) — all must be `0/0` PASS (Astra already verified them).
2. **Prepare Clean Clone & Branch of `[REDACTED_SECRET:private_org_ref]`:**
   - Clone or refresh `/tmp/definition_smr_ship` (`rm -rf /tmp/definition_smr_ship && gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/definition_smr_ship`).
   - Inspect existing track directory naming and CI workflows in `/tmp/definition_smr_ship/tracks/` and `/tmp/definition_smr_ship/.github/workflows/` (follow the exact pattern used by `coldchain-cert-q` / `desal-cert-q` / `electro-cert-q`, e.g., `tracks/smr-cert-q/` and `.github/workflows/smr-cert-q.yml`).
   - Create branch `git checkout -b feat/smr-cert-q` from `main`.
   - Copy all files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike17_smr_cert_q/deliverable/` into `tracks/smr-cert-q/` (ZERO `__pycache__`, ZERO `.pyc`, ZERO extra temp files).
   - Add `.github/workflows/smr-cert-q.yml` triggered on `push` / `pull_request` touching `tracks/smr-cert-q/**` and `.github/workflows/smr-cert-q.yml` that runs:
     - `sha256sum -c SHA256SUMS` inside `tracks/smr-cert-q`,
     - `python3 -I -B verify_smr_certs.py`,
     - `python3 -I -O -B verify_smr_certs.py`,
     - `python3 -I -B -W error verify_smr_certs.py`,
     - `python3 -I -B mutation_tests.py` (keep runtime fast — verify runtime locally first so CI finishes cleanly under 60s!).
   - Run the exact CI commands locally inside `/tmp/definition_smr_ship/tracks/smr-cert-q` and ensure `exit 0` and zero `__pycache__` left behind!
   - Verify zero secrets, zero `/home/` paths, zero internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), zero em-dashes (`—`).
3. **Draft PR Body & Pass `apros` Gate Pre-Post:**
   - Write the PR body to `/tmp/smr_pr_body.md`.
   - Keep it crisp, technical, grounded in exact numbers from `FINDINGS.md` (160 MWth passive SBO cooling, constant-flow blindness missing `209,844 s` subcooling trip, 3 sharp 72 h bifurcation pairs, dual-elevation exchanger + gravity makeup tank proving `>= 199200/260413` (`> 76.4%`) coping gain across all 64 cells with worst upgrade `364,813 s` > best baseline `260,413 s`, exact `492,538 s` First-Law energy ceiling including primary storage with `225372/246269` (`~91.5%`) nominal attainment, `219,896` safety inequalities, `300/300` pinned + `300/300` unpinned mutations killed across 3 Python modes, honest scope limits).
   - Include the single footer line at the bottom:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/smr_pr_body.md --dupes --strict` — MUST exit `0` (`0/0`) before opening the PR!
4. **Commit, Push, Open PR, Wait for CI Green & Live Read-Back Audit:**
   - Commit cleanly on `feat/smr-cert-q` and `git push -u origin feat/smr-cert-q`.
   - Open PR against `[REDACTED_SECRET:private_org_ref]` `main` using `gh pr create --title "Add SMRCert-Q: exact rational passive station-blackout cooling verifier" --body-file /tmp/smr_pr_body.md`.
   - Wait for GitHub Actions CI checks (`gh pr checks <num> --watch`) to go GREEN.
   - Fetch the live PR body via `gh pr view <num> --json body -q .body > /tmp/smr_pr_live.md` and run `verify_apros_gate.py /tmp/smr_pr_live.md --dupes --strict` (`0/0` PASS!).
5. **Write Receipt & Clean Up `/tmp/definition_smr_ship`:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike17_smr_cert_q/PR_SHIP_RECEIPT.md` (`<= 25` lines) recording: PR URL, commit SHA, CI check status & duration, `SHA256SUMS` status, and pre-post + live `apros` gate results.
   - Clean up `/tmp/definition_smr_ship`.
