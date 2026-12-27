# Ship AeroCert-Q to [REDACTED_SECRET:private_org_ref] (PR #35) — Vibe Mistral 5 Flash

You are shipping the audited, sealed **AeroCert-Q** deliverable to **`[REDACTED_SECRET:private_org_ref]`** on branch `feat/aero-cert-q` and opening a clean Pull Request with verified green CI and `apros 0/0` external prose.

## Verified Source Directory (READ-ONLY — DO NOT MODIFY FILES HERE)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike16_aero_cert_q/deliverable/`
Contains: `FINDINGS.md`, `README.md`, `SHA256SUMS`, `aero_engine.py`, `verify_aero_certs.py`, `mutation_tests.py`, `run_all.py`, and `certs/cert{1_static_blindness,2_survival_cliff,3_escape_envelope,4_obstruction}.json`.

## Exact Steps
1. **Verify Sealed Source First:**
   - Run `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike16_aero_cert_q/deliverable && sha256sum -c SHA256SUMS` — must be `10/10 OK`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md` and `FINDINGS.md` inside the deliverable (verify `0/0` PASS; if either has any lint violation, note it — do not alter sealed files without updating `SHA256SUMS` in the repo copy only).
2. **Prepare Clean Clone & Branch of `[REDACTED_SECRET:private_org_ref]`:**
   - `rm -rf /tmp/definition_aero_ship && gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/definition_aero_ship`
   - Create branch `git checkout -b feat/aero-cert-q` from `main`.
   - Inspect existing track directory naming and CI workflow structure in `/tmp/definition_aero_ship/tracks/` and `.github/workflows/`.
   - Copy all files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike16_aero_cert_q/deliverable/` into `tracks/aero-cert-q/` (ZERO `__pycache__`, ZERO `.pyc`, ZERO extra temp files).
   - Add `.github/workflows/aero-cert-q.yml` triggered on `push` / `pull_request` touching `tracks/aero-cert-q/**` and `.github/workflows/aero-cert-q.yml` that runs inside `tracks/aero-cert-q`:
     - `sha256sum -c SHA256SUMS`
     - `python3 -I -B verify_aero_certs.py` (or `python3 -I -B run_all.py` — time `run_all.py` locally first! If `run_all.py` runs under `90s`, use `python3 -I -B run_all.py`; if longer, run `sha256sum -c SHA256SUMS`, `python3 -I -B verify_aero_certs.py`, `python3 -I -O -B verify_aero_certs.py`, `python3 -I -B -W error verify_aero_certs.py`, and `python3 -I -B mutation_tests.py`).
   - Run the exact CI commands locally in `/tmp/definition_aero_ship/tracks/aero-cert-q` and confirm `exit 0` and zero `__pycache__` left behind!
   - Confirm zero secrets, zero `/home/` paths, zero internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), zero em-dashes (`—`).
3. **Draft PR Body & Pass `apros` Gate Pre-Post:**
   - Write the PR body to `/tmp/aero_pr_body.md`, grounded in exact figures from `FINDINGS.md`:
     - Exact-rational (`fractions.Fraction`, zero floats) motor-out + battery voltage-sag + vortex-ring-state (VRS) emergency flight verifier for a 6-rotor electric VTOL.
     - Static-margin blindness: `3671/3924` (`93.55%`) static surplus yet vertical yaw-locked recovery fails by `2569753/32768 m` and drops below `34 V` at flare, whereas 5-rotor yaw-relaxed forward escape lands with `>= 396143884811/1099511627776` charge.
     - Sharp survival cliffs: all 10 pairs have relative width `<= 3/1157` (`< 1/256`; tightest `2/2359` on battery resistance).
     - Full 3D uncertainty box (`256` cells, `729` corners): certified reserve-charge savings `138/1043` (`13.23%`) to `117/562` (`20.82%`) across every cell (`905/2048` escape ceiling vs `> 261/512` baseline floor).
     - Necessary touchdown electrical-power obstruction: escape reaches `> 92%` of the cutoff-tightened physical ceiling (`R <= 374/P`), full box `> 80%`.
     - Verification: `2,205,340` exact checks per Python mode, `298/298` pinned + `298/298` unpinned mutations killed (`29` engine faults, `9` verifier probes), `3/3` Python mode byte parity, `10/10 SHA256SUMS`, plus honest model scope notes.
   - Include the single footer line at the bottom:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/aero_pr_body.md --dupes --strict` — MUST exit `0` (`0/0`) before opening the PR!
4. **Commit, Push, Open PR, Wait for CI Green & Live Read-Back Audit:**
   - Commit cleanly on `feat/aero-cert-q` and `git push -u origin feat/aero-cert-q`.
   - Open PR against `[REDACTED_SECRET:private_org_ref]` `main` using `gh pr create --title "Add AeroCert-Q: exact rational motor-out voltage-sag and VRS escape verifier" --body-file /tmp/aero_pr_body.md`.
   - Wait for GitHub Actions CI checks (`gh pr checks <num> --watch`) to go GREEN.
   - Fetch the live PR body via `gh pr view <num> --json body -q .body > /tmp/aero_pr_live.md` and run `verify_apros_gate.py /tmp/aero_pr_live.md --dupes --strict` (`0/0` PASS!).
5. **Write Receipt & Clean Up `/tmp/definition_aero_ship`:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike16_aero_cert_q/PR_SHIP_RECEIPT.md` (`<= 25` lines) recording: PR URL, commit SHA, CI check status & duration, `SHA256SUMS` status, and pre-post + live `apros` gate results.
   - Clean up `/tmp/definition_aero_ship`.
