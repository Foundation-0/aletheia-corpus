# Brief: `wave12-pr-publisher` — Publish Batch 3C (6 New Public Repos + `#1` on `quant-calibration-certs`) + 4 `aska-physical` Org PRs

## Mission
Publish 6 verified brand-new public org repositories, open Breakthrough Tracker `#1` on `Moissanite-Labs/quant-calibration-certs` (already pushed), and open 4 verified branch-protected PRs on existing `aska-physical` repositories under `SOP-11b` / `SOP-14` / `SOP-15` / `SOP-24`.

## Mandatory Gates
1. Load `$HOME/.gemini/config/skills/apros/SKILL.md` (`SOP-24`) before writing any repo description, PR title/body, or Breakthrough Tracker `#1` issue body.
2. For EVERY repo/PR before pushing:
   - Confirm clean git status, zero `__pycache__`, zero `/home/` host paths, zero secrets, `WEIGHTS=0`, zero internal IDs (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), zero model/vendor names in README/PR/issue prose.
   - Verify `sha256sum -c SHA256SUMS` (if present) and `$HOME/.local/bin/aletheia audit-check <repo_dir>` (`PASS`).
   - Run commands strictly single-threaded (`OMP_NUM_THREADS=1`), keep context `<250K`, and never dump full files to stdout.

## Part A — 6 Brand-New Public Org Repos (create public, push `main`, open Breakthrough Tracker `#1`)
1. `Foundation-0/causal-dag-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5r-causal-dag-certs`
2. `Foundation-0/representation-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5s-representation-certs`
3. `Moissanite-Labs/hadamard-incoherence-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5t-hadamard-incoherence-certs`
4. `Moissanite-Labs/ssm-scan-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5w-ssm-scan-certs`
5. `aska-physical/kinematics-screw-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5u-kinematics-screw-certs`
6. `Foundation-0/extremal-graph-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5v-extremal-graph-certs`

## Part B — Breakthrough Tracker `#1` Check on Already-Pushed Repo
7. `Moissanite-Labs/quant-calibration-certs` (`[REDACTED_SECRET:unix_home_path]/Projects/astra-w5y-quant-calibration-certs`): check if Breakthrough Tracker issue exists; if not, open `#1` in crisp `apros` prose citing its verified metrics (`FINDINGS_ASTRA_W5Y_QUANT_CALIBRATION_CERTS_DEC11.md`).

## Part C — 4 Existing `aska-physical` Org Repo PRs (push feature branch ONLY, never `main`; open `apros` PR)
8. `aska-physical/funi-frame` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4a-funi-frame` (branch `feat/exact-shell-envelope-cert`)
9. `aska-physical/cfrp-strengthening` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-strengthening` (branch `feat/exact-aci440-retrofit-cert`)
10. `aska-physical/cfrp-truss` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-truss` (branch `feat/exact-truss-anchor-cert`)
11. `aska-physical/graph-fab` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4i-graph-fab` (branch `feat/exact-graphene-chirality-cert`)
*(For each PR: check `git remote -v` & branch name, fetch `origin/main` to verify mergeability without conflicts, push feature branch, open PR with `gh pr create --base main --head <branch>`, verify `gh pr view --json url,mergeable,state`.)*

## Output & Completion Protocol
1. Write a compact receipt (`<=35` lines: all 6 new repo URLs + `#1` URLs + SHAs, `quant-calibration-certs` `#1` URL, all 4 PR URLs + SHAs + mergeable states, `audit-check` status) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE12_PR_PUBLISHER_DEC11.md`
2. In your final turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, `@coordinator [done]` + URLs + SHAs + receipt path & SHA-256) AND `swarm_wait(since=<head>)`. Never end with `tool_calls=[]`.
