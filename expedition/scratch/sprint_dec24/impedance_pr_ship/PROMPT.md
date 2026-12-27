# Task: Ship Opus 5.6 Stieltjes/Pick Impedance Artifact Gate Study to `aska-physical/impedence-analyzers`

You are an execution & packaging engineer (`vibe/mistral-5-0-flash`). Ship the verified Impedance Artifact Rejection & C99 Gate study cleanly to `aska-physical/impedence-analyzers` per `SOP-11b`, `SOP-24` (`apros 0/0`), and `R4` parity.

## Source Deliverables (already verified `7/7 SHA256SUMS OK`, `51/51` checks, `3x R4` `ab91f297ad8cd9c73d49bf140b040e2230bae4a9e9a9b7ef9e166569ff21c13f`)
Source dir: `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_impedance_ndt_bia/`
Files:
- `verify_impedance_artifact_gate.py`
- `artifact_gate_c99.c`
- `IMPEDANCE_ARTIFACT_REJECTION_THEOREMS.md`
- `FINDINGS.md`
- `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`
- `SHA256SUMS`

## Steps
1. Clone `https://github.com/aska-physical/impedence-analyzers.git` (or via `gh repo clone aska-physical/impedence-analyzers repo_imp`) inside `$HOME/Projects/expedition/scratch/sprint_dec24/impedance_pr_ship/repo_imp`. Inspect existing repo layout, open PRs, and branches first (`git branch -a`, `gh pr list --repo aska-physical/impedence-analyzers`).
2. Create fresh branch `feat/stieltjes-pick-artifact-gate` from `origin/main`.
3. Place the study in the repo's natural folder layout (e.g. `studies/stieltjes-pick-artifact-gate/` or matching existing folders if a convention exists). Copy all 7 source files verbatim.
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, then write a concise, direct `README.md` for the study folder in Raz's voice (plain direct prose, zero em-dashes, zero internal IDs like `Track S*`/`SOP-*`/`LPI-*`/`EXP-*`/`CS-*`, zero `/home/` paths, zero model/vendor/CLI names, explicit scope/limitations: simulation & host-compiled C99 only, no clinical/concrete/MCU hardware measurements yet). Update `SHA256SUMS` to include `README.md` (or verify all original 7 files plus `README.md`) and verify `sha256sum -c SHA256SUMS` passes 100%.
5. Re-verify inside the study directory:
   - `3x R4` parity (`~/.venvs/aletheia-gpu/bin/python -I -B`, `-I -O -B`, `-I -B -W error` on `verify_impedance_artifact_gate.py`) — confirm all 3 outputs are byte-identical (SHA-256 `ab91f297ad8cd9c73d49bf140b040e2230bae4a9e9a9b7ef9e166569ff21c13f`), and delete any temp outputs before commit!
   - Compile `artifact_gate_c99.c` with `gcc -std=c99 -O2 -Wall -Wextra -Werror` to `/tmp/test_artifact_gate_c99` and confirm clean compilation, then delete `/tmp/test_artifact_gate_c99`.
   - Confirm zero `/home/`, zero secrets, zero internal IDs, zero `__pycache__`, zero compiled binaries in the repo tree.
6. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `IMPEDANCE_ARTIFACT_REJECTION_THEOREMS.md`, `FINDINGS.md`, and your PR body markdown (`0/0` PASS; include `> Automated posting by agentic team with human oversight.` once at the bottom of the PR body). Note: if `IMPEDANCE_ARTIFACT_REJECTION_THEOREMS.md` or `FINDINGS.md` has any benign prose warning, do NOT break `SHA256SUMS` unless you regenerate `SHA256SUMS` cleanly; fix any real `apros` findings and re-verify `SHA256SUMS`.
7. Commit, push branch `feat/stieltjes-pick-artifact-gate` to `origin`, open PR on `aska-physical/impedence-analyzers`, immediately read back the live PR body via `gh pr view <num> --repo aska-physical/impedence-analyzers --json body --jq .body`, and run `verify_apros_gate.py --dupes --strict` on the live read-back (`0/0` PASS).
8. Write a compact `<=20L` receipt at `$HOME/Projects/expedition/scratch/sprint_dec24/impedance_pr_ship/SHIP_RECEIPT.md` with: PR URL, branch, commit SHA, `3x R4` SHA-256, C99 compile status, `SHA256SUMS` count, and live `apros` status.
