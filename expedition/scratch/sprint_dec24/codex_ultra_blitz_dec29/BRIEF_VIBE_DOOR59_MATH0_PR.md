# Task: Package, Clean, Verify, and Ship Equal-Point Leagues (OEIS A380592(11)) & Quadratic-Field Elliptic-Curve Torsion Certificates to `Foundation-0/math0`

You are a meticulous release engineer shipping a verified pure-mathematics package to `Foundation-0/math0`. Do NOT use Lean or GPU. Stage ONLY inside `$HOME/.cache/pr_stage/math0_a380592_torsquad` (NEVER `/tmp`). Delete the staging directory after the PR is opened.

## 1. Source Artifacts
Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door59_a380592_torsquad`

Key results to preserve faithfully with full provenance and zero exaggeration:
- **Exact extension (`N1`):** OEIS A380592(11) = `16892685077134956432626821285067206614729` (double round-robin tournament equal-point tie counts for $n=11$ teams), cross-checked across an exact integer recurrence and two disjoint three-prime 64-bit CRT reconstructions over scaled 31st-root-of-unity grids (`824.925` CPU seconds total), independently reproducing `a(1..8)` from OEIS rev. 35 plus `a(9) = 6939097800033895442470737` and `a(10) = 121040215950296718995771508111153`.
- **Quadratic-field elliptic-curve torsion rank certificates (`N0` exact rational witnesses):** Exact verification over $\mathbb{Q}(\sqrt{d})$ matching 6 of 10 targeted unconditional rank lower bounds and 3 other entries in Dujella's `torsquad.html` table (including exact witnesses for $C_{11}, C_{13}, C_{14}, C_{18}, C_3 \times C_6, C_4 \times C_4$, and honest reporting of no strict improvement over Dujella's published records).

## 2. Clean Staging & Naming (ZERO Internal IDs / Host Paths / Logs)
1. Clone `Foundation-0/math0` cleanly to `$HOME/.cache/pr_stage/math0_a380592_torsquad` (`git clone --depth 1 https://github.com/Foundation-0/math0.git ...` or `gh repo clone`). Create branch `feat/a380592-n11-and-torsquad-certificates`.
2. Inspect the repo's top-level layout (and recent PRs via `gh pr list --repo Foundation-0/math0 --limit 6`) to match the exact directory convention used by recent pure-math certificate packages (e.g. `packages/a380592_torsquad_certificates/` or `research/a380592_torsquad_certificates/`).
3. Copy ONLY clean research artifacts (report, `CURVES.md`, verifiers, C/Python sources, `curves.json`, `reductions.json`, `direct16.gp`, `direct210.gp`, `hunt/`, `inventory/`, `targeted/`, `tournament/`, `logs/` if clean, `R4.txt`). EXCLUDE `astra_ultra_door59.log`, `Door59.zip`, `STAGING.md` (use its guidance instead), any `.pyc`/`__pycache__`, and any `sources/` snapshots if copyright-sensitive (keep only clean URL citations/hashes).
4. Rename `DOOR59_A380592_TORSQUAD_REPORT.md` -> `README.md` and `verify_door59_exact.py` -> `verify_a380592_exact.py` (updating all internal references cleanly).
5. Scrub EVERY occurrence of:
   - Internal IDs (`Door 59`, `door59`, `Door59`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`)
   - Local host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `expedition/scratch`)
   - Model, vendor, CLI, or agent names (`codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`)
   - Em dashes (`—` / `--` used as em-dash) and `@`-mentions.

## 3. Mandatory Verification (R4 3-Flag Parity + Apros Prose Gate)
1. Run the cleaned Python verifiers inside the staged repo under ALL THREE R4 modes with `PYTHONDONTWRITEBYTECODE=1`:
   - `python3 -I -B ...`
   - `python3 -I -O -B ...`
   - `python3 -I -B -W error ...`
   Ensure `0` bare `assert`s in verification logic, exit code `0` on all three modes, and write/refresh `R4.txt` + `SHA256SUMS` (`sha256sum -c SHA256SUMS` must pass 100%).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and ensure `README.md`, PR title, and PR description follow Raz's voice (`apros`): British spelling where natural, concrete technical prose, zero fluff, zero em dashes, zero internal IDs, zero model/CLI names, honest `N1`/`N0` scope accounting.
3. Run the strict apros gate script (find `verify_apros_gate.py` under `$HOME/.agents/skills/apros/` or `$HOME/Projects/expedition/scripts/`) with `--dupes --strict` on `README.md` and the PR body markdown until it exits `0` with `0/0` findings.
4. Run secret & host-path grep across `git diff` and all staged files (`rg -n "/home/|shahid|Door 59|door59|LPI-|SOP-|codex|astra|vibe|mistral|gemini|claude" .` -> MUST be 0 hits).

## 4. Push, Open PR, Cleanup, and Receipt
1. Commit cleanly, push branch `feat/a380592-n11-and-torsquad-certificates`, and open a PR on `Foundation-0/math0` using `gh pr create`.
2. Verify the live PR URL and check commit SHA.
3. Delete `$HOME/.cache/pr_stage/math0_a380592_torsquad` completely (`rm -rf`).
4. Write the receipt file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door59_a380592_torsquad/MATH0_DOOR59_PR_RECEIPT.md` containing:
   - Live PR URL and commit SHA
   - Exact directory path in `Foundation-0/math0`
   - R4 3-flag parity results (`-I -B`, `-I -O -B`, `-I -B -W error`)
   - `sha256sum -c SHA256SUMS` result
   - `verify_apros_gate.py --dupes --strict` result
   - Secret/host-path/internal-ID grep count (`0`)
   - Confirmation that staging dir was removed.
