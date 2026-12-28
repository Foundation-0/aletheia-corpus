You are a careful release engineer shipping a verified pure-mathematics Lean 4.37.1 (`Init`-only) study to `[REDACTED_SECRET:private_org_ref]` as a clean ready PR.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- NEVER run `git push` or `gh` chained with `&&`/`;` if sandboxed; run git/gh cleanly and verify each step's exit code.
- NEVER edit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/` directly (read-only source).
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- ZERO internal IDs (`OPUS56*`, `V21`, `V35`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), ZERO model/vendor/CLI/agent names, ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO `.lake/`, ZERO `__pycache__`/`*.pyc`.
- MUST follow `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, write PR title & body in Raz's voice, and pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings) on the PR body BEFORE creating the PR AND on the live read-back via `gh pr view` AFTER creating the PR!

SOURCE DELIVERABLE:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/`
- Independent blinded 7-gate audit PASSED (`VERDICT: PASS`, 0 blockers, 50/50 `SHA256SUMS` OK, 928 Lean 4.37.1 theorems across 37 modules, 0 forbidden axioms, `leanchecker --fresh` PASS, 1,200/1,200 kernel-confirmed Lean==Python mutant parity incl. exact fault order, 14,888 small-case checks, `apros 0/0` on `README.md`, `FINDINGS.md`, `REPORT.md`).

TARGET REPO & PATH:
- Repo: `[REDACTED_SECRET:private_org_ref]` (check recent merged/open PRs `#61` and `#62` via `gh pr list --repo [REDACTED_SECRET:private_org_ref] --limit 5` to match exact conventions!).
- Fresh clone into `/tmp/ship_coding_homology_pr` (DELETE `/tmp/ship_coding_homology_pr` after PR is created and CI passes!).
- Branch: `studies/coding-homology-bounds` (off `main`).
- Destination directory inside repo: `studies/coding-homology-bounds/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to ensure full `apros` compliance.
2. Clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` (or via `gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/ship_coding_homology_pr`) and create branch `studies/coding-homology-bounds` from `origin/main`.
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/.` into `/tmp/ship_coding_homology_pr/studies/coding-homology-bounds/`.
4. Run pre-commit verification inside `/tmp/ship_coding_homology_pr/studies/coding-homology-bounds/`:
   - Confirm `sha256sum -c --status SHA256SUMS` (50/50 OK).
   - Confirm `0` `.lake/`, `0` `__pycache__`, `0` `/home/` paths, `0` internal IDs, `0` em dashes.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` -> confirm 0/0 on all three.
   - Verify `git status` shows ALL 51 files (`50` hashed + `SHA256SUMS`) staged (watch `.gitignore` for any `.log`/`.txt` files; use `git add -f` if needed so `sha256sum -c SHA256SUMS` passes on a clean checkout!).
5. Commit cleanly with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add exact Lean 4.37.1 coding, CSS homology and matroid bounds study"` (ZERO `Co-Authored-By`), push branch `studies/coding-homology-bounds` to `origin`.
6. Draft PR body in `/tmp/pr_body_coding_homology.md` (concise, technical, Raz's voice, exact measured numbers: `928` public Lean 4.37.1 `Init`-only theorems across `37` modules, Tutte `regular = binary ∩ ternary` equality proved, MacWilliams duality, classical coding bounds, CSS chain-complex homology, general Tillich-Zemor hypergraph product `H_X H_Z^T = 0`, Tanner 4-cycle trapping sets, Fano/non-Fano/`U_{2,4}` matroid obstructions, `1,200/1,200` kernel-confirmed Lean==Python mutant parity, `14,888` small-case checks, `50/50 SHA256SUMS`, zero external Lean dependencies). Run `verify_apros_gate.py /tmp/pr_body_coding_homology.md --dupes --strict` until `0` errors & `0` warnings!
7. Open a READY (non-draft, matching `#61` and `#62`) PR on `[REDACTED_SECRET:private_org_ref]` via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/coding-homology-bounds --title "..." --body-file /tmp/pr_body_coding_homology.md`.
8. Immediately read back the live PR body via `gh pr view <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > /tmp/pr_live_coding_homology.md` and run `verify_apros_gate.py /tmp/pr_live_coding_homology.md --dupes --strict` -> confirm `0/0`!
9. Poll `gh pr checks <PR_NUM> --repo [REDACTED_SECRET:private_org_ref]` until all CI checks finish (timeout 600s). Confirm 100% PASS!
10. Clean up `/tmp/ship_coding_homology_pr`, `/tmp/pr_body_coding_homology.md`, `/tmp/pr_live_coding_homology.md` and write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/NANO_SHIP_OPUS56_V35_RECEIPT.md` containing: PR URL, PR number, commit SHA, file count, `SHA256SUMS` status, live `apros` check result, and exact CI check status.
