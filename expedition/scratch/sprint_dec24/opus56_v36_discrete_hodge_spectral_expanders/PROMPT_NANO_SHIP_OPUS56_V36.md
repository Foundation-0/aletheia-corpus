You are shipping a verified, blinded-audit-PASS (`7/7 PASS`, 0 blockers) pure-mathematics Lean 4.37.1 (`Init`-only) study to our public org repository `[REDACTED_SECRET:private_org_ref]` via a clean pull request.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- BEFORE drafting the PR title or body, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` in full and follow Raz's voice strictly (British spelling where natural, zero em dashes, zero stock intros/LLM fluff, zero internal IDs like `OPUS56*`/`V36`/`SOP-*`/`LPI-*`/`Track S*`/`EXP-Q*`/`AUDIT-*`/`CS-*`/`#45xx`/`ALETHEIA_*`, zero `[REDACTED_SECRET:unix_home_path]` host paths, zero agent/model/vendor names, exact once-per-thread attribution footer matching `[REDACTED_SECRET:private_org_ref]#61`).
- Check `gh pr view 61 --repo [REDACTED_SECRET:private_org_ref] --json title,body,isDraft` to match the exact repo conventions, ready state, and attribution footer style used on `[REDACTED_SECRET:private_org_ref]#61`.
- Author & committer MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- NEVER modify any file inside `deliverable/` — copy verbatim so all `31/31` `SHA256SUMS` match bit-for-bit!
- NEVER push to `main` directly; push ONLY to a fresh feature branch off `origin/main` and open a PR matching `#61`.

SOURCE DELIVERABLE (read-only):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/deliverable/`
- Reference report (for accurate numbers ONLY — do not leak any internal IDs): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/OPUS56_V36_REPORT.md`
- Blinded audit verdict (`7/7 PASS`, 0 blockers): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/AUDIT_FLASH_OPUS56_V36_VERDICT.md`

TARGET REPO & PATH:
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Branch: `studies/discrete-hodge-spectral-expanders` (branched cleanly from latest `origin/main` in a fresh temporary workdir `mktemp -d`, cleaned up after push)
- Target directory inside repo: `studies/discrete-hodge-spectral-expanders/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and inspect `[REDACTED_SECRET:private_org_ref]#61` (`gh pr view 61 --repo [REDACTED_SECRET:private_org_ref] --json title,body,isDraft`).
2. Clone `[REDACTED_SECRET:private_org_ref]` cleanly into a temp directory (`mktemp -d`), create branch `studies/discrete-hodge-spectral-expanders` off `origin/main`, and copy `deliverable/.` into `studies/discrete-hodge-spectral-expanders/`.
3. Verify inside the staged repo directory BEFORE committing:
   - Confirm `studies/discrete-hodge-spectral-expanders/.lake` does NOT exist.
   - Run `(cd studies/discrete-hodge-spectral-expanders && sha256sum -c --status SHA256SUMS)` -> exit 0 (`31/31` files).
   - Check `git check-ignore` on all 31 hashed files + `SHA256SUMS`; confirm all 32 files are tracked cleanly (`git ls-files`).
   - Confirm 0 `.lake/`, 0 `.pyc`, 0 `__pycache__`, 0 ELF binaries, 0 weights, 0 `/home/` paths, 0 internal IDs, 0 agent/vendor names, 0 em dashes.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md` and `FINDINGS.md` -> both `0 failure(s), 0 warning(s)`.
   - Run `verify_independent.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> exit 0, byte-identical output, 0 `__pycache__`, 0 dirtied tracked files.
4. Commit as `shahid arifuddin <shahid@askaconsult.com>` with zero `Co-Authored-By` trailers and a crisp neutral commit message.
5. Draft PR body in a temp file covering all 5 verified pillars honestly (375 public Lean 4.37.1 theorems, 0 forbidden axioms, `leanchecker --fresh` PASS, 43/43 mutation suite rejected; simplicial Hodge–Helmholtz orthogonal decomposition over Q with filled triangle, hollow cycle, tetrahedron boundary, one-face vs two-face punctured tetrahedron Betti split; Kirchhoff equilibrium + Rayleigh monotonicity on unbalanced Wheatstone bridge `(4+3c)/(3+2c)` vs nonlinear Braess routing counterexample `83 -> 92`; Expander Mixing Lemma squared rational form, Hoffman bound tight at `α = 4` on Petersen, easy Cheeger bound; finite Alon–Boppana variance bound, Petersen `{3^1,1^5,-2^4}` `λ^2 = 4 <= 8` cut ratio `1/3`, Cube `Q_3`, and 3-regular two-bridge bottleneck graph which is Ramanujan `λ^2 = 5 <= 8` yet has cut ratio `1/6` and gap `3 - sqrt(5)`; sharp averaging step-size contraction threshold `η <= 2/(λ_2 + λ_max)` and strict decrease `η < 2/λ_max`, plus cut `1/|∂S|` and path quadratic slowdown bounds; honest scope disclosures). Run `verify_apros_gate.py <pr_body.md> --dupes --strict` until `0 failure(s), 0 warning(s)`.
6. Push branch to `origin`, open ready PR matching `#61` (`gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/discrete-hodge-spectral-expanders --title "..." --body-file ...`).
7. Live read-back check: fetch live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/pr_v36_live.md` and run `verify_apros_gate.py /tmp/pr_v36_live.md --dupes --strict` (`0 failure(s), 0 warning(s)`).
8. Poll `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]` until ALL configured CI checks finish and pass.
9. Clean up temp directories and write a concise receipt (`<= 45` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/NANO_SHIP_OPUS56_V36_RECEIPT.md`
   including exact PR number, URL, branch, commit SHA, `SHA256SUMS` status (`31/31 OK`), `apros` live read-back status, exact CI check results, and final status (`SHIPPED_CI_GREEN` or `BLOCKED`).
