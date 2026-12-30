# Task: Package & Open Public PR to `Foundation-0/quotient-lp-bounds` (Exact Complementary-Cap Presolver & `CUT` Certificates for `SwapArrayLowerBound`)

You are executing a disciplined build-in-public PR strike (`vibe mistral-5-0-flash`, ZERO Lean, ZERO GPU).

## Source Material (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door11_quotient_lp_presolver/`
  - `DOOR11_QUOTIENT_LP_PRESOLVER_AND_CUT6_REPORT.md`
  - `complementary_cap_presolve.py`
  - `cut6_tariff_cert.py`
  - `exact_lp.py`
  - `door11_benchmarks.py`
  - `check_door11.sh`
  - `BENCHMARK.tsv`, `NATIVE.tsv`, `CERTIFICATES.json`
- **MANDATORY writing skill (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting the study `README.md` or the GitHub PR title/body!

## Target Repository (NO New Clones — Use Lightweight Git Worktree!)
- Canonical local checkout: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds`
- Inspect `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds remote -v` and `git fetch origin main` (do NOT disturb the current working branch `expedition/farkas-peeling-and-doob-homotopy`).
- Create a clean lightweight git worktree off `origin/main` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_qlp_complementary_cap` on a fresh branch `feat/complementary-cap-presolver-and-cut-certs`.
- Verify zero path overlap with existing `studies/` on `origin/main` and open PRs via `gh pr list -R Foundation-0/quotient-lp-bounds --state open --json number,title,files` (confirm `studies/complementary-cap-tariff/` is completely clean and conflict-free).

## Required Contents in `studies/complementary-cap-tariff/`
1. Clean, self-contained, production-quality versions of:
   - `complementary_cap_presolve.py`
   - `cut6_tariff_cert.py`
   - `exact_lp.py`
   - `benchmarks.py` (cleanly renamed from `door11_benchmarks.py`, removing ANY internal IDs like `Door 11` / `door11` / `LPI-*` / `SOP-*` / `CS-*` / `[REDACTED_SECRET:unix_home_path]`!)
   - `check.sh` (cleanly renamed from `check_door11.sh`, running R4 3/3 byte-identical checks under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`)
   - `README.md` — drafted strictly in Raz's voice (`apros` skill):
     - Clearly presents BOTH the positive results (`27/27` exact rational simplex agreement, `4/4` native `quotient-lp-bounds` agreement, `9/9` projected `SwapArrayLowerBound` optima for $n=2,3,4$ realized explicitly inside the cut cone `CUT` with zero pentagonal violations, `15.78x` best structured speedup with metric path) AND the honest negative scope finding (`0/3` tight blocks on bundled generic benchmarks, `0.06x` blind overhead without block structure; lower-marginal implication fails under subadditivity alone, requiring the complementary-cap hypothesis).
     - **ZERO internal IDs** (`Door *`, `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`), **ZERO em dashes**, **ZERO `/home/<user>` paths**, **ZERO secrets**, **ZERO `bare assert`s**, **ZERO floats in exact verifiers**.
2. Inspect all existing tests in `Foundation-0/quotient-lp-bounds` and run them alongside `studies/complementary-cap-tariff/check.sh` to guarantee zero regressions and R4 3/3 byte-identical PASS (`PYTHONDONTWRITEBYTECODE=1`, 0 `__pycache__` committed!).
3. Run the `apros` gate verifier on BOTH `studies/complementary-cap-tariff/README.md` AND the drafted PR body file (`/tmp/qlp_pr_body.md`):
   - Find `verify_apros_gate.py` under `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/` or `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` and run it with `--dupes --strict` until **0 violations (`0/0`)**!
   - Also grep every staged file in the worktree for `/home/`, `Door 11`, `door11`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `—` (em dash) and confirm **0 matches**!

## Ship & Clean Up Worktree
1. Commit cleanly on `feat/complementary-cap-presolver-and-cut-certs` (no stray files, no `__pycache__`, no temp logs).
2. Push branch to `origin` and open the PR on `Foundation-0/quotient-lp-bounds` against `main` using `gh pr create --body-file /tmp/qlp_pr_body.md`.
3. Wait ~15s and check `gh pr view <num> -R Foundation-0/quotient-lp-bounds --json url,state,headRefOid,statusCheckRollup`.
4. Remove the temporary worktree cleanly (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds worktree remove [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_qlp_complementary_cap`) so `/home` disk stays clean!

## Output Receipt
Write a concise `<= 30`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door11_quotient_lp_presolver/QLP_PR_SHIPPED_RECEIPT.md` with:
- PR URL, PR number, branch name, commit SHA.
- Exact `check.sh` R4 3/3 SHA-256 digest & existing test status.
- Exact `verify_apros_gate.py --dupes --strict` output on `README.md` and PR body (`0/0`).
- Confirmation that grep for internal IDs / `/home/` / em dashes returned `0` and temporary worktree was removed.
- Final line: `# VERDICT: QLP_PR_SHIPPED`.
