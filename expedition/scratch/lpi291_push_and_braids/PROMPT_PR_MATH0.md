# Push Verified Odd-Girth, Spectral Turan, and Union-Closed Studies to `Foundation-0/math0`

Create a clean PR on `Foundation-0/math0` packaging the verified findings from our recent campaign.

## Strict Safety & Repo Hygiene Rules
- NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/math0` directly! Create a temporary worktree off `origin/main` at `/tmp/math0-pr-studies`:
  `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -b feat/uniform-odd-girth-spectral-turan-union-closed /tmp/math0-pr-studies origin/main`
- ZERO edits to `site/` or unrelated study directories.
- ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `C1`..`C5` cluster jargon — use clean public mathematical names!), ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO em dashes (`U+2014`) or en dashes (`U+2013`), ZERO `__pycache__`, ZERO model/vendor names in mathematical claims.
- Follow `apros` public prose discipline: direct, concise, honest scope tags (`N0`/`N1`/provisional `N2`, exact vs float sweep).

## Three Clean Study Directories to Create Under `studies/`
1. **`studies/odd-girth-uniform-bound-and-cut-redundancy/`**
   - Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c1_odd_girth/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c5_blinded_audit/`:
     - Copy & polish `WHY_PEEL_ODD_GIRTH_CLUSTER.md` -> `REPORT.md` (clean title, remove any internal cluster labels while preserving 100% of proofs, exact numbers `1152/577`, `2/(k+4/5)^2`, ball-row parity redundancy, Clebsch `3/64` witness, sparse-half tests, and Komlos `2e -> 2 -> 1152/577` comparison).
     - Copy `verify_cluster1_exact.py` and `check_sym.c` (fix any hardcoded scratch paths so they run cleanly from the study folder!). If `verify_cluster1_exact.py` reads any input certificate from `inputs/`, include that exact minimal certificate file inside `data/` and point to it relatively!
     - Add a concise `README.md` with reproduction commands and SHA-256 table.
2. **`studies/weighted-spectral-turan-rank3/`**
   - Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c2_spectral_turan_verge/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c5_blinded_audit/`:
     - Copy & polish `WHY_PEEL_SPECTRAL_TURAN_VERGE.md` -> `REPORT.md` (include the `n=9` minimal witness `21153253411616/31727930590809`, `n=10` `6760457467824/10084301791405`, `omega=4,5,6` witnesses in `Z^3`, the all-positive `n=9` `DNN \ CP` mechanism, and the independent 40-digit Sturm-interval check on the 11-vertex witness `0.6700261238694162651655908747486736620665...`).
     - Copy `WeightedSpectralTuranCounterexample.lean` (15 zero-axiom theorems) and `verify_cluster2_exact.py` (ensure self-contained relative paths; do NOT copy 128 MB graph tables from `work/`!).
     - Copy `independent_audit_claims12.py` (from `c5_blinded_audit/`) as `verify_sturm_11vertex_independent.py` or keep it clean and self-contained.
     - Add a concise `README.md`.
3. **`studies/union-closed-three-sets-classification/`**
   - Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c4_union_closed_verge/`:
     - Copy & polish `WHY_PEEL_UNION_CLOSED_BRIDGE5.md` -> `REPORT.md` (all 12 three-3-set types: 7 at `1/2`, 5 sharp below `278/559`, `233/469`, `27/55`, `23/47`, `4/9`; all 66 four-3-set types including `2171/4345`, `1093/2189`; branch-and-bound pricing oracle `269,385x` fibre collapse + honest retention ablation).
     - Copy all 4 Lean files (`UnionClosedTriplesBounds.lean`, `UnionClosedTriples6A.lean`, `UnionClosedTriples6B.lean`, `UnionClosedTriples6C.lean`), `verify_cluster4_union_closed.py`, and `bridge5_fibre_pricing.py` (making paths cleanly relative!).
     - Add a concise `README.md`.

## Mandatory Verification Before Push
1. Run every Python verifier in all 3 studies from its own study directory under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if needed) and verify bit-identical stdout and `rc=0`.
2. Compile all 5 Lean files (`WeightedSpectralTuranCounterexample.lean` and the 4 `UnionClosedTriples*.lean`) with `lean` (`rc=0`, `0 sorry`, clean axioms).
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` across EVERY `.md`, `.py`, `.lean`, and `.c` file you add -> ALL must report `ok=True` (`dash=0`, `home=[]`, `id=[]`, `priv=[]`)!
4. Confirm zero `__pycache__` directories and check `git status` / `git diff --stat` (no large binaries/tables!).
5. Commit cleanly, push branch `feat/uniform-odd-girth-spectral-turan-union-closed` to `origin`, open a clean `apros`-audited PR on `Foundation-0/math0` via `gh pr create`, and remove the temporary worktree (`/tmp/math0-pr-studies`).
6. Write a `<=20` line receipt to `RECEIPT_PR_MATH0.md` in the current working directory with: PR URL, commit SHA, R4 hashes for all 3 studies, Lean check results, and hygiene status.
