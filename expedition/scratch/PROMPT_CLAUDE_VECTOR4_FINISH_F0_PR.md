ALETHEIA-SCOPE: systems

# Finish & Ship Vector 4 Wilkinson-Cliffs Study PR to Foundation-0/f0

The previous Vector 4 run (`task-58756`) completed all three numerical-linear-algebra experiments (Exp 1 IEEE 14/30-bus AC power flow, Exp 2 Kuramoto swing Hessians, Exp 3 orbital conjunction ellipsoids), verified `3x -I` byte-identical parity, and wrote `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/` + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs_receipt.txt`, then hit timeout right before packaging the `Foundation-0/f0` PR and removing `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/`.

## Strict Guardrails
- **Scope (`H4` clean):** Classical numerical linear algebra, AC power-flow Jacobians, Kuramoto swing Hessians, orbital conjunction ellipsoids, LAPACK (`dsyevd`, `dpotrf`, `dgesv`).
- **NO `lake build`**, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `0` bare `assert`s, `0` pycache.
- **Discovery naming discipline (`LPI-108`):** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/REPORT_VECTOR4_WILKINSON_CLIFFS.md` (with explicit `N0`/`N1` and honest partial-falsification tags for Exp 1 vs Exp 2/3 & retained-factor repair). Do **NOT** create `SOP27_WHY_PEEL_*.md` and do **NOT** call `--mark-peeled`.
- **Public writing & git hygiene (`apros`, `SOP-24`):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) and apply Raz's voice to the `Foundation-0/f0` PR `README.md`, PR body (`--body-file - <<'EOF'`), and tracker comment.
  - Author & committer `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers, ZERO internal IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO vendor names.
- **Verification hygiene:** Re-verify the staged standalone script(s) under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error` via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` for NumPy/SciPy), verify `sha256sum -c SHA256SUMS`, run `$HOME/.local/bin/aletheia audit-check --safety-scan` on BOTH local scratch folder and staged `Foundation-0/f0` PR directory, and `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/` cleanly after pushing!

## Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/` and the existing clone at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/` (`git status`, branches, Vector 4 placement/layout in `Foundation-0/f0`).
2. Finalize `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/REPORT_VECTOR4_WILKINSON_CLIFFS.md` summarizing the honest partial falsification (Exp 1: 0/22 clean AC sign flips, 5/6 stressed solver errors, 11/22 Cholesky/nonsymmetric traps), Exp 2 (160/159/211 trig & 109/136/113 cast false-PD on 456 indefinite Kuramoto Hessians; 0 incorrect decisive abstaining certificates; shift cannot recover original sign), and Exp 3 (5/240 storage PD loss, 106/2796 negative dgesv squared distances, 1236/2705 >10% subtracted-velocity collision probability errors, exact storage boundaries kappa=2^54 & 7.5791225147744018e-17 rad, retained-factor repair < 6.854e-16). Emit deterministic `VECTOR4_WILKINSON_CERT.json` (if not already present) with SHA-256.
3. Stage the clean Vector 4 study folder on a feature branch off `origin/main` in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/` (`README.md` in `apros` prose, verifier script(s), deterministic cert JSON, `SHA256SUMS`). Run `3x -I`, `sha256sum -c SHA256SUMS`, and `$HOME/.local/bin/aletheia audit-check --safety-scan`.
4. Commit cleanly, push branch, open a PR on `Foundation-0/f0` (and post a concise `apros` note on `Foundation-0/f0`'s Breakthrough Tracker issue if one exists), and `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/`.
5. Append concise factual rows to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

## Output Receipt
Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs_receipt.txt` (<= 25 lines) with:
- Headline honest verdict (`N1` Exp 2/3 & abstaining/retained-factor verdicts + `FALSIFIED/PARTIAL` Exp 1 universal-cliff hypothesis) and key exact numbers
- `PR_URL`, `COMMIT_SHA`, `TRACKER` (if posted)
- `REPORT=vector4_wilkinson_cliffs/REPORT_VECTOR4_WILKINSON_CLIFFS.md`
- `VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS`, `BARE_ASSERTS=0`, `PATH_LEAKS=0`, `LAKE_BUILDS=0`, `NO_PEEL_MARKED=YES`, `CLEANUP_OK`.
