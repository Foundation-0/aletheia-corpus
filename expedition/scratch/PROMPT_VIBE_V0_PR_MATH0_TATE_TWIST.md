Tier `V0` 1-Pass Direct Ship: Open a clean PR to `Foundation-0/math0` for the Track 1A Wave 4 Tate-twist / inert-staircase / two-moment reflected supercongruence results (already audited `PASS_WITH_MINOR_NOTES`, `0` blocking, `8` minor notes `N1–N8`).

### Strict Rules & Hygiene (`V0` Mechanical Gate)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first — write all repo docs and the PR description in crisp `apros` prose (short declarative sentences, no fluff, honest scope/conjecture boundaries).
- **ZERO internal tracking IDs** (`Track S*`, `Track 1A`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `Wave 4`, `AUDIT-*`), **ZERO `/home/` host paths**, and **ZERO AI/model/CLI names** in ANY committed file or PR body!
- Do NOT run `lake build` locally if `MemAvailable < 2 GiB` — `TateLift.lean` is already verified in `lean.log` (`10` theorems, `0` sorry/admit/axiom).
- Do NOT commit `data.csv` (667 KB) or `jobs.txt` (78 KB) or compiled binary `grid`! Commit ONLY clean source files (`TateLift.lean`, `lakefile.toml`, `lean-toolchain`, `verify.py`, `grid.cpp`, `README.md` / `FINDINGS.md` with `N1–N8` fixed).

### Exact Procedure
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_TRACK1A_TATE_TWIST_W4.md` (focus on minor notes `N1–N8` and Draft-PR readiness conditions) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/{FINDINGS.md,TateLift.lean,verify.py,grid.cpp,lakefile.toml,lean-toolchain}`.
2. Clone or update `Foundation-0/math0` in `/var/tmp/math0_tate_twist_pr` (`git clone https://github.com/Foundation-0/math0.git /var/tmp/math0_tate_twist_pr` or `git fetch && git checkout main && git pull --ff-only`), inspect existing folder layout in `math0` (especially `bala` / `supercongruence` / `tate` folders) to match repo conventions cleanly.
3. Create branch `feat/tate-twist-supercongruence-lifts`, add a clean subfolder (e.g. `tate-twist-lifts/` or matching existing convention in `math0`) containing:
   - `TateLift.lean`, `lakefile.toml`, `lean-toolchain` (pure-`Init` Lean `v4.36.0`)
   - `verify.py` (ensure `0` bare asserts, `3× -I` runnable) and `grid.cpp`
   - `README.md` (clean `apros` exposition incorporating `FINDINGS.md` with ALL 8 minor notes `N1–N8` from `BLIND_AUDIT_TRACK1A_TATE_TWIST_W4.md` addressed, clearly separating proved unconditional results, conditional Lean operator algebra, and the remaining open mod-$N^2$ step!).
4. Run deterministic `V0` checks:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify.py` (plus `-I -O -B` and `-I -B -W error`, confirming identical output & exit `0`),
   - `$HOME/.local/bin/aletheia audit-check --safety-scan` on EVERY staged file (`PASS`, `0` leaks/paths/internal IDs).
5. Commit cleanly, push `feat/tate-twist-supercongruence-lifts` to `origin` (`Foundation-0/math0`), and open a live PR on `Foundation-0/math0` (`apros` title & body, referencing the exact verified theorem scope and `verify.py` SHA-256).
6. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_tate_twist_pr_receipt.txt` with Live PR URL, Branch & Commit SHA, `N1–N8` status, `3× -I` check status + `verify.py` SHA-256, and `audit-check` status.
