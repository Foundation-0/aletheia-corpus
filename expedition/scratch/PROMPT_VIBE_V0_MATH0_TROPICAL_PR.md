You are executing a V0 1-pass deterministic PR package & ship to `Foundation-0/math0` (branch-protected org repo; PR is reviewed before merge).

TASK:
1. Create a fresh clean clone/worktree of `Foundation-0/math0` at `/var/tmp/math0_tropical_duality_pr` on branch `feat/tropical-valuation-karp-duality` (from up-to-date `main`).
2. Add directory `projects/tropical-valuation-duality/` containing:
   - `TropicalValuationCone.lean` — copied VERBATIM from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean/TropicalValuationCone.lean`
   - `KarpBellmanFordDual.lean` — copied VERBATIM from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_lean/KarpBellmanFordDual.lean`
   - `lean-toolchain` — `leanprover/lean4:v4.36.0`
   - `lakefile.toml` — Pure-Init Lean 4.36.0 Lake package with both `[[lean_lib]] name = "TropicalValuationCone"` and `[[lean_lib]] name = "KarpBellmanFordDual"` (no Mathlib dependency)
   - `verify_faulhaber_walls.py` — copied VERBATIM from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/verify_faulhaber_walls.py`
   - `U_E6_P11_CERT.json` — copied VERBATIM from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/U_E6_P11_CERT.json` (rename cleanly to `faulhaber_walls_cert.json` and update any internal reference ONLY if needed — actually check first if `verify_faulhaber_walls.py` writes a hardcoded filename; keep `verify_faulhaber_walls.py` 100% clean of internal IDs/host paths! Check with `aletheia audit-check --safety-scan`.)
   - `README.md` — concise, dense, technically direct README authored in Ahraz Arifuddin's voice (British/clean mathematical prose, zero marketing filler, zero stock intros, zero internal project IDs like `U-E6`/`LPI-`/`SOP-`/`Track`/`AUDIT-`/`EXP-`, zero AI/vendor/model/CLI names, zero `/home/` paths). Cite exact theorem counts (104 theorems in `TropicalValuationCone.lean` + 21 theorems in `KarpBellmanFordDual.lean`, all `[]` axioms under Lean `v4.36.0` pure `Init` + `leanchecker --fresh RC=0`) and the exact-Q Faulhaber wall staircase ($K = p - 1$ for $p \in \{5, 7, 11, 13\}$, plus the $p^2$ breakdown at $p = 5, K = 23, d = 25$ giving order $19$ and valuation $292$ vs floor $293$, plus genus-1 CM $s \in \{3, 4, 6\}$ confirmation). Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_lean/FINDINGS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/FINDINGS.md` for exact figures.
3. Also check whether `verify_faulhaber_walls.py` or `faulhaber_walls_cert.json` contains any internal IDs (`U-E6`, `LPI-`, `SOP-`, `Track`, `/home/`) — if so, strip ONLY internal labels/paths in the PR copy without changing any math/logic/numbers, and re-run `3× -I` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) verifying deterministic pass & 0 bare asserts!
4. Verification gates (ALL MANDATORY):
   - In `projects/tropical-valuation-duality/`:
     `flock /tmp/lean_build.lock lake build` (RC=0)
     `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh TropicalValuationCone` (RC=0)
     `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh KarpBellmanFordDual` (RC=0)
   - Verify `3× -I` deterministic execution on `verify_faulhaber_walls.py` (RC=0, identical stdout/cert).
   - Remove `.lake` and any `__pycache__` before `git add` (add `.lake/` to `.gitignore` inside `projects/tropical-valuation-duality/` if not already ignored by repo root).
   - Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan <file>` on EVERY staged file (PASS on all).
   - Check `git status` & `git diff --stat` (no `.lake`, no bytecode, no stray files, no secrets, no host paths).
5. Commit with a clean descriptive message, push to `origin feat/tropical-valuation-karp-duality` (never force-push), and open PR via `gh pr create --repo Foundation-0/math0` with concise technical summary (zero internal IDs, zero AI/vendor mentions).
6. Write a <=10-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_math0_tropical_pr_receipt.txt` with live PR URL, commit SHA, Lean theorem counts, leanchecker RC, 3× -I status, and audit-check status.
