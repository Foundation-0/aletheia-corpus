# PR Shipper Brief — Zero-Float Computer-Assisted PDE Enclosures & Quantum Many-Body Energy/Gap Certificates -> Foundation-0/physics0

You are a meticulous, zero-slop release engineer shipping a verified mathematical-physics & exact-certificate package to `Foundation-0/physics0` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door68_cap_pde_quantum_gaps`
- Key report: `DOOR68_CAP_PDE_QUANTUM_GAPS_REPORT.md` (`33 KiB`)
- Lean 4.37.1 source: `RadiiPolynomial.lean` (`8.1 KiB`, pure-`Init`)
- Verifiers & scripts: `run_r4.py`, `verify_cap_pde_exact.py`, `verify_quantum_bounds_exact.py`, `pde_1d.py`, `sh_matched.py`, `kolmogorov.py`, `energy.py`, `gap.py`, `replay.py`, `gen_1d.py`, `gen_gap.py`, `gen_ns.py`
- Certificates & receipts: `certificates/`, `results/`, `R4.txt`, `SHA256SUMS`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/physics0-door68/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/physics0-door68` completely after verifying the live PR!
2. **NO `.log` or `.zip` files in git:** Exclude `astra_ultra_door68.log` completely! Inspect sizes of `certificates/` and `results/` to confirm everything is compact clean JSON/CSV/text; regenerate a clean `SHA256SUMS` covering all tracked files in the new study directory.
3. **Inspect `Foundation-0/physics0` layout first:** Clone `https://github.com/Foundation-0/physics0.git`, inspect existing studies / PR #26 and whether `physics0` has a Lean project (`lakefile.toml` / `lakefile.lean`). Place:
   - The verification suite, certificates, results, and clean public `README.md` under an idiomatic path matching `Foundation-0/physics0` (e.g., `studies/cap-pde-quantum-gaps/` or matching existing folder convention).
   - `RadiiPolynomial.lean` either in the repo's Lean package OR in a clean self-contained `lean/` subfolder inside the study directory (with minimal `lean-toolchain` `leanprover/lean4:v4.37.1` and pure-`Init` `lakefile.toml` if `physics0` has no top-level Lake project).
4. **Compile & Kernel-Check `RadiiPolynomial.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap the Lean build + `leanchecker --fresh` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Run `lake build` AND `"$HOME/.local/bin/leanchecker" --fresh <ModuleName>` (`RC=0`), auditing `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`.
   - Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement. If compilation passes `RC=0`, update the Lean status in `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count).
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4.py --check` (and confirm `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical receipts and `0` bare `assert`s; note if `run_r4.py --check` already runs all 3 profiles, confirm all 3 modes pass cleanly!).
   - Verify `sha256sum -c SHA256SUMS` passes `RC=0` inside the staged directory.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (IMPORTANT: replace `# Door 68 · Exact enclosures and quantum bounds` and any `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/cap-pde-enclosures-quantum-many-body-bounds`) and open the PR on `Foundation-0/physics0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/physics0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/physics0-door68`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door68_cap_pde_quantum_gaps/PHYSICS0_DOOR68_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
