# PR Shipper Brief — Wave 2 Spherical t-Designs (51 Strict N1 Reductions on S^2/S^3/S^4), 5 Exact Algebraic SIC-POVMs & SphericalDesignsCert.lean -> Foundation-0/quotient-lp-bounds

You are a meticulous, zero-slop release engineer shipping a verified harmonic-analysis, spherical-design, and formal-verification package to `Foundation-0/quotient-lp-bounds` via a clean Pull Request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door70_spherical_tdesigns_wave2`
- Key report: `DOOR70_SPHERICAL_TDESIGNS_WAVE2_REPORT.md` (`13 KiB`) + `S2.md`, `HIGHER.md`, `SIC.md`, `lean_index.md`
- Lean 4.37.1 source: `SphericalDesignsCert.lean` (`23 KiB`, pure-`Init`, `58` theorems — already compiled with Lean 4.37.1 `-DwarningAsError=true`)
- Verifiers & receipts: `verify_wave2_tdesigns_exact.py`, `verify_higher_spheres_sic_exact.py`, `verify_sic_exact.py`, `run_r4_all.py`, `R4.txt`, `SHA256SUMS`, `results/`, `sources/`, `search/`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/quotient-lp-door70/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/quotient-lp-door70` completely after verifying the live PR.
2. **NO `.log`, `.zip`, copyrighted third-party PDFs, or compiled binaries in git:** Exclude `astra_ultra_door70.log`, any `.zip`, `.pdf`, or compiled binaries in `search/` or `sources/`. Keep ONLY clean source code, JSON/CSV certificates, provenance CSVs, Lean source, and markdown reports.
3. **Inspect `Foundation-0/quotient-lp-bounds` layout first:** Clone `https://github.com/Foundation-0/quotient-lp-bounds.git`, inspect existing folder conventions (`studies/`, `lean/`, etc.) and open PRs (`gh pr list --repo Foundation-0/quotient-lp-bounds`) so your folder paths and Lean module name (`SphericalDesignsCert.lean`) do NOT collide with any existing file or open PR!
   - Place the verification suite, certificates (`results/`, `sources/` minus any PDFs/zips), `S2.md`, `HIGHER.md`, `SIC.md`, `lean_index.md`, `R4.txt`, and clean public `README.md` under an idiomatic non-colliding path (e.g., `studies/spherical-designs-high-strength/`).
   - Place `SphericalDesignsCert.lean` cleanly in `lean/` (with `lean-toolchain` `leanprover/lean4:v4.37.1` and standalone pure-`Init` `lakefile.toml`, or in the repo's Lean workspace if present without colliding with other PRs).
4. **Compile & Kernel-Check `SphericalDesignsCert.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap `lake build` + `"$HOME/.local/bin/leanchecker" --fresh SphericalDesignsCert` in:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Audit `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`. Confirm `lake build` + `leanchecker --fresh` both exit `RC=0` cleanly.
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` inside the staged study directory (or verify `-I -B`, `-I -O -B`, `-I -B -W error` produce byte-identical output and reject all `397` mutations with `0` failures).
   - Check `verify_wave2_tdesigns_exact.py` and `README.md` for any internal IDs (`wave2` is fine if framed neutrally or rename cleanly to `verify_spherical_designs_exact.py` updating `run_r4_all.py` and docs if helpful; critically scrub any `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, host paths `[REDACTED_SECRET:unix_home_path]`, or model/CLI names!).
   - Regenerate `SHA256SUMS` for the staged study files and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, PR title, and PR body and confirm `0` failures (zero em dashes, zero `@`-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names).
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/spherical-designs-high-strength`) and open the PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/quotient-lp-door70`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door70_spherical_tdesigns_wave2/QUOTIENT_LP_DOOR70_PR_RECEIPT.md` containing: live PR URL, branch, commit SHA, Lean 4.37.1 `lake build` + `leanchecker --fresh` status + theorem count (`58`), `3x R4` SHA-256 + `397` mutations rejected, `apros --dupes --strict` status, and confirmation that `$HOME/.cache/pr_stage/quotient-lp-door70` was deleted.
