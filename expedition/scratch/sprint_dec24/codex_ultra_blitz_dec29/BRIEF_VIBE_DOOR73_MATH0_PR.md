# PR Shipper Brief — Exact Extremal Cosine Polynomials, Landau Constant Enclosure (34.488120 <= W_* < 34.488145977), Asymptotic Zeta Zero-Free Region (48.158308), Beurling-Selberg Majorants & ExplicitZetaPolynomials.lean -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified analytic number theory, Fejér–Riesz sum-of-squares polynomial optimization, and Lean 4 formal-verification package to `Foundation-0/math0` via a clean Pull Request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door73_explicit_zeta_lfunc_polys`
- Key reports: `DOOR73_EXPLICIT_ZETA_LFUNC_REPORT.md` (`13 KiB`), `CERTIFICATES.md`, `ANALYTIC.md`, `MAJORANTS.md`, `PRIMES.md`
- Lean 4.37.1 source: `ExplicitZetaPolynomials.lean` (`21 KiB`, pure-`Init` — already compiled with Lean 4.37.1 `-DwarningAsError=true`)
- Verifiers & scripts: `verify_zeta_polys_exact.py`, `run_r4_all.py`, `R4.txt`, `SHA256SUMS`, `results/`, plus clean source scripts (`analytic.py`, `build_polys.py`, `dual_search.py`, `exchange.cpp`, `explore.py`, `factor.py`, `majorants.py`, `prime_sieve.cpp` — inspect and include clean source files only!)

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door73/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door73` completely after verifying the live PR.
2. **NO `.log`, `.zip`, `.pdf`, or compiled binaries in git:** Exclude `astra_ultra_door73.log`, any compiled C++ binaries (e.g. `exchange`, `prime_sieve`, `*.o`, `*.so`), any `.zip`, or third-party PDFs. Keep ONLY clean source files, JSON/text certificates, Lean source, and markdown reports.
3. **Inspect `Foundation-0/math0` layout first:** Clone `https://github.com/Foundation-0/math0.git`, inspect recent `studies/` PRs (`gh pr list --repo Foundation-0/math0 --limit 10`, matching `#467`–`#471`), and place this study cleanly under a non-colliding path: `studies/explicit-zeta-fejer-riesz-polynomials/` with `README.md`, `REPORT.md`, `CERTIFICATES.md`, `ANALYTIC.md`, `MAJORANTS.md`, `PRIMES.md`, `results/`, Python/C++ sources, `R4.txt`, `SHA256SUMS`, and `lean/` containing `ExplicitZetaPolynomials.lean`, `lean-toolchain` (`leanprover/lean4:v4.37.1`), and pure-`Init` `lakefile.toml`.
4. **Compile & Kernel-Check `ExplicitZetaPolynomials.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap `lake build` + `"$HOME/.local/bin/leanchecker" --fresh ExplicitZetaPolynomials` in:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Audit `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`; delete `.lake/` and `lake-manifest.json` before committing.
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` inside the staged study directory and confirm `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical output and `0` bare `assert`s.
   - Regenerate `SHA256SUMS` covering every tracked file in the study directory (except `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), host paths (`[REDACTED_SECRET:unix_home_path]`), and model/vendor/CLI names across ALL staged files (rename `DOOR73_EXPLICIT_ZETA_LFUNC_REPORT.md` -> `REPORT.md` and update any internal references!).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, PR title, and PR body and confirm `0` failures (zero em dashes, zero `@`-mentions).
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push branch `feat/explicit-zeta-fejer-riesz-polynomials` and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door73`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door73_explicit_zeta_lfunc_polys/MATH0_DOOR73_PR_RECEIPT.md` containing: live PR URL, branch, commit SHA, `ExplicitZetaPolynomials.lean` `lake build` + `leanchecker --fresh` status & theorem count, `3x R4` SHA-256 + mutation count, `apros --dupes --strict` status, and confirmation that `$HOME/.cache/pr_stage/math0-door73` was deleted.
