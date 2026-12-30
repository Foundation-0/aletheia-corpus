# PR Shipper Brief — 20 Verified N1 Fast Matrix Multiplication & Oblique Tensor Improvements + FastMatMulCert.lean -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified fast matrix multiplication, addition-circuit, sparse-tensor decomposition, and Lean 4 formal-verification package to `Foundation-0/math0` via a clean Pull Request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door72_fmm_oblique_records`
- Key report: `DOOR72_FMM_OBLIQUE_RECORDS_REPORT.md` (`16 KiB`), `REPRODUCE.md` (if present), `R4.txt`, `SHA256SUMS`
- Lean 4.37.1 source: `FastMatMulCert.lean` (`22 KiB`, pure-`Init` — already compiled with Lean 4.37.1 `-DwarningAsError=true`)
- Verifiers, scripts & results: inspect the full directory (`results/`, `sources/`, `cse_search/` source files only, Python scripts, `check_release.sh`, `replay.py`).

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door72/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door72` completely after verifying the live PR.
2. **NO `.log`, `.zip`, `.pdf`, or compiled binaries in git:** Exclude `astra_ultra_door72.log`, any compiled C/C++ executables or object files inside `cse_search/` or elsewhere (`*.o`, `*.so`, ELF binaries), `.zip`, or third-party PDFs. Keep ONLY clean source code, JSON/text scheme certificates, Lean source, and markdown reports.
3. **Inspect `Foundation-0/math0` layout first:** Clone `https://github.com/Foundation-0/math0.git`, inspect recent `studies/` PRs (`gh pr list --repo Foundation-0/math0 --limit 10`, matching `#467`–`#471`), and place this study cleanly under `studies/fast-matrix-multiplication-sparsity-circuits/` with `README.md`, `REPORT.md`, `REPRODUCE.md`, `results/`, `sources/` (excluding any raw PDFs/zips), clean Python/C++ sources, `R4.txt`, `SHA256SUMS`, and `lean/` containing `FastMatMulCert.lean`, `lean-toolchain` (`leanprover/lean4:v4.37.1`), and pure-`Init` `lakefile.toml`.
4. **Compile & Kernel-Check `FastMatMulCert.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap `lake build` + `"$HOME/.local/bin/leanchecker" --fresh FastMatMulCert` in:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Audit `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`; delete `.lake/` and `lake-manifest.json` before committing.
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run the offline verification suite (`replay.py` / `check_release.sh` — inspect first to ensure it runs cleanly inside the staged path without external network calls!) across `-I -B`, `-I -O -B`, `-I -B -W error`, confirming byte-identical outputs across all 3 modes (`196` schemes, `4,303,356` exact coefficient checks, `2,619,812` mutations rejected per mode, `0` bare `assert`s).
   - Regenerate `SHA256SUMS` covering all tracked files in the study directory (except `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), host paths (`[REDACTED_SECRET:unix_home_path]`), and model/vendor/CLI names across ALL staged files (rename `DOOR72_FMM_OBLIQUE_RECORDS_REPORT.md` -> `REPORT.md` and update any links!).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, PR title, and PR body and confirm `0` failures (zero em dashes, zero `@`-mentions).
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push branch `feat/fast-matrix-multiplication-sparsity-circuits` and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door72`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door72_fmm_oblique_records/MATH0_DOOR72_PR_RECEIPT.md` containing: live PR URL, branch, commit SHA, `FastMatMulCert.lean` `lake build` + `leanchecker --fresh` status & theorem count, `3x R4` SHA-256 + mutation count, `apros --dupes --strict` status, and confirmation that `$HOME/.cache/pr_stage/math0-door72` was deleted.
