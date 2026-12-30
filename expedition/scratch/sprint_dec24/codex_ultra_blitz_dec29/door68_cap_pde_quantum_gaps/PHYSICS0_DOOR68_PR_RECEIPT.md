# Physics0 PR Receipt — CAP PDE & Quantum Gaps Study

## Live PR

- URL: https://github.com/Foundation-0/physics0/pull/27
- Repository: `Foundation-0/physics0`
- Base: `main` (at `a83b24953312f65c6359ff72f0113ddac48e6427`, fresh `origin/main`)
- Branch: `feat/cap-pde-enclosures-quantum-many-body-bounds`
- Commit SHA (headRefOid, verified live via `gh pr view`): `291ebcf6933bac94e0987d39e8f29d374af33d22`
- State: OPEN
- Title: "Add cap-pde-quantum-gaps study: exact PDE enclosures and quantum energy and gap certificates"
- Files changed: 83 (all under `studies/cap-pde-quantum-gaps/`), 35,540 insertions
- Live PR body verified byte-identical to the staged `PR_BODY.md` (modulo a trailing newline GitHub appends); live body re-checked with the apros gate: PASS, 0 failures, 0 warnings; automated-posting disclosure line present exactly once.

## Files changed

83 files under `studies/cap-pde-quantum-gaps/`: `README.md`, `REPORT.md`, `R4.txt`, `SHA256SUMS`, 12 Python files (`energy.py`, `gap.py`, `gen_1d.py`, `gen_gap.py`, `gen_ns.py`, `kolmogorov.py`, `pde_1d.py`, `replay.py`, `run_r4.py`, `sh_matched.py`, `verify_cap_pde_exact.py`, `verify_quantum_bounds_exact.py`), 63 JSON certificates (`certificates/pde/` 18, `certificates/quantum/` 45), `results/summary.csv`, and `lean/` (`RadiiPolynomial.lean`, `lakefile.toml`, `lean-toolchain`).

## Lean 4.37.1 receipt (from `build_attempts.log`, previous run; `.lean` files unmodified since)

- Toolchain: `leanprover/lean4:v4.37.1`
- `lake build`: "Build completed successfully (5 jobs)", `LAKE_BUILD_RC=0` (RadiiPolynomial built in 332ms)
- `leanchecker --fresh RadiiPolynomial`: `LEANCHECKER_RC=0`
- Source audit: `count_sorry=0`, `count_admit=0`, `count_axiom=0`, `count_native_decide=0`, `count_unsafe=0`, `theorem_count=12`
- `lean/RadiiPolynomial.lean` SHA-256: `141975823a3459a3c5474017834b193709594b80749603152a8d6b793b2f5678`
- Per instructions, `lake build` and `leanchecker` were NOT re-run (no `.lean` files modified).

## 3-mode R4 receipt (re-run this session, `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`)

- Generation run `python3 -I -B run_r4.py`: RC=0; check run `python3 -I -B run_r4.py --check`: RC=0, fresh output byte-identical to saved `R4.txt` (diff empty).
- AST audit: 12 Python files, zero bare asserts, zero float literals or constructors.
- Byte-identical stdout across all three profiles (`-I -B`, `-I -O -B`, `-I -B -W error`) per verifier:
  - `verify_cap_pde_exact.py --mutations` (all 3 profiles): stdout sha256 `a3f73805bdf3ace9dd831f9df69ac4c3101c42cb39f1db55f2d45cac18ba252d` (2,606 KS/SH/Lorenz + 99 matched SH + 8,049 NS mutations rejected; 148 exact quantities)
  - `verify_quantum_bounds_exact.py --mutations` (all 3 profiles): stdout sha256 `3376278bcddb7bd0cb53e593b1df20d3b7f131b19d0b5083dc88f5fed7e9baa1` (29,066 energy + 2,242 gap mutations rejected; 66 exact quantities)
  - Total mutations rejected: 42,062
- `results/summary.csv` sha256: `9dbe3dfb47df1e3b2594aa095e07860abd6036171f5214682d6fabb7a4a0f56f`
- `R4.txt` sha256: `3176c89f3b74bffb29799ed9b7624f299b75242519b343cc38684cc96e5d61cb`
- `SHA256SUMS` (82 entries) generated this session; `sha256sum -c SHA256SUMS`: all OK, RC=0. `SHA256SUMS` sha256: `4015bf8d914000c6e80ee47bd341524c2b234f75d044e0c154c7b22fd0d8e251`

## apros gate receipt

`python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`:

- `studies/cap-pde-quantum-gaps/README.md`: PASS, 0 failures, 0 warnings
- `PR_BODY.md` (staged): PASS, 0 failures, 0 warnings (placeholder `FILECOUNT`/`FILESIZE` line replaced with "83 files, 2.9 MiB total"; over-long paragraph split)
- Live PR body (fetched via `gh pr view`): PASS, 0 failures, 0 warnings
- `REPORT.md` (ships in PR, checked as safety): 0 failures, 29 paragraph-length warnings only (dense technical report; no failures)
- Manual sweeps: zero em dashes (U+2014), zero `@`-mentions, zero internal IDs (`Door 68`/`META-*`/`LPI-*`/`SOP-*`), zero `/home/<user>` paths, zero model/vendor/CLI names in README.md, PR_BODY.md and REPORT.md
- PR body ends with the disclosure line: "> Automated posting by agentic team with human oversight."

## Cleanup confirmation

- Deleted from the staged study before commit: `lean/.lake/`, `lean/lake-manifest.json`, `lean/AxiomAudit.lean` (internal audit artifact, unreferenced by README), all `__pycache__`, `*.pyc`, `*.log` inside the study.
- `git status` before commit showed ONLY `studies/cap-pde-quantum-gaps/` files (83 untracked files, all under that directory).
- Staging cache `$HOME/.cache/pr_stage/physics0-door68/` deleted completely after the live PR was verified (URL, headRefOid, body, file count all confirmed via `gh pr view`).
