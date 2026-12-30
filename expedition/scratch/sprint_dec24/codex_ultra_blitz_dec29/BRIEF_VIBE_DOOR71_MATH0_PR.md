# PR Shipper Brief — Exact Circuit-Level Fault Distances, Minimum-Depth Schedules, Bilayer Planar Embeddings, BP+OSD Benchmarks & Compiled FaultTolerantCircuit.lean for 15 CSS qLDPC Codes vs IBM Gross -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified quantum-fault-tolerance & formal-verification package to `Foundation-0/math0` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door71_fault_tolerant_qldpc_circuits`
- Key report: `DOOR71_FAULT_TOLERANT_QLDPC_REPORT.md` (`11 KiB`)
- Lean 4.37.1 source: `FaultTolerantCircuit.lean` (`25 KiB`, pure-`Init`, ALREADY compiled cleanly in source dir — re-verify under `--pool lean` + `leanchecker --fresh` in the staged repo!)
- Proof docs & verifiers: `BENCHMARK.md`, `BENCHMARK_RESULTS.md`, `DEPTH.md`, `OBSTRUCTION.md`, `OBSTRUCTION132.md`, `PLANAR.md`, `PROOF.md`, `REPLAY.md`, `R4.txt`, `SHA256SUMS`, Python/C++ sources, `results/` (including `results/benchmarks/curves.svg`, `results/distances/`, `results/planar/`, `results/codes/`, etc.)

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door71/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door71` completely after verifying the live PR!
2. **NO `.log`, `.zip`, or compiled ELF binaries in git:** Exclude `astra_ultra_door71.log`, any compiled executables/binaries (e.g., compiled `benchmark`, `planar_route`, `planar_search`, `*.o`, `__pycache__`, `.pyc`)! Commit only clean source files (`.py`, `.cpp`, `.md`, `.json`, `.csv`, `.svg`, `.lean`, `R4.txt`, `SHA256SUMS`) and regenerate a clean `SHA256SUMS` covering every tracked file in the staged study directory.
3. **Inspect `Foundation-0/math0` layout first:** Clone `https://github.com/Foundation-0/math0.git`, match PRs `#467/#468/#469` (`studies/<slug>/`), and place the package under `studies/fault-tolerant-qldpc-circuit-distance/` (with `FaultTolerantCircuit.lean` in `lean/` with `lean-toolchain` `leanprover/lean4:v4.37.1` and standalone `lakefile.toml`).
4. **Compile & Kernel-Check `FaultTolerantCircuit.lean` under `--pool lean`:**
   - Check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap `lake build` + `"$HOME/.local/bin/leanchecker" --fresh FaultTolerantCircuit` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Audit `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, exact theorem count, zero warnings! Delete `.lake/` and `lake-manifest.json` before committing.
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Follow `REPLAY.md` / `run_r4_all.py` (or `verify_ft_qldpc_exact.py`) under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` across `-I -B`, `-I -O -B`, `-I -B -W error`, confirming byte-identical outputs, `144` mutations rejected per mode, and `0` bare `assert`s. Clean any temporary binaries created during replay before committing!
   - Regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (`Door 71`, `Door 57`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, `BENCHMARK.md`, `BENCHMARK_RESULTS.md`, `PROOF.md`, `OBSTRUCTION.md`, `OBSTRUCTION132.md`, `PLANAR.md`, `DEPTH.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/fault-tolerant-qldpc-circuit-distance`) and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door71`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door71_fault_tolerant_qldpc_circuits/MATH0_DOOR71_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
