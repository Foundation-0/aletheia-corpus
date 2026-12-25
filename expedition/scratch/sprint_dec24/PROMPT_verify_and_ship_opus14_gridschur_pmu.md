Verify, complete packaging, and ship the `GridSchur-PMU` (Electrical Power Grid real-time $N-k$ cascading blackout screener, correlated-nuisance $D_s$-optimal PMU placement, and stealth FDI cyber-attack detector across IEEE 14/30/57/118 and 500-bus grids) artifact built in `$HOME/Projects/expedition/scratch/sprint_dec24/opus14_gridschur_pmu` to a public GitHub PR.

### Hard Constraints
1. **ZERO GPU** (`NVRM 0x62` host halt — set `CUDA_VISIBLE_DEVICES=""`). CPU-only verification!
2. **Verify everything from primary artifacts (`3x -I`):**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/opus14_gridschur_pmu` (code, `_kernels.c`, `tests/exact.py`, `tests/verify_all.py`, `benchmarks/*.py`, `results/*.json`, `NOTICE.md`).
   - Run `tests/exact.py` and `tests/verify_all.py` cleanly in all 3 R4 parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.` if needed). Fix any real bug or incomplete benchmark if found — do NOT invent numbers or paper over failures!
   - Inspect all `results/*.json` vs `benchmarks/run_benchmarks.py` and `benchmarks/report.py`; finish any missing benchmark JSON (e.g., if `throughput_500.json` or report summary was cut short before exit) cleanly on CPU.
   - Add `LICENSE` (Apache-2.0 or MIT matching org convention) and `pyproject.toml` if missing, generate `SHA256SUMS` over all tracked files, and verify `sha256sum -c SHA256SUMS`.
3. **External Writing Gate (`apros` / `SOP-24`):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/clean-writing.md` before writing `README.md` or PR prose.
   - Write a crisp, jargon-light, first-principles `README.md` grounded strictly in measured benchmark JSONs and exact-arithmetic tests, with an honest scope/limitations section (e.g., DC power-flow / linearized Woodbury-Schur assumptions vs full AC nonlinear load flow, synthetic 500-bus topology caveats) and clear build/run instructions.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes README.md` (and on the PR body markdown) and require `exit 0` (`0` errors, `0` warnings).
   - **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** model/CLI/vendor names, **ZERO** em dashes, **ZERO** secrets, **ZERO** `__pycache__`/compiled `.so` binaries committed (source `_kernels.c` + build instructions only).
   - Include the mandatory closing disclosure footnote in the PR description:
     `> Automated posting by agentic team with human oversight.`
4. **Target Repo Selection (`SOP-14`):**
   - Run `gh repo list aska-physical --limit 30` and `python3 -I -B "$HOME/Projects/expedition/scripts/repo_rate_limit_guard.py" --status` (if present).
   - Prefer a **folder-first PR** into the best-matching existing public `aska-physical` repository (e.g., `aska-physical/aska` or an existing grid/energy/physics repo if one fits naturally); only create a new public repo `aska-physical/gridschur-pmu` (with PR from a feature branch, checking `code-scanning/default-setup` per `SOP-14`) if `aska-physical` follows 1-repo-per-engine AND `repo_rate_limit_guard.py` confirms headroom (`<10` repos/UTC-day).
   - Push branch, open PR cleanly, verify clean `git status` and `gh pr checks`.
5. **Receipt (`<=35L`):**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS14_GRIDSCHUR_PMU_RECEIPT.md` (`<=35L`) with: target repo + PR URL + head SHA, `3x -I` test counts, exact measured benchmark highlights (IEEE 14/30/57/118 & 500-bus accuracy, $N-2$/$N-3$ recall, throughput speedup, $D_s$-optimal PMU gain & FDI detection), `SHA256SUMS` status, `verify_apros_gate.py --dupes` exit status, and honest limitations.
