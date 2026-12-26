Verify, complete packaging, and ship the `SpinControl-WY` (Quantum Computing, Clinical MRI/NMR, and NV-Center Magnetometry zero-CFL exact $\mathrm{SL}(2,\mathbb{C})$ Householder-WY pulse compiler) artifact built in `$HOME/Projects/expedition/scratch/sprint_dec24/opus13_spincontrol_wy` to a public GitHub PR.

### Hard Constraints
1. **ZERO GPU** (`NVRM 0x62` host halt — set `CUDA_VISIBLE_DEVICES=""`). CPU-only verification!
2. **Verify everything from primary artifacts (`3x -I`):**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/opus13_spincontrol_wy` (code, `_kernels.c`, `tests/verify_all.py`, `benchmarks/*.py`, `results/*.json`, `pyproject.toml`, `LICENSE`).
   - Run `tests/verify_all.py` (and compile/verify `_kernels.c` if needed) cleanly in all 3 R4 parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.` if needed). Fix any real bug or incomplete benchmark if found — do NOT invent numbers or paper over failures! Check every file in `results/*.json` for completeness and consistency against `benchmarks/run_all.py`; run any missing benchmark step cleanly if a JSON was cut short before exit.
   - Generate `SHA256SUMS` over all tracked source/test/benchmark/result files and verify `sha256sum -c SHA256SUMS` passes cleanly.
3. **External Writing Gate (`apros` / `SOP-24`):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/clean-writing.md` before writing `README.md` or PR prose.
   - Write a crisp, jargon-light, first-principles `README.md` grounded strictly in measured benchmark JSONs and verified exact-arithmetic tests, with an honest limitations / scope section (Law 4) and clear build/run commands.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes README.md` (and on the PR body markdown) and require `exit 0` (`0` errors, `0` warnings).
   - **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** model/CLI/vendor names, **ZERO** em dashes, **ZERO** secrets, **ZERO** `__pycache__`/`.so` build artifacts committed (source `_kernels.c` + build script/instructions only).
   - Include the mandatory closing disclosure footnote in the PR description:
     `> Automated posting by agentic team with human oversight.`
4. **Target Repo Selection (`SOP-14`):**
   - Run `gh repo list aska-physical --limit 30` and `python3 -I -B "$HOME/Projects/expedition/scripts/repo_rate_limit_guard.py" --status` (if present).
   - Prefer a **folder-first PR** into the best-matching existing public `aska-physical` repository (e.g., `aska-physical/aska` or an existing quantum/physics control repo if one fits naturally); only create a new public repo `aska-physical/spincontrol-wy` (with branch-protected PR from a feature branch, checking `code-scanning/default-setup` per `SOP-14`) if `aska-physical` follows 1-repo-per-engine AND `repo_rate_limit_guard.py` confirms headroom (`<10` repos/UTC-day).
   - Push branch, open PR cleanly, verify clean `git status` and CI check status (`gh pr checks`), and clean up any temporary build artifacts.
5. **Receipt (`<=35L`):**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS13_SPINCONTROL_WY_RECEIPT.md` (`<=35L`) with: target repo + PR URL + head SHA, `3x -I` test counts, exact measured benchmark highlights (gates, MRI, NV sensing, C-kernel timing speedup), `SHA256SUMS` count & status, `verify_apros_gate.py --dupes` exit status, and any honest caveats/limitations.
