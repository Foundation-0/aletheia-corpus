Verify, finish remaining benchmarks/packaging, and ship `OptiFab-D4-Wave` (Silicon Photonics and Medical Ultrasound unique `4:1` $D_4$ 9-point isotropic wave-equation & adjoint inverse-design engine) built in `$HOME/Projects/expedition/scratch/sprint_dec24/opus15_optifab_d4_wave` to a public GitHub PR.

### Hard Constraints
1. **ZERO GPU** (`NVRM 0x62` host halt — set `CUDA_VISIBLE_DEVICES=""`). CPU-only verification!
2. **Verify everything from primary artifacts (`3x -I`):**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/opus15_optifab_d4_wave` (`optifab_d4_wave/*.py`, `_kernel.c`, `tests/verify_all.py`, `benchmarks/*.py`, `results/*.json`, `run_all.sh`, `README.md`, `pyproject.toml`).
   - Run `tests/verify_all.py` cleanly in all 3 R4 parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.` if needed). Fix any real bug found — never invent numbers or paper over failures!
   - Run any missing benchmark (especially `benchmarks/bench2_photonics.py` and `benchmarks/make_tables.py` if their JSONs/tables were cut short before exit) and reconcile `README.md` strictly with the freshly measured JSON results.
   - Add `LICENSE` if missing, generate `SHA256SUMS` over all tracked source/test/benchmark/result files, and verify `sha256sum -c SHA256SUMS`.
3. **External Writing Gate (`apros` / `SOP-24`):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/clean-writing.md`.
   - Polish `README.md` (jargon-light, first-principles, grounded strictly in measured benchmark JSONs and exact-arithmetic tests, with an honest limitations/scope section noting 2D scalar Helmholtz/wave assumptions, PML/dispersion bounds, and simulation-only medical ultrasound disclaimers).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes README.md` (and on the PR body markdown) and require `exit 0` (`0` errors, `0` warnings).
   - **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** model/CLI/vendor names, **ZERO** em dashes, **ZERO** secrets, **ZERO** `__pycache__`/compiled `.so` binaries committed (keep `_kernel.c` source + build instructions).
   - Include the mandatory closing disclosure footnote in the PR description:
     `> Automated posting by agentic team with human oversight.`
4. **Target Repo Selection (`SOP-14`):**
   - Run `gh repo list aska-physical --limit 30` and `python3 -I -B "$HOME/Projects/expedition/scripts/repo_rate_limit_guard.py" --status` (if present).
   - Prefer a **folder-first PR** into `aska-physical/optifab` (or the best-matching existing canonical `aska-physical` repo if named slightly differently); inspect existing repo structure and conventions before choosing folder path (`d4_wave/` or `optifab_d4_wave/`).
   - Push feature branch, open PR cleanly, verify clean `git status` and `gh pr checks`.
5. **Receipt (`<=35L`):**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS15_OPTIFAB_D4_WAVE_RECEIPT.md` (`<=35L`) with: target repo + PR URL + head SHA, `3x -I` test counts, exact measured benchmark highlights (dispersion anisotropy reduction, silicon photonics adjoint inverse design speedup/contrast, medical ultrasound focusing/speedup), `SHA256SUMS` status, `verify_apros_gate.py --dupes` exit status, and honest limitations.
