# Ship Verified `OrbitSchur-Flight` Package to `aska-physical/works` PR (CPU-Only Off-Gemini Shipper)

Constraints (HARD):
- STRICTLY CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU, ZERO Lean builds.
- Target repository: `aska-physical/works`, path `projects/orbitschur-flight/`, branch `feat/orbitschur-flight` targeting `main`.
- Source package: `$HOME/Projects/expedition/scratch/sprint_dec24/opus17_orbitschur_flight/` (already built & verified at 29,228/29,228 checks `3x -I`, 24/24 `SHA256SUMS`).

Steps:
1. Create a fresh isolated clone of `https://github.com/aska-physical/works.git` inside your CWD (`origin/main` base; NEVER edit existing clones under `$HOME/Projects/`). Check `gh pr list --repo aska-physical/works --state all --head feat/orbitschur-flight` for duplicates before pushing.
2. Copy clean package files from `$HOME/Projects/expedition/scratch/sprint_dec24/opus17_orbitschur_flight/` into `projects/orbitschur-flight/` (EXCLUDE `.so` compiled binaries if built in-place, `__pycache__/`, `.pytest_cache/`, `build/`, `dist/`, `*.egg-info/`; KEEP C99 source `csrc/wy_attitude.c`, Python package, benchmarks, `tests/verify_all.py`, deterministic `results/*.json`, `pyproject.toml`, `LICENSE` Apache-2.0, `README.md`, `SHA256SUMS`).
3. Re-verify inside `projects/orbitschur-flight/` (CPU-only `CUDA_VISIBLE_DEVICES=""`):
   - Compile C99 library cleanly into a temporary build dir or verify test suite builds & cleans up any binary so git tree stays source-only (no untracked `.so` committed!).
   - Run `tests/verify_all.py --sums` in ALL THREE isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm 100% pass (29,228/29,228 checks), ZERO bare `assert`s, byte-identical JSON outputs matching `results/`.
   - Build sdist + wheel into a temp dir, install into temp venv or smoke-test the wheel cleanly, then remove temp artifacts.
   - Regenerate & verify `sha256sum -c --strict SHA256SUMS` covering all shipped source/result/doc files inside `projects/orbitschur-flight/`.
4. `apros` Mandatory External Writing Gate:
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/source-examples.md`.
   - Polish `README.md`, commit message, PR title, and PR body to pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --check-code <file>` (and `--dupes` on PR body) with **exit 0, 0 errors, 0 warnings**:
     - Preserve the explicit scope disclaimer (mathematical research prototype on synthetic orbital/attitude scenarios only; NOT flight-certified avionics or operational space-traffic software).
     - Keep all honest limitations verbatim (e.g., small decision gains in moderate scenario, drag-dominated added after first runs).
     - ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`/`EXP-*`/`SOP-*`/`LPI-*`), ZERO model/vendor/CLI names, ZERO em dashes, British spelling where natural, closing footnote `> Automated posting by agentic team with human oversight.`.
5. Commit cleanly on `feat/orbitschur-flight` (ZERO `.so`, ZERO `__pycache__`, `WEIGHTS=0`), push to `origin`, open PR on `aska-physical/works` targeting `main`, verify live PR readback passes `verify_apros_gate.py --dupes` (`exit 0`), confirm remote head SHA matches local commit SHA, and wait up to 120s for GitHub CI checks.
6. Write concise receipt (`<=30L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS17_ORBITSCHUR_FLIGHT_PR_RECEIPT.md` with PR URL, head SHA, CI status, `SHA256SUMS` count & SHA, `3x -I` check count, `apros` pre & post readback exit codes, and key measured highlights.
