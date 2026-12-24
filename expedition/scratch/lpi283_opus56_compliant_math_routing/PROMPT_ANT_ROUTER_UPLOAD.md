# Task: Package & Upload `ant-router` (Opus 5.6 Compliant Capability-Boundary Router) to `ahrazzle/ant-router`

## Mandatory Writing Discipline (READ FIRST!)
Before writing `README.md` or any public documentation, READ these three files completely:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

Follow `apros` strictly on every public markdown file (`README.md`, `docs/ROUTING_MANUAL.md`): match Raz's direct, concise, conceptually dense voice; British spelling where natural; zero stock intros or hype; **ZERO em dashes (`U+2014`) or en dashes (`U+2013`)**; honest uncertainty and empirical scope (`n = 98` logged sessions).

## Source Material to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_opus56_compliant_math_routing/`:
- `check_opus56_route.py`
- `analyze_opus56_boundaries.py`
- `BOUNDARY_STATS_98.json`
- `OPUS56_COMPLIANT_MATH_ROUTING_MANUAL.md`
- `RECEIPT_LPI283_ROUTING.md`

**STRICT PRIVACY & HYGIENE GUARD (ZERO EXCEPTIONS):**
- Do NOT touch or include `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export*`, raw session transcripts, or any private repository/probe names!
- Strip ALL host-specific paths (`[REDACTED_SECRET:unix_home_path]`, `/home/<user>`), ALL internal project/tracking IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `#45xx`, `aletheia-research`, `expedition/scratch`), and ANY private repository references (`definition`, `[REDACTED_SECRET:private_org_ref]`, etc.) from EVERY file in `[REDACTED_SECRET:unix_home_path]/Projects/ant-router`!
- Keep ONLY clean anonymized aggregate numbers and general domain descriptions in `data/boundary_stats_98.json` and `docs/ROUTING_MANUAL.md`.

## Target Repository Setup & Upload
1. Inspect `ahrazzle/ant-router` using `gh repo view ahrazzle/ant-router --json name,isPrivate,isEmpty,defaultBranchRef,url` to confirm it is empty and check its URL.
2. Create clean local clone/repo at `[REDACTED_SECRET:unix_home_path]/Projects/ant-router` with remote `origin` set to `https://github.com/ahrazzle/ant-router.git` (or `gh repo clone ahrazzle/ant-router [REDACTED_SECRET:unix_home_path]/Projects/ant-router`).
3. Structure the repository cleanly and ergonomically:
   - `README.md` (crisp `apros`-polished overview: what `ant-router` does, the core compliance principle — honest pre-routing by empirical capability boundary with `--fail-on-fallback` and clean whole-task handoff to unrestricted peers with zero obfuscation/bypass — quickstart CLI examples, empirical `n = 98` summary table, architecture & tests)
   - `LICENSE` (MIT License, `Copyright (c) 2026 Ahraz`)
   - `pyproject.toml` (lightweight zero-dependency Python 3.10+ package metadata exposing `ant-router` CLI entry point -> `ant_router.cli:main`)
   - `ant_router/__init__.py`
   - `ant_router/router.py` (clean, self-contained library refactored from `check_opus56_route.py`, zero host paths, zero bare `assert`s)
   - `ant_router/cli.py` (CLI wrapper supporting `--domain`, `--file`, `--text`, `--json`, `--self-test`, exit codes `0`/`2`/`3`/`4`)
   - `ant_router/analyze.py` (sanitized version of `analyze_opus56_boundaries.py` with CLI `--input` flag rather than hardcoded local paths)
   - `data/boundary_stats_98.json` (scrubbed aggregate statistics from `BOUNDARY_STATS_98.json` — verify ZERO `/home/` paths, ZERO private filenames, ZERO internal IDs!)
   - `docs/ROUTING_MANUAL.md` (clean `apros`-rewritten operational manual distilled from `OPUS56_COMPLIANT_MATH_ROUTING_MANUAL.md` with ZERO internal IDs or host paths)
   - `tests/test_ant_router.py` (comprehensive exact self-test suite — zero bare `assert`s or clean `unittest` assertions, testing all GREEN/AMBER/RED cases and verifying zero-obfuscation fail-closed behaviour)
   - `.gitignore` (`__pycache__/`, `*.pyc`, `.pytest_cache/`, `dist/`, `*.egg-info/`)

4. **Pre-Push Verification Gate (ALL MUST PASS):**
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -m ant_router.cli --self-test` (with `PYTHONPATH=.`) in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm bit-identical stdout + exit code `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -m unittest discover -s tests -v` and confirm 100% pass.
   - Run a hygiene grep across the entire repo confirming:
     - `0` matches for `/home/` or `shahid`
     - `0` matches for `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `aletheia-research`
     - `0` matches for secrets/API keys/tokens
     - `0` Unicode em/en dashes (`\u2014`, `\u2013`) in any `.md` file
     - `0` `__pycache__` or `.pyc` files tracked
5. **Commit & Push to `ahrazzle/ant-router` (`main`):**
   - `git add -A && git commit -m "Initial release: ant-router compliant capability-boundary router"`
   - `git push -u origin main`
   - Verify remote push succeeded (`git ls-remote origin HEAD`).

## Final Deliverable Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_opus56_compliant_math_routing/RECEIPT_ANT_ROUTER_UPLOAD.md` (**strictly <= 25 lines**):
- Repo URL & visibility (`isPrivate`)
- Pushed branch & exact commit SHA
- File tree & byte counts
- Self-test + unittest counts & 3-mode R4 stdout SHA-256
- Hygiene check counts (`host_paths=0`, `internal_ids=0`, `em_en_dashes=0`, `secrets=0`, `apros=PASS`)
