# Surgical Polish for KrawtchoukZero Deliverable (math0#451 + formal-conjectures#12691)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero`

A blinded 7-gate audit of `deliverable/` passed Gates 2 (Lean 4.37.1 Init-only build + `leanchecker --fresh` + `AxiomAudit.lean` = 101 source theorems, 0 sorryAx/custom axioms), 3 (verbatim theorem alignment), 6 (`verify_apros_gate.py --dupes --strict` 0/0), and 7 (manifest hygiene). ONLY Gates 1, 4, and 5 failed on three small items. Fix ONLY these items without modifying any `.lean` files unless strictly required (prefer ZERO changes to `deliverable/KrawtchoukZero/*.lean` so the Lean hashes stay bit-for-bit identical!).

## Required Fixes
1. **Gate 1 (Self-contained deliverable — no escaping relative links):**
   - Inspect `work/curve_factor.py` and copy it into `deliverable/search/curve_factor.py`.
   - Audit `deliverable/search/curve_factor.py`: ensure R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), zero bare `assert` statements (use explicit `if ...: raise RuntimeError(...)`), zero `/home/` host paths, zero internal IDs, and verify it actually runs cleanly and matches the rows in `deliverable/README.md` (`L124-125`).
   - Update `deliverable/README.md` link from `../work/curve_factor.py` to `search/curve_factor.py`. Verify NO remaining `../` escaping links exist anywhere in `deliverable/`.
2. **Gate 4 (`thue_seven.py` portability when PARI/GP `gp` is absent):**
   - First check if `gp` exists anywhere on this host (`command -v gp`, `/usr/bin`, `/usr/local/bin`, `/opt`, `~/.local`, `~/.venvs`).
   - Read `deliverable/search/thue_seven.py` and `deliverable/README.md` around `thue_seven.py`.
   - NEVER fabricate a PARI/GP completeness replay if `gp` is absent! Instead:
     - If `gp` IS found on this host, record its exact path and run it.
     - Regardless (so the script works cleanly on any machine with or without `gp`): add a clean pure-Python witness/identity check mode (e.g., default checks the exact algebraic Thue polynomial, factorizations, and verifies `(2, 47, 21)` and `(3, 14, 5)` directly with exact `int`/`Fraction`, AND runs PARI/GP full Thue enumeration automatically if `gp` is on PATH or when `--require-gp` is passed — if `gp` is absent without `--require-gp`, print an explicit `PARI_GP_UNAVAILABLE` notice stating that full Thue enumeration completeness was NOT replayed locally and requires external PARI/GP, while exiting 0 for the witness/algebraic check; if `--require-gp` is passed and `gp` is missing, exit non-zero cleanly without an unhandled traceback).
     - Update `deliverable/README.md` to document both the pure-Python check and the optional external PARI/GP completeness replay (`--require-gp`) with full Law-4 scope honesty.
   - Run ALL Python scripts in `deliverable/search/` (`oracle_verify.py`, `root_search.py` grids, `curve_factor.py`, `thue_seven.py`) under all 3 R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Confirm 0 bare `assert`s across all `.py` files in `deliverable/search/`.
3. **Gate 5 (Accurate Prior Art Citations):**
   - Check existing notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/` (and `work/`) for verified citations to:
     - **Habsieger–Stanton (1993)** (verify exact title/authors/year from local notes or avoid guessing unverified page numbers — cite accurately!)
     - **Krasikov–Litsyn** (verify exact paper/year from local notes — only cite verified bibliographic details!)
     - **`google-deepmind/formal-conjectures#12691`** (issue/PR URL `https://github.com/google-deepmind/formal-conjectures/issues/12691` — verify whether it's an issue or PR from local notes, do NOT guess!).
   - Add a crisp, accurate Prior Art / Context section (or integrate cleanly into `deliverable/README.md`) covering MathOverflow 515696, Habsieger–Stanton, Krasikov–Litsyn, and `google-deepmind/formal-conjectures#12691`.
4. **Gate 6 (`apros` external prose check) & External Comment Draft:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly if needed, keep `deliverable/README.md` free of em dashes (`—`), internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `KG-*`, `AUDIT-*`), and `/home/` paths.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` and confirm `0 failure(s), 0 warning(s)`.
   - Also write a concise (15-25 lines), honest, high-signal technical comment for `google-deepmind/formal-conjectures#12691` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/FORMAL_CONJECTURES_12691_COMMENT.md` (linking the upcoming `Foundation-0/math0` study path / exact proved results for `m <= 8` + bounded scans + open status of the full conjecture, ZERO em dashes, ZERO internal IDs, `verify_apros_gate.py --dupes --strict` `0/0`).
5. **Gate 7 (Manifest Hygiene):**
   - Remove any `__pycache__` or `.lake` inside `deliverable/` before hashing.
   - Regenerate sorted `deliverable/SHA256SUMS` covering every file in `deliverable/` except `SHA256SUMS` itself.
   - Run `cd deliverable && sha256sum -c --strict SHA256SUMS` and confirm all entries OK.
   - Confirm Lean `.lean` file SHA-256s are unchanged from before (or if untouched, report `LEAN_UNCHANGED=true`).

## Output
Write a concise receipt (`<= 35 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/POLISH_RECEIPT.md`
containing:
- `# VERDICT: READY_FOR_DELTA_AUDIT` (or `BLOCKED` with reason)
- Exact Gate 1 / 4 / 5 / 6 / 7 verification results (R4 3-mode exit codes, `gp` availability, `apros` score, `SHA256SUMS` count & SHA-256, `LEAN_UNCHANGED` status)
- Path and `apros` result for `FORMAL_CONJECTURES_12691_COMMENT.md`.
