# Close All P1 & P2 Audit Findings and Reseal `binary_matroid_circuit_splitting_inequality`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:6 | P2:7`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS109_BINARY_MATROID_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_matroid_circuit_splitting_inequality/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1` through `P1-6` and `P2-1` through `P2-7`) in `AUDIT_OPUS109_BINARY_MATROID_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact `int`/`Fraction` arithmetic and zero regressions!

## Key Reminders
- **P1-1:** Close ALL float-producing AST bypasses in `verify_bundle.py` (reject `ast.Pow` / `pow` using shifts or integer loops, restrict chained attributes on `os.path` / module re-exports, reject `json.loads` float parsing, etc.) and add a live negative control for each closed bypass!
- **P1-2:** Fix the math-stage `SyntaxError` control in `mutate_matroid_splitting.py` to inject `raise SyntaxError("control")` inside the math probe function and confirm execution genuinely reached the math stage!
- **P1-3:** Expand certificate-stage crash controls to loop over ALL 6 exception classes for BOTH engines (12 cert-stage + 12 math-stage = 24 crash controls!), confirming `crash_as_kill == 0`.
- **P1-4:** Add explicit `TIMEOUT` label and exit code, raise timeout margins generously, and kill/reap any timed-out child processes cleanly.
- **P1-5:** Remove any internal/private label deny-list from public `verify_bundle.py` (keep only generic hygiene checks like rejecting absolute host user-home paths — NEVER ship private label lists in public code!).
- **P1-6:** Align ALL four mismatched mutation pairs flagged in `P1-6` so every `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical error in both engines and is rejected by live mathematical checks in pure-math mode!
- **P2-1 through P2-7:** Close ALL seven P2s:
  1. `P2-1` & `P2-2`: Compute nonbinary $\mathbb{F}_3$ / $\mathbb{F}_7$ results directly (no partial hardcoding) AND explicitly show in `MANUSCRIPT.md` (and code) how the binary circuit-splitting step fails over $\mathbb{F}_3$ / $\mathbb{F}_7$!
  2. `P2-3`: Add concise grounded historical context / references (e.g. Whitney 1935, Tutte's characterization of binary matroids via symmetric differences of circuits, Oxley's *Matroid Theory* — only standard undisputed facts!).
  3. `P2-4`: Test the designed-in engineering properties (including `-O` parity / any untested guard paths cited in `P2-4`).
  4. `P2-5`: Replace the hardcoded constant receipt field with an actual runtime measurement.
  5. `P2-6`: Add a live self-check proving `crash_as_kill` reports nonzero and fails if a crash is wrongly scored as a mathematical kill.
  6. `P2-7`: Define "primary verifier" / "primary engine" and "independent oracle" clearly on first use in `README.md` and `MANUSCRIPT.md`.

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_matroid_splitting.py`, `independent_oracle.py`, `mutate_matroid_splitting.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY file.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check` (or exact CLI flag used by `verify_bundle.py`)
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
   Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 modes!
6. Verify a fresh `0444/0555` RO copy in `/dev/shm/ro_test_binary_matroid` produces the EXACT same stdout SHA-256 and empty stderr, then delete `/dev/shm/ro_test_binary_matroid` cleanly (`chmod -R u+w` then `rm -rf`).
7. Write a concise `<= 22`-line receipt (all P1/P2 closures, updated counts, 3-mode + RO stdout SHA-256, `8/8` SHA-256 OK, `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_BINARY_MATROID_R1_RECEIPT.md`
