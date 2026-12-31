# Close All P1 & P2 Audit Findings and Reseal `hypergraph_turan_h04_h06_exact_bounds`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:5 | P2:12`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS108_HYPERGRAPH_TURAN_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hypergraph_turan_h04_h06_exact_bounds/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1` through `P1-5` and `P2-1` through `P2-12`) in `AUDIT_OPUS108_HYPERGRAPH_TURAN_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact `int`/`Fraction` arithmetic and zero regressions!

## Key Reminders
- **P1-1:** Close every float-producing AST bypass flagged in `P1-1` (e.g. `ast.Pow`/`pow`, `fractions.*` module re-exports via `from fractions import Fraction` only, `json.loads` float parsing, `truediv`, etc.) and add a live negative control for each!
- **P1-2:** Align EVERY mutation pair in `mutate_hypergraph_bounds.py` so each `(primary, oracle)` pair injects the EXACT SAME mathematical error in both engines and is rejected by live mathematical checks in pure-math mode!
- **P1-3:** Give child/outer timeouts generous margin, catch `subprocess.TimeoutExpired` cleanly, and report timeouts with an explicit `TIMEOUT` label/exit code rather than uncaught tracebacks.
- **P1-4:** Remove repo/org label ("This Foundation-0/math0 study") from `README.md` (and check `MANUSCRIPT.md` too!).
- **P1-5:** Fix attributions cleanly so only grounded, verifiable standard literature attributions are made (without unverified page/year/claim mismatches!).
- **P2-1 through P2-12:** Close ALL twelve P2s — including clean top-level separation of `MATH-REJECT` vs `GUARD-REJECT` vs `TIMEOUT` (`P2-1`), accurate comparison of `(n^3-n)/21` vs `n^2(n-1)/18` for all $n$ (`P2-2`), explaining every constant (`P2-3`), deriving both sides of the square identity in `independent_oracle.py` instead of hardcoding (`P2-4`), making `verify_hypergraph_bounds.py:161-162` check non-tautologically against the independent algebraic formula (`P2-5`), ensuring the math-stage crash actually reaches the math stage rather than failing compilation as a `SyntaxError` (`P2-6`), aligning certificate decoding strictly as UTF-8 without BOM across both engines (`P2-7`), and fixing `P2-8..P2-12` completely!

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_hypergraph_bounds.py`, `independent_oracle.py`, `mutate_hypergraph_bounds.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY file.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root .`
   Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 modes!
6. Verify a fresh `0444/0555` RO copy in `/dev/shm/ro_test_hypergraph_turan` produces the EXACT same stdout SHA-256 and empty stderr, then delete `/dev/shm/ro_test_hypergraph_turan` cleanly (`chmod -R u+w` then `rm -rf`).
7. Write a concise `<= 22`-line receipt (all P1/P2 closures, updated counts, 3-mode + RO stdout SHA-256, `8/8` SHA-256 OK, `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_HYPERGRAPH_TURAN_R1_RECEIPT.md`
