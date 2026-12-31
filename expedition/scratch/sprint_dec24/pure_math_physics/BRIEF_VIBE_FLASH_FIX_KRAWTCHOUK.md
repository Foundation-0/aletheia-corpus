# Close All P1 & P2 Audit Findings and Reseal `krawtchouk_zeros_exact_2adic_valuation`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:10`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS107_KRAWTCHOUK_2ADIC_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/krawtchouk_zeros_exact_2adic_valuation/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1`, `P1-2`, and `P2-1` through `P2-10`) in `AUDIT_OPUS107_KRAWTCHOUK_2ADIC_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact integer/`Fraction` arithmetic and zero regressions!

## Specific Checklist
- **P1-1 (Both-even $\delta \ge 0$ mathematical scope correction & verification):** Read lines 57–66 of the audit report carefully! Verify algebraically AND computationally in BOTH `verify_krawtchouk_2adic.py` and `independent_oracle.py` that for both-even indices $(A, k)$ with $\delta \ge 0$ (including $\delta = 0$!), the valuation formula holds as stated in P1-1 (and verify the counterexamples where $\delta < 0$ for both-even indices, or odd-index $\delta = 0$), update `MANUSCRIPT.md`, `README.md`, `CERTIFICATES.json`, and BOTH engines accordingly (this also closes **P2-7**!).
- **P1-2 (AST Exactness Scanner Bypass Closures):** Close EVERY bypass flagged in `P1-2`:
  - Ban `ast.Pow` and `pow` (use integer bit-shifts `1 << k`, parity `1 if j % 2 == 0 else -1`, or explicit integer multiplication loops instead of `**`/`pow`).
  - Allow ONLY `from fractions import Fraction` (ban `import fractions` so CPython's re-exported `fractions.math` and `fractions.operator` cannot be reached!).
  - Ban `json.loads` float parsing (enforce `parse_float` rejection handler or explicit recursive exactness check rejecting any `float` in loaded JSON, AND reject `json.loads` without strict `parse_float` guard in AST or disallow raw float literals in JSON!).
  - Add a live negative control in `verify_bundle.py` for EACH closed bypass!
- **P2-1 through P2-10:** Close ALL ten P2 findings:
  1. `P2-1`: Add a live manifest digest-mismatch negative control (modify one byte of a file copy and confirm manifest rejection).
  2. `P2-2`: Expand certificate-stage crash coverage to ALL 6 exception classes (not partial).
  3. `P2-3`: Increase child/outer subprocess timeout margin generously (or optimize sequential engine runs) so the suite never flirts with timeout.
  4. `P2-4`: Preserve clean distinct exit codes/labels (`MATH REJECT` vs `GUARD REJECT` vs `TIMEOUT`) through `mutate_krawtchouk_2adic.py` and `verify_bundle.py`.
  5. `P2-5`: Ensure child interpreter checks genuinely exercise `-O` parity as well (or inherit `sys.flags.optimize` / run `-O` explicitly inside bundle parity checks so `-O` is truly tested!).
  6. `P2-6`: Replace any literal summary values in `verify_bundle.py` with dynamically computed values from the actual runs.
  7. `P2-7`: Exhaustively verify the both-even $\delta \ge 0$ region across the full grid in BOTH engines (closing alongside `P1-1`).
  8. `P2-8`: Tighten `README.md` so it never overstates ("when a binary Krawtchouk coefficient is nonzero" -> state clearly the exact sufficient 2-adic valuation theorem and non-vanishing condition) and defines every symbol on first use.
  9. `P2-9`: Add concise grounded historical context and references (Kummer 1852 for $v_p\binom{n}{k}$, Krawtchouk 1929 / standard coding-theory background on integral Krawtchouk zeros, e.g., Krasikov–Litsyn / Stroeker–de Weger context — only undisputed standard facts!).
  10. `P2-10`: Remove any hardcoded split-fragment internal-label denylist from public `verify_bundle.py` (keep only generic hygiene checks like rejecting absolute host user-home paths or non-ASCII control chars — NEVER publish private/internal label fragments inside a public verifier!).

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_krawtchouk_2adic.py`, `independent_oracle.py`, `mutate_krawtchouk_2adic.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names in ANY file.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root .`
   Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 modes!
6. Verify a fresh `0444/0555` RO copy in `/dev/shm/ro_test_krawtchouk` produces the EXACT same stdout SHA-256 and empty stderr, then delete `/dev/shm/ro_test_krawtchouk` cleanly (`chmod -R u+w` then `rm -rf`).
7. Write a concise `<= 22`-line receipt (all P1/P2 closures, updated counts, 3-mode + RO stdout SHA-256, `8/8` SHA-256 OK, `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_KRAWTCHOUK_2ADIC_R1_RECEIPT.md`
