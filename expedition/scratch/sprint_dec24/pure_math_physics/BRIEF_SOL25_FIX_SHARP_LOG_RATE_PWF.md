# SOL-25 · Close All 7 Blinded Audit Findings (`1 P1 + 6 P2`) on `hagihara_sharp_log_rate/`

## Primary Sources (Read In Full First!)
1. Full blinded R1 audit report (`PASS_WITH_FIXES | P0:0 | P1:1 | P2:6` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS96_SHARP_LOG_RATE_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_sharp_log_rate/`
3. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close P1-1 & ALL 6 P2s!)
- **P1-1:**
  1. Add a primary verification mode that skips BOTH the probe table (`check_observations`) and the stored certificate byte comparison, and run every primary semantic mutant against that pure mathematical mode so refusal is guaranteed to come from the live mathematical checks!
  2. Record and assert the exact refusal label for every mutant in `mutate_sharp_log_rate.py`.
  3. Test the `h`-update bounds directly on synthetic states with BOTH `r < 1` and `r > 1` (including a state supported only on `Z`) so `update lower extremum` is a genuinely sharp live mutant (and tighten/replace `log range exponent` if needed so every semantic mutant fails a genuine mathematical check!).
  4. Add explicit source mutants of `independent_oracle.py`'s OWN identity and interval code (run against the full oracle verification path, NOT `--probe-file` alone!) so BOTH engines are independently mutation-tested on their own mathematical derivations!
- **P2-1:** Add symlinked `--root` rejection via `os.lstat` BEFORE `.resolve()` directly inside `mutate_sharp_log_rate.py` (as well as `verify_bundle.py`).
- **P2-2:** Add explicit `sys.version_info >= (3, 10)` guard in the entrypoints and document platform assumptions clearly in `README.md`.
- **P2-3:** Increase/remove the tight 60 s aggregate mutation timeout in `verify_bundle.py:123` (keeping generous per-child timeouts) so slower hosts never flake.
- **P2-4:** Ensure `crash_as_kill` accounting is transparently computed and printed from raw child verdicts (`crash_as_kill == 0`, with clear failure reporting if any crash ever classified as kill).
- **P2-5:** State the missing step in the finite-certificate argument at `MANUSCRIPT.md:178` ("surviving trajectory") explicitly and align `README.md:16` cleanly.
- **P2-6:** Disambiguate ALL notation clashes in `MANUSCRIPT.md` (`M`, `D`, `p(n)` vs `P(n)`, `N`) and remove the unused `from math import isqrt` exemption in `verify_bundle.py:99-100`.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B verify_bundle.py --write` -> exit 0.
   - `verify_bundle.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root` AND symlinked `--root` refusal (on BOTH `verify_bundle.py` and `mutate_sharp_log_rate.py`)!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 22`-line receipt mapping ALL 7 findings (`P1-1`, `P2-1..6`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, primary + oracle mathematical mutant kill counts, `certificate_mutants`, `crash_as_kill=0`, `apros 0/0`, `0444` RO + symlink-root check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL25_FIX_SHARP_LOG_RATE_PWF_RECEIPT.md`
