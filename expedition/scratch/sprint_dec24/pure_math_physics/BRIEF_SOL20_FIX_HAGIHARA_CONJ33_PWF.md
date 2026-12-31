# SOL-20 · Close All 13 Blinded Audit Findings (`5 P1 + 8 P2`) on `hagihara_conj33_ray_dichotomy/`

## Primary Sources (Read In Full First!)
1. Full blinded R1 audit report (`PASS_WITH_FIXES | P0:0 | P1:5 | P2:8` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS94_HAGIHARA_CONJ33_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_ray_dichotomy/`
3. Source reference for exact errata attribution (P1-2 & P2-8 — pin commit SHAs / quote original claims accurately; zero internal IDs in bundle!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (Section 10)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/` (read-only lookup of exact commit SHA and quoted Conjecture 3.3 / prior claims if referenced).
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 5 P1s & ALL 8 P2s!)
- **P1-1:** Fix the false prose identity at `MANUSCRIPT.md:227`: replace `B_p/k = \mu` with the true identity `B_p/k = k \mu` and the exact cancellation `N_{12} = (k-1)(\mu - \mu') - B_v \mu/k + \mu' B_p - \mu'(B_v - \nu')\mu = O(x^2)`! Verify the identity in BOTH Python programs!
- **P1-2:** Add an explicit numbered errata list (Erratum 1, Erratum 2, Erratum 3) giving for EACH item: the exact source (with pinned commit SHA where relevant), the exact quoted original claim, the correction, and its mathematical effect.
- **P1-3:** Derive every load-bearing algebraic quantity from the actual matrices/recurrence in BOTH `verify_conj33_dichotomy.py` and `independent_oracle.py`, eliminating ALL typed-in shortcuts and tautologies flagged in P1-3:
  - Derive endpoint moduli at `a = 1`, `c_1 = 1/2 + \beta_1/k + \eta^2/k`, threshold `b` (and the step from `disc(M_s)` to `4 s (q_2 + b)/(a^4 k^2)`), Euler slow characteristic (build the matrix!), rotation equalization (build the matrices!), and remove/replace tautological Vieta checks!
- **P1-4:** Evaluate `refined(...)` and `block(...)` directly at the W8 parameters and compare coefficients in BOTH verifiers; require EVERY source-logic mutant in `mutate_conj33_dichotomy.py` to die strictly with `REJECT algebra` (NEVER `certificate content`!). Keep `source_logic_kills` strictly distinct from `certificate_tamper_refusals`.
- **P1-5:** Inject crash exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError`) INSIDE `certificate()` and `derive()` (inside the `try:` scope!) so the exception classifier is truly exercised, and compute `crash_as_kill` from raw return code and stderr (`crash_as_kill == 0`).
- **P2-1..P2-8:** Close ALL 8 P2 items completely:
  - P2-1: Tighten `README.md` scope statement (state required range of `P`, `Q(n) != 0`, and asymptotic hypotheses explicitly).
  - P2-2: Resolve every notation clash listed in P2-2.
  - P2-3: Document exact Python 3.9+ (or actual minimum version) and POSIX platform requirements in `README.md`.
  - P2-4: Test EVERY guard flagged as untested in P2-4 (symlinked `--root` before `.resolve()`, CRLF binary manifest read, `TMPDIR`-inside-root, etc.).
  - P2-5: Expand `exact_sources` AST scan across ALL `.py` files to reject `float(...)`, float literals, `int / int`, `int ** negative`, `math.sqrt`/inexact APIs, etc.
  - P2-6: Remove ALL internal labels/tracking prefixes from public files (code & prose)!
  - P2-7: Strengthen/explain all witnesses flagged in P2-7.
  - P2-8: Pin GitHub references to exact commit SHAs (or remove mutable `main`/PR links and quote Conjecture 3.3 cleanly).

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root` AND symlinked `--root` refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 24`-line receipt mapping ALL 13 findings (`P1-1..5`, `P2-1..8`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, separate `source_logic_kills` (`REJECT algebra` only) vs `certificate_tamper_refusals` & `crash_as_kill=0`, `apros 0/0`, `0444` RO + symlink-root check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL20_FIX_HAGIHARA_CONJ33_PWF_RECEIPT.md`
