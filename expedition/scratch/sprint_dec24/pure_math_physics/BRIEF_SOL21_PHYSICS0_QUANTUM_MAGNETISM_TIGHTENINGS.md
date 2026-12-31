# SOL-21 · Package Unified Quantum Magnetism Exact-Arithmetic Tightenings (Shastry-Sutherland, 3D Magnets, Kagome-Kitaev) for `Foundation-0/physics0`

## Primary Sources (Read In Full Before Writing Anything)
1. Exact derivations, thresholds, endpoints, and replay references (Sections 5, 6, and 10, lines 114-149 and 209-240):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md`
2. Exact reference scripts & logs in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/`
3. Earlier shipped physics0 bundle receipts & source directories (read-only lookup to ensure 100% faithful Hamiltonians, tile matrices, and baselines — keep this new bundle 100% self-contained with zero internal IDs!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_3D_MAGNETS_SHIP_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_KAGOME_KITAEV_SHIP_RECEIPT.md`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_quantum_magnetism_tightenings/`

## Mathematical & Physical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Part I — Shastry-Sutherland Exact Dimer-Product Instability Threshold (`spin_liquids`):**
   - Exact Hamiltonian / `ss_3_4` tile decomposition and exact affine variational energy `E(g) = a g + b` of the `ss_3_4` witness (and comparison against all fixed Shastry-Sutherland witnesses from the source bundle).
   - Rigorous exact-arithmetic proof of the first crossing of the dimer-product energy `-3/8` among the strictly decreasing affine witness lines at the exact rational value:
     $$g_* = \frac{11223529618243007}{15706160136742410}$$
   - Exact proof that for EVERY `g > g_*`, the `ss_3_4` tile energy is strictly below `-3/8`, proving the dimer product cannot minimize the thermodynamic ground-state energy for `g > g_*` (and exact equality/slope check at `g = g_*`), plus exact verification of the nonsingular diagonal-dominance certificate!
2. **Part II — 3D Frustrated Quantum Magnets Optimized Dimer Product Upper Bounds (`magnets_3d`):**
   - Exact derivation of the one-parameter dimer product-state family `x = 2t/(1+t^2)` on simple-cubic and FCC frustrated Heisenberg matchings:
     $$U(x) = -\frac{1 + 2x}{8} + \frac{A(1 - x^2)}{4}, \qquad x_* = -\frac{1}{2A}$$
     where `A < 0` is the signed sum of off-dimer couplings per site, showing `0 < x_* <= 1`, exact realizability by `t = x_*/(1 + \sqrt{1 - x_*^2}) \in (0, 1]` (proved algebraically via `1 - x_*^2 >= 0` and `(1 - x_*^2)` exact rational check without floating point!), and why the resulting optimal energy `U(x_*) = -(1 - 2A)^2 / (16 A)` (verify exact algebra!) is strictly rational even when `t` is irrational!
   - Live exact verification of ALL 10 lowered file-level upper endpoints (simple-cubic and FCC coupling points from the source bundle), showing both the previous endpoint, the new strictly lower exact rational endpoint, and the exact positive improvement margin!
   - Verify explicitly on exact finite spin-cluster / Pauli-matrix expectations (small exact dimer pair / plaquette checks!) that `U(x)` is a genuine variational upper bound on the lattice energy per site!
3. **Part III — Kagome-Kitaev Exact 18-Digit Vortex-Free Pure-Point Energy Enclosure (`kagome_kitaev`):**
   - State the exact conditional vortex-free pure-point integral/series formula from the source study clearly and honestly (conditional on that vortex-free energy representation, matching both signs).
   - Compute and certify the 18-digit exact rational enclosure:
     $$\left[\frac{-196824654693986708}{10^{18}}, \frac{-196824654693986707}{10^{18}}\right]$$
     with an airtight exact tail-bound proof (using bounded-memory forward recurrence / rational partial-sum + monotonic tail enclosure — fast enough that primary + oracle + mutation suite finish cleanly in well under 60-90 seconds total! Note: verify runtime carefully! If 400,000 exact integer terms take e.g. 2-5s in Python, great; if `Fraction` would be slow, use scaled integer arithmetic / exact integer brackets with explicit floor/ceil error accounting so EVERY run is fast and 100% exact `int`!).
   - Also explicitly note the upward-vs-nearest rounding scope clarification cleanly (zero internal tracking IDs or audit-log vocabulary!).

## Clean Public Architecture & All 5 Hardened Verification Rules (Applying Every Recent Audit Lesson!)
1. **Clean Public Filenames (zero internal tracking tokens in filenames, code, or prose!):**
   - `README.md`, `MANUSCRIPT.md`
   - `verify_quantum_magnetism.py` (primary verifier: exact `int`/`Fraction`/`math.isqrt` ONLY, zero self-comparisons, `--check` default read-only, `--write` refreshes certificate)
   - `independent_oracle.py` (genuinely independent algorithms & independent exact arithmetic — zero shared helper imports!)
   - `mutate_quantum_magnetism.py` (strictly separates `semantic_mutants` [source-logic mutations, >= 28 meaningful mutations killed by BOTH primary & oracle via genuine mathematical rejection, NOT certificate mismatch!] from `certificate_mutants` [>= 8 certificate-tamper refusals], PLUS >= 6 exception crash controls INCLUDING `ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError` injected inside the active verification scope so `crash_as_kill == 0` is genuinely tested!)
   - `verify_bundle.py` (master runner: `--check` default strictly read-only, `--write` seals; binary `read_bytes` manifest check rejecting CRLF tampering; symlinked `--root` rejection via `os.lstat` BEFORE `.resolve()`; `TMPDIR`-inside-root guard; rejects unlisted files/dirs/dangling symlinks; AST exactness scan across ALL `.py` files catching floats, `float()`, `int / int`, `int ** negative`, `math.sqrt`/inexact APIs; 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`; ZERO internal tracking prefix lists embedded in `verify_bundle.py`!)
   - `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
2. **Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `apros` gate on ALL `.md` files:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass **`0` failure(s), `0` warning(s)**!
   - `python3 -I -B verify_bundle.py --write` -> exit 0.
   - `verify_bundle.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf`), relative `--root`, AND symlinked `--root` refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (blinded frontier audit runs next!).
3. Write a concise `<= 22`-line receipt with exact file inventory, primary/oracle check counts, runtime, separate `semantic_mutants` vs `certificate_mutants` & `crash_as_kill=0` counts, 3-mode stdout SHA256, `0444` RO + relative + symlink-root checks, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_QM_TIGHTENINGS_PKG_RECEIPT.md`
