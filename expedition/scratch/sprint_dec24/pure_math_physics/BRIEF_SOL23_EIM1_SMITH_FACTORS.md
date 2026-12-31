# SOL-23 · Package Exact $q^2$ Periodic-State & Two-Smith-Factor Return Law for the Greedy Metallic Clock (`EIM-1` Extension)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact theorem, conjugate-domain proof, and Smith-factor count (Section 7, lines 113-135):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Supporting replay logs & scripts in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/`
3. Background prior EIM-1 rational period law (read-only lookup to ensure 100% accurate attribution & notation; keep this bundle 100% self-contained with zero internal tracking IDs!):
   - Search under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/studies/` for `opus56_eim1_cert_math0` / `PeriodLaw.lean` if present (read-only).
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/eim1_metallic_clock_smith_factors/`

## Mathematical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Exact Setup (`R = Z[beta]`, `\beta^2 = m\beta + 1`, `m >= 1` integral, `\beta > 1`, conjugate `\bar{\beta} = -1/\beta = m - \beta`, `c = \beta - m = 1/\beta`):**
   - Exact representation of every element of `q^{-1} Z[\beta]` as `(a + b \beta)/q` (`a, b \in \mathbb{Z}`), with exact quadratic-field ordering (`a + b \beta > 0` decided in pure exact integer arithmetic via `m^2 + 4` square comparison — ZERO floating point!) and exact conjugate `y = (a + b \bar{\beta})/q = (a + b m - b \beta)/q`.
2. **Theorem 1 — Exact Conjugate-Domain Characterization of Periodic States (`\mathcal{P}_{m, q}`):**
   - Prove rigorously that a point `x \in q^{-1} \mathbb{Z}[\beta] \cap [0, 1)` is **purely periodic** under the greedy metallic map `T(x) = \beta x - \lfloor \beta x \rfloor` **if and only if** `(x, y)` lies in the exact two-rectangle conjugate domain `D_m`:
     - `0 <= x < c` and `-\beta < y < 1`, OR
     - `c <= x < 1` and `1 - \beta < y < 1`
     (check exact boundary inequalities `<` vs `<=` with extreme care from the proof and live exact tests on ALL boundary points!).
   - Prove bijectivity of `T` on `D_m \cap q^{-1} \mathbb{Z}[\beta]` explicitly (by constructing the exact inverse map `T^{-1}` on `D_m` and proving `T(D_m) = D_m` on the lattice!) and prove every orbit starting in `q^{-1} \mathbb{Z}[\beta] \cap [0, 1)` eventually enters `D_m`!
3. **Theorem 2 — Exact Cardinality `|\mathcal{P}_{m, q}| = q^2` For Every `m >= 1, q >= 1`:**
   - Give an airtight lattice-point / shear-tiling proof that `|D_m \cap q^{-1} \mathbb{Z}[\beta]| = q^2` for ALL integers `m >= 1` and `q >= 1` (not just squarefree or coprime `q`!), verified exhaustively across a wide grid of `(m, q)` pairs (e.g. `m = 1..6`, `q = 1..12`, including composite, even, and `gcd(q, m) > 1` cases) in exact arithmetic!
4. **Theorem 3 — Exact Two-Smith-Factor Return Count (`|Fix(T^n) \cap q^{-1}\mathbb{Z}[\beta]|` and Periodic Return Sublattices):**
   - Prove the exact Smith normal form reduction of `M^n - I` (where `M = [[0, 1], [1, m]]` is the companion matrix of `\beta^2 = m\beta + 1`, whose powers satisfy `M^n = [[U_{n-1}, U_n], [U_n, U_{n+1}]]` with metallic Lucas/Fibonacci sequence `U_0 = 0, U_1 = 1, U_{k+1} = m U_k + U_{k-1}`!).
   - Compute the exact two invariant (Smith) factors `(d_1(m, n), d_2(m, n))` of `M^n - I` (`d_1 = \gcd(U_n, U_{n-1} - 1)`, `d_1 d_2 = |\det(M^n - I)| = |L_n - 1 - (-1)^n|`, verify exact signs and parity cases for odd vs even `n`!), and prove the exact formula counting `n`-periodic points in `q^{-1} \mathbb{Z}[\beta] \cap [0, 1)` via the two Smith factors (including exact handling of any boundary fixed point / period-1 points and exact rational-only sublattice `q^{-1}\mathbb{Z}` specialization connecting directly to `g_n = \gcd(U_n, U_{n-1} - 1)`!).
   - Verify live across concrete `(m, n, q)` grids (including `m=1, n=24` where `g_{24} = 144`, odd & even `n`, and divisors/multiples of `d_1, d_2`) by BOTH:
     - **Direct exact orbit enumeration** on all `q^2` periodic states in `D_m`, AND
     - **Exact Smith normal form / finite-abelian-group kernel count** (genuinely independent algorithms between `verify_eim1_smith.py` and `independent_oracle.py`!).

## Clean Public Architecture & All 5 Hardened Verification Rules (Applying Every Recent Audit Lesson!)
1. **Clean Public Filenames (zero internal tracking tokens in filenames, code, or prose!):**
   - `README.md`, `MANUSCRIPT.md`
   - `verify_eim1_smith.py` (primary verifier: exact `int`/`Fraction`/`math.isqrt` ONLY, zero self-comparisons, `--check` default read-only, `--write` refreshes certificate)
   - `independent_oracle.py` (genuinely independent algorithms & independent exact quadratic-field + Smith-normal-form + cycle-enumeration arithmetic — zero shared helper imports!)
   - `mutate_eim1_smith.py` (strictly separates `semantic_mutants` [>= 28 paired source-logic mutations killed by genuine mathematical check rejection in BOTH primary & oracle, NOT stored digest mismatch!] from `certificate_mutants` [>= 8 certificate-tamper refusals], PLUS >= 6 exception crash controls INCLUDING `ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError` injected inside the active verification scope verifying `crash_as_kill == 0`!)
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
3. Write a concise `<= 22`-line receipt with exact file inventory, primary/oracle check counts, separate mathematical `semantic_mutants` vs `certificate_mutants` & `crash_as_kill=0` counts, 3-mode stdout SHA256, `0444` RO + relative + symlink-root checks, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/EIM1_SMITH_FACTORS_PKG_RECEIPT.md`
