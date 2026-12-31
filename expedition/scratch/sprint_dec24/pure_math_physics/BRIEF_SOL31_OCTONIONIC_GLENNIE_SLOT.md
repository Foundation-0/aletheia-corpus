# Package Verified Bundle: Exact 14-Variable Octonionic Jordan Mixing-Slot Operational Invariant (`|Q| <= 4/27`)

## Authoritative Inputs (Read In Full First!)
1. Primary derivation & exact theorem (§4):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (read §4 lines 38–60 carefully!)
2. Exact verifier reference for §4:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py` (inspect the GR-QC / Glennie section!)
3. Reference Fano/Albert conventions if needed:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi432_grqc_audit/` (inspect `mutate_glennie_j3o.py` or `agent_scripts/` ONLY to verify the exact Glennie polynomial / Fano convention; DO NOT copy any internal IDs or prior files!)
4. Reference structure & hardened audit discipline (optional quick scan of patterns that passed blinded frontier review cleanly):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_bell_di_operator_sos_curve/verify_bundle.py`
5. Mandatory external writing skill (READ BEFORE WRITING `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_octonionic_jordan_glennie_slot/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_glennie_slot.py`
4. `independent_oracle.py`
5. `mutate_glennie_slot.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact Arithmetic, Zero Floats!)
Target repo: `Foundation-0/physics0` (mathematical physics: exceptional Jordan algebra $J_3(\mathbb{O})$ / Albert algebra / Glennie $G_8$ operational invariant).
Prove and verify with exact integer / `fractions.Fraction` arithmetic ONLY (zero `float`, zero `complex`, zero external dependencies beyond Python stdlib):
1. **Exact Octonion & Albert Algebra Structure ($J_3(\mathbb{O})$):**
   - Explicitly specify the Cayley-Dickson / oriented Fano triple multiplication table (`123, 145, 246, 347, 176, 257, 365`, reversing signs in reverse order) and verify all octonion algebra axioms (alternativity, Moufang identities, norm multiplicativity $\|xy\|^2 = \|x\|^2\|y\|^2$, non-associativity witness, and exact Jordan algebra axioms on $3\times 3$ Hermitian octonionic matrices $X \circ Y = \frac{1}{2}(XY + YX)$, including the Jordan identity $(X^2 \circ Y) \circ X = X^2 \circ (Y \circ X)$ on concrete witnesses).
2. **Exact 14-Variable Glennie Mixing-Slot Polynomial Identity:**
   - With $A = F_{12}(a e_1) + F_{23}(b)$, $B = F_{12}(c e_2) + F_{31}(d)$, $C = F_{23}(H) + F_{31}(e e_2) + F_{12}(f)$ for an arbitrary octonion $H = \sum_{m=0}^7 h_m e_m \in \mathbb{O}$, compute the exact Glennie $G_8$ (and exact slot coefficient / operational invariant $Q$ matching §4 of the input report and verifier — check exact definition in `verify_batch4_secondlook.py`!) symbolically over $\mathbb{Z}[a,b,c,d,e,f,h_0,\dots,h_7]$ (or exact $\mathbb{Q}$ multivariate polynomials) and prove identically:
     $$Q(a,b,c,d,e,f,H) = 2 a^2 b c d (d e + c f)(h_4^2 + h_5^2 + h_6^2 + h_7^2)$$
   - Confirm exact vanishing of every term involving $h_0, h_1, h_2, h_3$ (quaternionic subalgebra annihilation: $Q \equiv 0$ whenever $H \in \mathbb{H} = \mathrm{span}\{1,e_1,e_2,e_3\}$) and exact vanishing of every other monomial across all 14 variables!
   - Also check whether the diagonal/off-diagonal trace/projection of the full Glennie $G_8(A,B,C)$ matrix has any additional nonzero entries or if $Q$ is the exact specified entry/projection — state the exact matrix entry / trace / projection unambiguously in both `MANUSCRIPT.md` and code!
3. **Exact Algebraic Sharp Bound $|Q| \le 4/27$ via Double SOS Decomposition:**
   - On the unit-norm slice $a^2+b^2 = c^2+d^2 = \|H\|^2 + e^2 + f^2 = 1$, prove algebraically via exact polynomial identities (no calculus needed!):
     - $(c^2+d^2)^2 - 4c^2 d^2 = (c^2-d^2)^2 \ge 0 \implies 4c^2 d^2 \le 1$,
     - $(c^2+d^2)(e^2+f^2) - (de+cf)^2 = (ce-df)^2 \ge 0 \implies (de+cf)^2 \le e^2+f^2$,
     - $\|H\|^2 - (h_4^2+h_5^2+h_6^2+h_7^2) = h_0^2+h_1^2+h_2^2+h_3^2 \ge 0$,
     - $\frac{4}{27} - t(1-t)^2 = (t - \frac{1}{3})^2(\frac{4}{3} - t)$ applied at $t = b^2 \in [0,1]$ (bounding $a^4 b^2 \le 4/27$) and at $t = e^2+f^2 \in [0,1]$ (bounding $(e^2+f^2)(1-(e^2+f^2))^2 \le 4/27$),
     - Combining gives an explicit exact non-negative certificate for $(4/27)^2 - Q^2 \ge 0$, hence $|Q| \le 4/27$.
4. **Exact Saturation Witnesses & Strict Equality Characterization:**
   - Exhibit exact algebraic saturation witnesses in exact quadratic-field arithmetic (e.g. exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ elements represented as exact rational 4-tuples `(q0, q2, q3, q6)` with zero floats!) achieving $Q = +4/27$ and $Q = -4/27$ identically inside the full Albert algebra $J_3(\mathbb{O})$, AND verify the complete equality conditions ($b^2 = 1/3, a^2 = 2/3, c^2 = d^2 = 1/2, e^2 = f^2 = 1/6, ce=df, h_0=h_1=h_2=h_3=0, h_4^2+h_5^2+h_6^2+h_7^2 = 2/3$), including rotational invariance across the transverse 3-sphere $S^3 \subset \mathrm{span}\{e_4,e_5,e_6,e_7\}$ (verify multiple distinct unit vectors on $S^3$ saturate identically!).
   - Also include exact rational interior witnesses (where $a,b,c,d,e,f,h_m \in \mathbb{Q}$ via Pythagorean triples!) verifying exact polynomial agreement at rational points on the unit sphere, plus the quaternionic-vanishing witness ($H \in \mathbb{H} \implies Q=0$).

## Hardened Engineering & Verification Requirements (Pre-Bake ALL 5 Audit Rules!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - `independent_oracle.py` MUST NOT import from `verify_glennie_slot.py` or share any helper code!
   - Primary (`verify_glennie_slot.py`) builds the exact symbolic 14-variable multivariate polynomial for $G_8(A,B,C)$ directly from the $3\times 3$ Hermitian Jordan product over sparse polynomial dictionaries.
   - Independent oracle (`independent_oracle.py`) independently verifies:
     (a) independent Fano multiplication table constructed via Cayley-Dickson doubling / index-cycle rule (verifying sign equivalence),
     (b) independent direct $J_3(\mathbb{O})$ evaluation over exact $\mathbb{Q}$ (on an explicit unisolvent/multi-point rational grid + Pythagorean unit-sphere points) AND exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ saturation evaluation (computing $G_8(A,B,C)$ directly in the quadratic extension ring — NOT by evaluating the factored formula!), plus independent direct expansion of the double-SOS identities and exact monomial check for the 14-variable polynomial (via independent evaluation/interpolation or independent symbolic Freudenthal/Jordan multiplication!).
2. **Paired Mutation & Crash-Control Suite (`mutate_glennie_slot.py`):**
   - Run ALL source-logic mutations in **pure-math mode** (so mutants are killed by LIVE mathematical checks, NOT merely SHA-256 or certificate comparison!).
   - Pair semantic source-logic mutations across BOTH `verify_glennie_slot.py` and `independent_oracle.py` (`>= 24` semantic mutants total, e.g., Fano sign flip, Jordan product factor change, wrong $G_8$ coefficient, wrong SOS constant $4/27 \to 4/26$, dropped transverse coordinate $h_7$, dropped $h_0$ vanishing check, broken saturation equality check, wrong sign in $de+cf$, etc.) — EVERY ONE MUST BE KILLED (`100%` kill rate, zero survivors).
   - Separate **certificate-tamper** suite (`>= 12` tampered `CERTIFICATES.json` cases) refused by BOTH primary and oracle independently.
   - Dedicated **crash-control suite** (`>= 12` cases covering `OSError`, `SyntaxError`, `NameError`, `TypeError`, `ZeroDivisionError`, `ImportError` across BOTH primary and oracle + certificate-stage crash separation): MUST report `crash_as_kill == 0`!
3. **Path, Symlink, TMPDIR, Manifest & Hardened AST Exactness Guards (ALL 4 Entrypoints!):**
   - Every entrypoint (`verify_glennie_slot.py`, `independent_oracle.py`, `mutate_glennie_slot.py`, `verify_bundle.py`) MUST validate `--root` (and all bundle file paths) by walking and calling `os.lstat` on **EVERY component of the absolute, unresolved path** BEFORE `.resolve()` (rejecting symlinks on `--root`, any bundle file, AND any parent directory component!).
   - Reject `TMPDIR` pointing inside `--root` (check unresolved and resolved containment).
   - Read `SHA256SUMS.txt` in binary mode (`rb`) and reject CRLF (`\r\n`), trailing garbage, duplicate entries, or missing/extra bundle files; enforce exact 8-entry coverage (all files except `SHA256SUMS.txt`).
   - Hardened AST exactness scanner over ALL 4 `.py` files: reject `float`, `complex`, `Float` literals, `eval`, `exec`, `getattr`, `setattr`, `__import__`, `importlib`, `builtins` dynamic dispatch, `numpy`, `scipy`, `sympy`, `decimal`, `statistics`, and ANY `math` import/attribute outside exact integer ops (`isqrt`, `gcd`, `lcm`, `comb`, `perm`, `factorial`), even under import aliases (`import math as m`)!
   - Include live guard controls inside `verify_bundle.py` / `mutate_glennie_slot.py` testing: symlinked `--root`, **symlinked parent directory component**, symlinked bundle file, `TMPDIR`-inside-root, CRLF manifest, and AST violations (float literal, `eval`, aliased `math.sqrt`)!
4. **3-Mode Parity, RO Copy, `apros 0/0`, Zero Leaks:**
   - Run and verify:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
     ALL 3 modes MUST exit `0`, produce BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, and leave `sha256sum -c SHA256SUMS.txt` `8/8` OK!
   - Test read-only execution (`cp -a` to `/dev/shm/glennie_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/glennie_ro_test/verify_bundle.py --check`, then `chmod -R u+w` and `rm -rf /dev/shm/glennie_ro_test`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Zero `/home/` paths, zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `EXP-Q`, `R4`, `CS-`, `KG-`, `P0`/`P1`/`P2`), zero em/en dashes (`—`/`–`) or spaced `--` in prose, `PYCACHE=0`!
   - Keep `verify_bundle.py --check` runtime fast (target `< 25s` per mode so 3-mode check stays crisp!).

## Receipt Requirement
Write a concise `<= 22`-line receipt (exact theorems verified, polynomial/SOS/saturation summary, mutant/tamper/crash counts, guard controls, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_OCTONIONIC_GLENNIE_PKG_RECEIPT.md`
