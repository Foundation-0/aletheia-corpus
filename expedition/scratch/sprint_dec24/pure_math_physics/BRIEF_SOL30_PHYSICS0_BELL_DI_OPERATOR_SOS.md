# SOL-30 · Package Exact Noncommutative Operator SOS Certificate for the Device-Independent Guessing Curve (`Foundation-0/physics0`)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact noncommutative operator SOS derivation, equality-achieving quantum realization, and replay references (Section 7, lines 89-100):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact reference scripts & logs in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/`
   (and follow any exact source directory/receipt paths cited in Section 7 read-only to ensure 100% faithful notation, definitions, and Hardy/DI objective context — keep this new bundle 100% self-contained with zero internal tracking IDs!)
3. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_bell_di_operator_sos_curve/`

## Mathematical & Physical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Part I — Single Exact Noncommutative Operator SOS Identity for the Entire Known DI Guessing Curve:**
   - Setup: two-party binary-outcome Bell scenario with involutions $a, b$ (Alice, $a^2 = b^2 = I$), $c, d$ (Bob, $c^2 = d^2 = I$), and commuting Eve involution $g = 2E - I$ ($g^2 = I$, $[g, x] = 0$ for all $x \in \{a,b,c,d\}$; Alice and Bob operators commute across parties while order within each party is strictly preserved!).
   - Define exact operators $R$, $X$, $Y$ (read Section 7 and its replay script in `astra94_opus55_batch4/` carefully to get the exact definitions of $R$, $X$, $Y$, $u$, and the exact positivity factorization of $1 - X^2$!).
   - Prove rigorously in the free product algebra $\langle a, b \mid a^2=b^2=I\rangle \otimes \langle c, d \mid c^2=d^2=I\rangle \otimes \langle g \mid g^2=I\rangle$ (collecting reduced words by party while retaining exact noncommutative order within each party and cancelling ONLY adjacent equal involutions!):
     $$(1 + u)^2 - R^2 = X^2(1 - u)^2 + (1 - X^2)(Y - u)^2$$
     together with exact algebraic verification that $[X, Y] = 0$ and $1 - X^2$ is an exact sum of Hermitian squares (specifically verifying the exact decomposition of $1 - X^2$, e.g., $-\frac{1}{4}[a,b]^2$ or equivalent from Section 7, confirming $1 - X^2 = Z^\dagger Z \ge 0$ in exact operator algebra!).
   - Deduce the exact closed-form upper bound on the device-independent guessing probability across the ENTIRE parameter curve in one analytic proof (showing explicitly how this single exact algebraic identity certifies every rational point along the curve without needing separate numerical SDP solutions at each parameter value!).
2. **Part II — Exact Quantum Realization Proving Tightness (Equality Saturation):**
   - Construct the exact two-qubit state $|\psi_\theta\rangle = \cos\theta|00\rangle + \sin\theta|11\rangle$ (parameterized algebraically over exact Pythagorean/rational triples $\cos 2\theta = x = (1-t^2)/(1+t^2)$, $\sin 2\theta = z = 2t/(1+t^2)$ with $h = \sqrt{1+z^2}$ — using exact algebraic rational triples where $1 + z^2 = h^2$ is an exact rational square, OR exact algebraic number field arithmetic $\mathbb{Q}(\sqrt{D})$ with zero `float`!), with $a = Z$, $b = X$, $c, d = (Z \pm z X)/h$, $g = I$.
   - Prove in exact rational / algebraic arithmetic (zero floating point!):
     - $a^2 = b^2 = c^2 = d^2 = g^2 = I$ (exact $4\times 4$ matrix verification!),
     - Exact expectation values $\langle \psi_\theta | \cdot | \psi_\theta \rangle$ attain exact equality on the guessing curve across an explicit family of exact rational parameter points!
3. **Part III — Exact Hardy-Restriction & Projector-Annihilation Structural Check:**
   - Also include and verify cleanly the exact expectation-zero projector annihilation observation noted in Section 7 (an expectation-zero projector $C$ annihilates the state vector, $C|\psi\rangle = 0$, proving exact zero cross-terms in the Hardy-restricted Gram matrix), verified on exact rational/algebraic witness states!
   - Keep prior-art citations honest (Pironio et al. 2010, Acín–Massar–Pironio 2012, Navascués–Pironio–Acín NPA hierarchy, Hardy 1993) and scope crystal-clear.

## Mandatory Verification Architecture & Hygiene Standards (ALL 5 Hardened Rules!)
Build 9 clean public files (NO internal tracking names like `sol30`, `astra94`, `opus50`, `r4`, `lpi` in filenames, code, or prose!):
1. `README.md` — concise, factual overview in Raz's prose (`apros`, zero em/en dashes, zero spaced `--`, zero internal IDs, zero model/CLI names, zero `/home/` paths).
2. `MANUSCRIPT.md` — full self-contained mathematical-physics exposition: free-product involutive algebra definitions, exact SOS operator identity proof, commutation $[X,Y]=0$ and $1 - X^2 = Z^\dagger Z \ge 0$ proof, exact DI guessing-curve deduction, exact quantum equality-saturation family over exact rational triples, Hardy projector-annihilation lemma, and honest prior-art/scope notes.
3. `verify_bell_sos.py` — independent primary exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY): implements exact noncommutative free-product word reduction & polynomial algebra over $\mathbb{Q}[u]$ (verifying the full symbolic identity $(1+u)^2 - R^2 - X^2(1-u)^2 - (1-X^2)(Y-u)^2 = 0$, $[X,Y]=0$, and $1 - X^2 = Z^\dagger Z$ symbolically in exact rational coefficients!), exact $4\times 4$ matrix realization checks over exact Pythagorean/rational points, and `--pure-math` mode (skips stored-digest shortcuts so source mutants MUST die mathematically!).
4. `independent_oracle.py` — ZERO-shared-code independent oracle verifying the same noncommutative operator identity via an independent representation (e.g., exact universal $2\times 2$ Jordan-block / dihedral matrix representation for two involutions per party + independent symbolic monomial expansion over distinct data structures + exact rational state-vector expectation check), cross-checking `CERTIFICATES.json`.
5. `mutate_bell_sos.py` — adversarial mutation & crash-control harness:
   - `semantic_mutants`: `>= 28` paired source-logic mutations (half targeting primary, half targeting oracle — e.g., treating Alice's $a, b$ as commuting!, dropping involution reduction $a^2=I$, flipping a sign in $R, X, Y$, breaking $(1+u)^2 - R^2$, replacing $1-X^2$ with a non-SOS expression, breaking $[X,Y]=0$, perturbing the quantum realization angles $c, d$ so $c^2 \ne I$ or equality fails, breaking Hardy projector annihilation, etc.) — EVERY mutant MUST die via live mathematical rejection in `--pure-math` / oracle math mode (NOT stored-digest diffs!), verified in BOTH engines.
   - `certificate_mutants`: `>= 10` certificate tampering cases refused cleanly by BOTH engines, strictly separated from `semantic_mutants`.
   - `crash_controls`: `OSError` plus 5 distinct exception classes (`ValueError`, `KeyError`, `ZeroDivisionError`, `TypeError`, `RuntimeError`) — `>= 12` injections inside active guarded mathematical code, confirming `crash_as_kill == 0`!
   - AST exactness scan rejecting `float`, `float()`, `int / int`, `int ** negative`, `math.sqrt`, `math.cos`, `math.sin`, `math.exp`, `math.log`, `decimal`, `numpy`, `scipy`, `eval`, `getattr`, `exec`/`compile` outside mutator, plus built-in self-test controls!
6. `verify_bundle.py` — master CLI (`--write` / `--check`, `--root`), enforcing:
   - `os.lstat` symlinked `--root` (and parent path components!) rejection BEFORE `.resolve()` in ALL entrypoints.
   - `TMPDIR`-inside-root refusal, unlisted files/dirs and listed/unlisted dangling symlink refusal, binary `read_bytes` CRLF manifest & payload rejection.
   - Python >= 3.10 and POSIX guard, clean exit codes, zero internal tracking-prefix lists embedded inside public `.py` files!
7. `CERTIFICATES.json` — compact exact integer/rational certificates (symbolic operator word expansions, exact Pythagorean/rational quantum-saturation witness table, Hardy projector witness, zero floats).
8. `BUNDLE_RECEIPT.json` — deterministic summary receipt generated by `--write` and strictly verified by `--check`.
9. `SHA256SUMS.txt` — exact SHA-256 of the other 8 files (`sha256sum -c SHA256SUMS.txt` -> `8/8 OK`).

## Mandatory Final Checks (Run ALL Before Writing Receipt)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
  -> ALL 3 modes MUST exit `0` with identical stdout SHA-256, empty stderr, and unchanged files!
- Test read-only copy (`chmod 0444` files, `0555` dir in `/dev/shm`), confirm `--check` passes with absolute and relative `--root`, then delete the temporary copy!
- `sha256sum -c SHA256SUMS.txt` (`8/8 OK`).
- `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST exit `0` with `0` failures and `0` warnings!
- Confirm zero `/home/` paths and zero internal tracking IDs in ALL 9 files.

Write a concise `<= 22`-line verification receipt (file inventory, exact symbolic SOS identity & quantum saturation summary, mutant/cert/crash counts, 3-mode stdout SHA-256, `8/8` SHA, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_BELL_DI_SOS_PKG_RECEIPT.md`
