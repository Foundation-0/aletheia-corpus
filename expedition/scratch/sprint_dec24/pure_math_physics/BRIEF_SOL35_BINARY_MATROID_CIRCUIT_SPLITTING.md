# Package Verified Bundle: Binary Matroid Circuit-Splitting Inequality Without Size Restriction in All Ranks

## Authoritative Inputs (Read In Full First!)
1. Primary proof (§3, lines 30–37):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact verifier reference (§3):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py` (inspect the SOP-27 / binary matroid section in full so EVERY definition — claw/independent flat, $b_k$, $\Phi$, the inequality `(C)`, and the verifier's finite cases — is 100% faithfully captured!)
3. Mandatory external writing skill (READ BEFORE WRITING `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle for `Foundation-0/math0` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_matroid_circuit_splitting_inequality/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_matroid_splitting.py`
4. `independent_oracle.py`
5. `mutate_matroid_splitting.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact Arithmetic, Zero Floats!)
CRITICAL CLARITY RULE: Do NOT use internal labels like `SOP-27` or undefined `"proposed (C)"`! State EVERY mathematical definition, notation, and the exact theorem statement cleanly in standard binary-matroid / linear-code / $\mathbb{F}_2$-vector-configuration language in `MANUSCRIPT.md` and `README.md`!
1. **Exact Objects & Definitions:**
   - A simple binary matroid $S$ of rank $r$ represented as a subset of distinct nonzero vectors in $\mathbb{F}_2^r$ spanning $\mathbb{F}_2^r$.
   - Independent flat (maximum size $s$, i.e., maximum size of a flat whose points are linearly independent over $\mathbb{F}_2$).
   - The $k$-dependency-span deficit $b_k(S)$ = $|S| - \dim_{\mathbb{F}_2}(\mathrm{span}\{\text{dependencies of support size } \le k\})$ (verify exact definition from `verify_batch4_secondlook.py`!).
   - The exact inequality functional $\Phi$ (matching `verify_batch4_secondlook.py` and §3 exactly, removing any arbitrary point-count restriction in the generation step!).
2. **All-Rank Circuit-Splitting Proof (No Size Restriction):**
   - Prove completely in `MANUSCRIPT.md`: for EVERY simple binary matroid $S$ of rank $r$ with maximum independent flat size $s$, the circuit-splitting step holds in ALL ranks $r$ without any restriction on $|S|$ (including the $|S| = 3r$ and general $|S|$ regimes, showing how every circuit of size $> k$ splits over $\mathbb{F}_2$ / spans via smaller circuits or drops the independent-flat size, giving the exact lower bound on $b_k$ and $\Phi \ge r(r - 1 - s)$ whenever the RHS is nonnegative, and automatic when negative!).
   - Also clearly document and verify any non-binary / small-rank boundary witnesses, sharpness cases (e.g., projective spaces $PG(r-1, 2)$, affine spaces $AG(r-1, 2)$, graphic matroids $M(K_n)$, Fano matroid $F_7$, and exact boundary configurations where equality or near-equality occurs), AND explicitly test the non-binary contrast (e.g. uniform matroid $U_{2,4}$ over $\mathbb{F}_3$ or ternary configurations if relevant) if checked in `verify_batch4_secondlook.py`!
3. **Exhaustive Exact Finite-Rank & Structured Verification:**
   - Exhaustively verify EVERY isomorphism class / concrete representative family in small ranks (`r = 2, 3, 4`, e.g., ALL subsets of $\mathbb{F}_2^3 \setminus \{0\}$ of rank 3 and large structured/extremal/random-seeded deterministic families in ranks `r = 4, 5, 6` including $PG(r-1,2)$, $AG(r-1,2)$, $M(K_5), M(K_6)$, $F_7$, $F_7^*$, Reed–Muller/punctured codes, and explicit high-cardinality $|S| \ge 3r$ configurations!).
   - Verify EVERY step of the circuit-splitting lemma directly on explicit $\mathbb{F}_2$-linear dependency spaces (exact Gaussian elimination over $\mathbb{F}_2$, exact flat enumeration, exact $\Phi$ evaluation).

## Hardened Engineering & Verification Requirements (Pre-Bake ALL 5 Audit Rules!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - `independent_oracle.py` MUST NOT import from `verify_matroid_splitting.py` or share any helper implementation!
   - Primary (`verify_matroid_splitting.py`) computes dependency-span ranks via bitmask row-reduction over $\mathbb{F}_2$ and flat/circuit generation directly from vector sets.
   - Independent oracle (`independent_oracle.py`) computes matroid flats via hyperplane intersections / dual codewords (`H^\perp`), computes circuit spans via independent matrix RREF over `list[list[int]]` mod 2, and independently checks $s$, $b_k$, $\Phi$, and every witness certificate!
2. **Paired Mutation & Crash-Control Suite (`mutate_matroid_splitting.py`):**
   - Run ALL source-logic mutations in **pure-math mode** (killed by LIVE mathematical checks, NOT SHA-256 or certificate comparison!).
   - Pair `>= 24` semantic source-logic mutations across BOTH `verify_matroid_splitting.py` and `independent_oracle.py` (real math logic mutations only — NO literal-arithmetic-only toy mutants!). `100%` kill rate, zero survivors!
   - Separate `>= 12` tampered `CERTIFICATES.json` cases refused by BOTH primary and oracle independently (with per-engine rejection reasons + clean round-trip acceptance control!).
   - Dedicated `>= 12` crash controls (`OSError`, `SyntaxError`, `NameError`, `TypeError`, `ZeroDivisionError`, `ImportError` across BOTH primary and oracle + certificate-stage crash separation), with `crash_as_kill` genuinely measured dynamically (NEVER hardcoded!) and equal to `0`!
3. **Path, Symlink, TMPDIR, Manifest & Hardened AST Exactness Guards (ALL 4 Entrypoints!):**
   - Walk and `os.lstat` EVERY path component of the absolute, unresolved path BEFORE `.resolve()` in ALL 4 entrypoints (`verify_matroid_splitting.py`, `independent_oracle.py`, `mutate_matroid_splitting.py`, `verify_bundle.py`).
   - Validate `TMPDIR`/`TEMP`/`TMP` purely via unresolved + resolved containment checks WITHOUT writing a single byte inside `--root` even briefly!
   - Read `SHA256SUMS.txt` in binary mode (`rb`), rejecting CRLF (`\r\n`), duplicates, missing/extra files; enforce exact 8-entry coverage.
   - Allowlist-based AST exactness scanner over ALL 4 `.py` files: allow `math` ONLY via `from math import isqrt/gcd/lcm/comb/perm/factorial`, ban `import math`/aliases/star imports, `float`/`complex`/float literals/`eval`/`exec`/`compile`/`getattr`/`setattr`/`__import__`/`importlib`/`builtins`/`vars`/`globals`/`locals`/`__float__`/`numpy`/`scipy`/`sympy`/`decimal`/`statistics`, require exact `parse_float`/`parse_constant` on `json.loads`, AND include live negative controls for EVERY blocked pattern plus symlinked root, symlinked ancestor, symlinked file, `TMPDIR`-inside-root, and CRLF manifest!
   - Set coverage assertion floors in `verify_bundle.py` equal to the ACTUAL exact counts!
4. **3-Mode Parity, RO Copy, `apros 0/0`, Zero Leaks:**
   - Run and verify:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/mat_m1.out 2> /dev/shm/mat_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/mat_m2.out 2> /dev/shm/mat_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/mat_m3.out 2> /dev/shm/mat_m3.err`
     - ALL 3 exit `0`, BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/mat_m*.{out,err}`.
   - Test read-only execution (`cp -a` to `/dev/shm/mat_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/mat_ro_test/verify_bundle.py --check`, verify exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w && rm -rf /dev/shm/mat_ro_test`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Zero `/home/` paths, zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `EXP-Q`, `R4`, `CS-`, `KG-`, `P0`/`P1`/`P2`), zero em/en dashes (`—`/`–`) or spaced `--` in prose, `PYCACHE=0`!
   - Target `< 20s` per `--check` run!

## Receipt Requirement
Write a concise `<= 22`-line receipt (exact theorems verified, finite/structured rank counts, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/BINARY_MATROID_SPLITTING_PKG_RECEIPT.md`
