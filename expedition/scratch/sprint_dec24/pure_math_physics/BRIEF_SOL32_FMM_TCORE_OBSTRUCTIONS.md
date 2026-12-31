# Package Verified Bundle: Exact Tensor Obstructions in Fast Matrix Multiplication (Mixed Integral Orbit Cap `<= 12` and Elementary `Tcore` Rank-14 Obstruction over `F_2` and `Z`)

## Authoritative Inputs (Read In Full First!)
1. Primary proofs (§§3 and 4, lines 63–88):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Exact verifier scripts & replay ledger in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/`
   (Inspect `core.py`, `replay.sh`, `replays/new.log`, and any referenced primary Lean/repo source files cited in `PROOFS.md` §§3–4 so that EVERY tensor definition, orbit generator, byte-19 index, and matrix-multiplication slice is 100% self-contained and unambiguously defined in `MANUSCRIPT.md` and code — never leave opaque undefined names!)
3. Mandatory external writing skill (READ BEFORE WRITING `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle for `Foundation-0/math0` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fmm_integral_orbit_and_tcore_rank15_obstructions/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_fmm_obstructions.py`
4. `independent_oracle.py`
5. `mutate_fmm_obstructions.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact Arithmetic, Zero Floats!)
State EVERY object, tensor, orbit, basis, and index explicitly in `MANUSCRIPT.md` (zero dangling internal citations or unexplained labels!):
1. **Part I — Mixed Integral Orbit Cap (`<= 12` Terms) via Nine-Factor Trace Obstructions:**
   - Explicitly define the matrix multiplication tensor / integral rank-1 scheme orbit from `PROOFS.md` §3 and `core.py` (state the exact tensor, exact orbit/component structure, exact definition of mixed integral sets, and exact nine-factor trace invariants).
   - Prove and verify exhaustively in exact integer arithmetic (`int`/`fractions.Fraction` only) that in this orbit every mixed integral set has at most `12` terms, via the exact `384` AAB and `256` ABB nine-factor trace obstructions per component (plus exact explicit witness counts, maximal surviving sizes, and scope boundaries stated honestly!).
2. **Part II — Elementary `Tcore` Rank-14 Obstruction Raising the Short Lower Bound from `14` to `15` over `F_2` and `Z`:**
   - Explicitly define the `Tcore` tensor (its exact dimensions, slices/entries, and what "byte 19" / the targeted slice or basis vector is in clean standard mathematical notation!).
   - Prove and verify in exact `F_2` / integer linear algebra that no rank-`14` decomposition over `F_2` exists (hence also none over `Z` by reduction mod 2!), because every candidate first-factor linear subspace / slice selection at rank `14` forces annihilation of the explicit target coordinate (byte 19), contradicting non-vanishing on `Tcore`.
   - Clearly and honestly note scope: this elementary linear-algebraic obstruction raises the short self-contained lower bound from `14` to `15` over `F_2` and `Z`; clearly separate this elementary proof from any larger exhaustive computational search (e.g., rank `17` search if referenced in literature/companion work, without claiming to replay it!).

## Hardened Engineering & Verification Requirements (Pre-Bake ALL 5 Audit Rules!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - `independent_oracle.py` MUST NOT import from `verify_fmm_obstructions.py` or share any helper implementation!
   - Primary (`verify_fmm_obstructions.py`) and oracle (`independent_oracle.py`) must use genuinely independent mathematical algorithms (e.g., distinct `F_2` Gaussian elimination / rank / bitmask vs row-matrix algorithms, independent tensor contraction / trace-obstruction enumeration and component generators).
2. **Paired Mutation & Crash-Control Suite (`mutate_fmm_obstructions.py`):**
   - Run ALL source-logic mutations in **pure-math mode** (so mutants are killed by LIVE mathematical checks, NOT SHA-256 or certificate comparison!).
   - Pair `>= 24` semantic source-logic mutations across BOTH `verify_fmm_obstructions.py` and `independent_oracle.py` (covering real mathematical logic in both Part I and Part II — NO literal-arithmetic-only toy mutants!). `100%` kill rate, zero survivors!
   - Separate `>= 12` tampered `CERTIFICATES.json` cases refused by BOTH primary and oracle independently.
   - Dedicated `>= 12` crash controls covering `OSError`, `SyntaxError`, `NameError`, `TypeError`, `ZeroDivisionError`, `ImportError` across BOTH primary and oracle + certificate-stage crash separation, with `crash_as_kill` genuinely computed dynamically (NEVER a hardcoded constant!) and equal to `0`!
3. **Path, Symlink, TMPDIR, Manifest & Hardened AST Exactness Guards (ALL 4 Entrypoints!):**
   - Walk and `os.lstat` EVERY path component of the absolute, unresolved path BEFORE `.resolve()` in ALL 4 entrypoints (`verify_fmm_obstructions.py`, `independent_oracle.py`, `mutate_fmm_obstructions.py`, `verify_bundle.py`).
   - Validate `TMPDIR`/`TEMP`/`TMP` purely via unresolved + resolved containment checks WITHOUT writing a single byte inside `--root` even briefly!
   - Read `SHA256SUMS.txt` in binary mode (`rb`), rejecting CRLF (`\r\n`), duplicates, extra/missing files; enforce exact 8-entry coverage.
   - Hardened AST exactness scanner over ALL 4 `.py` files: strictly reject `float`, `complex`, `Float` literals, `eval`, `exec`, `compile`, `getattr`, `setattr`, `__import__`, `importlib`, `builtins`, `vars`, `globals`, `locals`, `__float__`, `numpy`, `scipy`, `sympy`, `decimal`, `statistics`, and ANY `math.*` outside exact integer ops (`isqrt`, `gcd`, `lcm`, `comb`, `perm`, `factorial`), including aliased imports!
   - Include live negative controls testing: symlinked `--root`, **symlinked parent directory component**, symlinked bundle file, `TMPDIR`-inside-root, CRLF manifest, and AST violations (float literal, `eval`, aliased `math.sqrt`, `getattr`).
   - Set coverage assertion floors in `verify_bundle.py` equal to the ACTUAL exact mutant/tamper/crash counts (no stale low floors!).
4. **3-Mode Parity, RO Copy, `apros 0/0`, Zero Leaks:**
   - Run and verify:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/fmm_m1.out 2> /dev/shm/fmm_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/fmm_m2.out 2> /dev/shm/fmm_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/fmm_m3.out 2> /dev/shm/fmm_m3.err`
     - ALL 3 exit `0`, BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/fmm_m*.{out,err}`.
   - Test read-only execution (`cp -a` to `/dev/shm/fmm_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/fmm_ro_test/verify_bundle.py --check`, verify exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w && rm -rf /dev/shm/fmm_ro_test`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Zero `/home/` paths, zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `EXP-Q`, `R4`, `CS-`, `KG-`, `P0`/`P1`/`P2`), zero em/en dashes (`—`/`–`) or spaced `--` in prose, `PYCACHE=0`!
   - Target `< 25s` per `--check` run!

## Receipt Requirement
Write a concise `<= 22`-line receipt (exact theorems verified, Part I & Part II counts, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FMM_TCORE_OBSTRUCTIONS_PKG_RECEIPT.md`
