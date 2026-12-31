# SOL-14 · Package Direct G1 Tensor-Compression Proof & Qutrit G1 Relaxation (Follow-Up to `math0#509`, All 5 Hardened R4 Rules)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact proof, theorem statement, and caveats (Section 5, lines 55-72, plus verification record):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact reference verification script (`qec()` checks in Section 5):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py`
3. Earlier merged study (`Foundation-0/math0#509`) — check `studies/` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/studies/` (find the QEC higher-distance study & its exact certificate files if needed for exact cross-reference/verification; keep this new bundle 100% self-contained!).
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_g1_compression_and_qutrit/`

## Mathematical Scope (Self-Contained, Rigorous, Zero Overclaims!)
Package and independently verify the **Direct Tensor-Compression Proof of the G1 PSD Relaxation for Qubits (`q=2`) and Qutrits (`q=3`)**:
1. **Moment & Symmetry Theorem (Binary `q=2` and Qutrit `q=3`):**
   - Put `D = q^n`, `rho = P/K` (`rho^2 = rho/K`), orthogonal Weyl basis `W_a` (`W_0 = I`, `W_{-a} = W_a^dagger`), `f(a) = Tr(rho W_a)`.
   - Real Gram matrix `G_{a,b} = Re Tr(rho (f(-a) W_a)^dagger (f(-b) W_b))`: prove PSD, diagonal and zero-column equal `|f(a)|^2`, row sums equal `(D/K)|f(a)|^2`, weight sums on diagonal equal `A_i`.
   - Simultaneous site-permutation and per-site nonzero-letter averaging preserves PSD, diagonal, zero column, and row sums; orbits are indexed by `(i, j, t, p)` with third weight `k = i + j - t - p`.
   - **Qubits (`q=2`):** odd `t-p` gives an imaginary Pauli product and zero real entry; on even `t-p` the three Paulis commute and cyclic relabelling `(a,b) -> (-b, a-b)` preserves the triple trace sign.
   - **Qutrits (`q=3`):** phase convention `W_a W_b = omega^{[a,b]/2} W_{a+b}` with alternating form `[.,.]` over `F_3`, real entry `Re{f(a) f(-b) f(b-a) omega^{-[a,b]/2}}`; cyclic relabelling `(a,b) -> (-b, a-b)` preserves `[a,b]` and bijects orbit sets preserving `t-p` (count of sites with 3 distinct letters among `0, a, b`). Verify the qutrit local transformation exhaustively across ALL **81** pairs `(a, b) in F_3^2 x F_3^2`, and explicitly prove/demonstrate why **odd `t-p` MUST NOT be zeroed for qutrits** (explicit non-vanishing odd `t-p` witness!).
   - State honestly that the permutation average need not be physically realized, extra group-law-sensitive constraints require separate justification, this proves a necessary condition only and claims **no new qutrit exclusion** (all binary numerical bounds from `#509` keep their honest `N0` attribution!).
2. **Direct Single-Site Tensor-Product Compression Proof (Eliminating Black-Box Block-Diagonalization Trust):**
   - Put `l = q^2 - 1` (`l=3` for qubits, `l=8` for qutrits), track `(i, j, t, p)` by `(x, y, z, e)`, single-site contraction `H = z(e + l - 1)/l`.
   - Prove directly from tensor products of contrast vectors `(e_1 - e_2)/sqrt(2l)`, antisymmetric pairs `(e_0 otimes u - u otimes e_0)/sqrt(2)`, and free sites `e_0 + x u` / `e_0 + y u` that block `(a, k)` has exact generating polynomial:
     `[x y z (e - 1) / l]^a * [x y (H - 1)]^{k - a} * [1 + x + y + x y H]^{n + a - 2k}`
     and orbit multiplicities `[1 + l (x + y + x y z (e + l - 1))]^n`.
   - Verify exact polynomial equality against direct explicit matrix construction on small `n` (`n = 1, 2, 3` for `q = 2` and `n = 1, 2` for `q = 3`), verifying PSD compression directly by exact rational arithmetic (`int` / `fractions.Fraction`)!
   - Also verify exact binary dual annihilation checks (and exact rational Schur/LDL PSD checks on the G1 blocks for representative binary & qutrit test lengths, plus explicit verification of the 81 qutrit pairs and odd `t-p` non-vanishing!).

## Deliverables & ALL 5 Hardened R4 Rules (Bake In From Step 1!)
1. **`verify_qec_g1.py`**:
   - Exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external dependencies).
   - Strictly READ-ONLY in default / `--check` mode (NEVER writes/touches certificates unless `--write` is passed; rejects `{}`/`null`/tampered/symlinked certificates via `lstat`!).
   - Recomputes EVERY polynomial expansion, all 81 qutrit pairs, direct small-`n` tensor-compression matrix equalities, exact rational PSD checks, and binary dual identities LIVE from scratch (ZERO typed-in lookup results!).
2. **`independent_oracle.py`**:
   - Genuinely independent zero-shared-code exact verifier (ZERO shared imports, ZERO copied helpers, genuinely distinct mathematical algorithms — e.g., direct explicit Weyl-operator matrix/algebraic multiplication over `Q(omega)` represented cleanly in `Z[omega]` / `Q[omega]` vs generating-function expansion, and independent Bareiss/Cholesky exact rational PSD check — recomputing every certificate value from scratch!).
3. **`mutate_qec_g1.py`**:
   - `>= 28` genuine semantic mathematical/logic mutations (NEVER editing assertions! Mutate `l = q^2 - 1`, `H` numerator/denominator, tensor-compression exponents `a`, `k-a`, `n+a-2k`, qutrit alternating form `[a,b]`, zeroing odd `t-p` for qutrits, binary/qutrit orbit multiplicity polynomial, dual annihilation check, PSD pivot sign, and separately test certificate tamper refusals!).
   - Report source-logic semantic kills SEPARATELY from certificate-tamper refusals; verify kills on **BOTH** `verify_qec_g1.py` AND `independent_oracle.py` (cannot pass with zero oracle kills!).
   - Structured crash accounting: unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, etc.) MUST NEVER count as semantic kills! Dynamically compute `crash_as_kill == 0` AND include explicit injected-exception crash-classifier controls.
4. **`verify_bundle.py`** (use clean public naming with zero internal tracking terms — supporting `--write`, `--check`, and `--root` working cleanly with BOTH relative and absolute `--root`!):
   - **`--check` MUST be 100% unconditionally READ-ONLY** (zero mtime/SHA changes; passes cleanly on a real `chmod -R a-w` `0444/0555` copy!).
   - **`--write` tamper refusal:** verify any existing receipt/manifest first and refuse to overwrite an inconsistent seal.
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` on primary verifier, independent oracle, and mutation suite.
   - Enforces COMPLETE file inventory in `SHA256SUMS.txt` (every regular file except `SHA256SUMS.txt` itself, AND rejects unlisted extra files, unlisted subdirectories, and dangling/unexpected symlinks at root or nested!) + canonical non-null `RECEIPT.json`.
   - Scans ALL Python ASTs for floats, bare `assert`, true division, negative powers; scans ALL files for host paths (`/home/`, `/Users/`, `/tmp/`, drive/UNC paths) and internal tracking tokens; computes refusal probe counts dynamically (making temp copies `chmod u+w` first if invoked from a `0444` RO tree!).
5. **`README.md` & `MANUSCRIPT.md`**:
   - Complete, self-contained, publication-grade mathematical manuscript with every step explicit, accurate literature attribution (Rains shadow/quantum weight enumerators, Munné–Nemec–Huber / Terwilliger G1 relaxation, Weyl–Heisenberg bases, and earlier `math0` higher-distance QEC study without internal IDs!), and completely honest scope (necessary condition only; no new qutrit exclusion claimed).
   - Strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
   - Verify:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
     exits 0 with **`0` failure(s), `0` warning(s)**!
6. **Seal & Verify (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B verify_bundle.py --write` -> exit 0.
   - `verify_bundle.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root`.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (blinded cross-family audit comes next).
7. Write a concise `<= 22`-line executive receipt (file inventory count, 3-mode stdout SHA256, primary+oracle source-logic mutant kill counts, separate tamper refusal count, `crash_as_kill=0`, `apros 0/0`, `0444` RO check, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QEC_G1_QUTRIT_PKG_RECEIPT.md`
