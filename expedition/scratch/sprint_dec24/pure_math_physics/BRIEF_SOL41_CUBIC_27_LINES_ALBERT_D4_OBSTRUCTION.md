# Package Sealed Study: 27 Lines of a Cubic Surface, Split Albert Cubic Norm, and Explicit 16-Equation D4 Obstruction to Signed W(E6) Lifting

## Authoritative Inputs (Read In Full First!)
1. Primary mathematical derivation & exact obstruction certificate (§7 "From the 27 geometric lines to the Albert norm"):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/opus77_kdv_shtuka_cubics/OPUS77_KDV_SHTUKA_CUBICS_SYNTHESIS.md`
2. Reference exact verifier (`verify_kdv_shtuka_cubics.py`, 27-line Picard/Albert/$W(E_6)$/$D_4$ sections):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/opus77_kdv_shtuka_cubics/verify_kdv_shtuka_cubics.py`
3. Mandatory external writing skill (READ BEFORE writing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Build a completely self-contained, public, 9-file sealed study bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/cubic_surface_27_lines_albert_d4_lifting_obstruction/`

Exact 9 files (NO extra files, NO `__pycache__`, NO `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_cubic_albert_d4.py` (primary verifier)
4. `independent_oracle.py` (zero-shared-code independent oracle)
5. `mutate_cubic_albert_d4.py` (strictly paired semantic mutation + certificate-tamper + dynamic crash-accounting suite)
6. `verify_bundle.py` (self-contained bundle verifier & resealer supporting `--root <dir> --check` and `--root <dir> --seal`)
7. `CERTIFICATES.json` (canonical exact integer/rational certificates — zero JSON floats)
8. `BUNDLE_RECEIPT.json` (sealed runtime receipt — zero hardcoded constant metrics; real measured runtime & counts)
9. `SHA256SUMS.txt` (LF-only SHA-256 manifest of the 8 other files)

## Mathematical Content (Exact, Zero Overclaiming, Honest Classical Attribution!)
Provide exact proofs and zero-float independent verification of four tightly linked exact results connecting the 27 lines of a smooth cubic surface, the split Albert cubic $N(J_3(\mathbb{O}_s))$, and the non-splitting of signed Weyl-group lifts:
1. **27 Lines & $W(E_6)$ Combinatorics from First Principles:**
   - Construct the Picard intersection form on $\mathrm{Pic}(X) \cong \mathbb{Z}^{1,6}$ ($H^2 = 1$, $E_i^2 = -1$), enumerate all 27 $(-1)$-curves ($E_i, Q_i, L_{ij}$), verify `135` incidence edges (degree `10`), `216` skew edges (degree `16`), `45` tritangent planes (triangles), `72` sixes, `36` double sixes, `72` $E_6$ roots, $|W(E_6)| = 51,840$, and index-2 even subgroup $|W(E_6)^+| = 25,920$.
2. **Exact Picard-to-Split-Albert Norm Correspondence & Stabilizer Lie Dimensions:**
   - Construct the split octonion algebra $\mathbb{O}_s$ (explicit Zorn vector-matrix / basis multiplication table over $\mathbb{Z}$) and the 27-dimensional split Albert cubic form $N(x) = \det(J_3(\mathbb{O}_s))$ explicitly from first principles (45 monomial terms with exact $\pm 1$ signs).
   - Verify the explicit bijection from the 27 Picard lines to the 27 split Albert basis slots sends all `45` tritangent triangles bijectively onto the `45` monomials of the split Albert cubic!
   - Compute directly over $\mathbb{Q}$ (exact rational linear algebra on $\mathfrak{gl}_{27}(\mathbb{Q})$ annihilating the cubic $N$ via Euler/directional derivatives) the Lie algebra dimensions of the norm-preserving group and vector/covector stabilizers: $\dim \mathfrak{e}_6 = 78$, $\dim \mathrm{Stab}(D_1+D_2+D_3) = 52$ ($\mathfrak{f}_4$), $\dim \mathrm{Stab}(D_1) = 61$ ($\mathfrak{so}_{10} \oplus \mathbb{Q}^{16}$), $\dim \mathrm{Stab}(D_1+D_2) = 52$ — explicitly noting these are vector/covector stabilizers, not projective line stabilizers!
3. **Individual Signed Reflection Liftability vs. Global 16-Equation $D_4$ Parity Obstruction:**
   - For each simple reflection $s_i \in W(E_6)$ ($i = 0, \dots, 5$), show that the raw permutation disagrees on exactly `12` of the `45` Albert cubic signs, AND construct an explicit individual signed lift $e_u \mapsto (-1)^{b_{iu}} e_{s_i(u)}$ that preserves the Albert cubic AND squares to the identity!
   - Form the full $\mathbb{F}_2$ linear system over all `162 = 6 × 27` sign bits enforcing cubic-sign preservation $P(i,t)$ and Coxeter/braid relations $R(i,j,u)$: prove coefficient rank `156` vs augmented rank `157` (inconsistent!).
   - Prove that **every proper subset of simple generators of size $\le 3$ is consistent** (including every $A_1, A_2, A_3$ subsystem), and the **unique minimal inconsistent subset is the $D_4$ subsystem `(1, 2, 3, 5)`** (coefficient rank `102`, augmented rank `103`)!
   - Derive and independently verify the **explicit 16-equation XOR certificate** (8 cubic equations $P(i,t)$ + 8 Coxeter equations $R(i,j,u)$) where every variable appears an EVEN number of times and the RHS sums to `1 (mod 2)`!
4. **Index-2 Even Subgroup $W(E_6)^+$ Obstruction & Complex Diagonal Torus Check:**
   - Show that restricting to the index-2 even subgroup $W(E_6)^+$ (generated by pairwise products $s_i s_j$) STILL fails simultaneous signed lifting (`rank 129 vs 130` over $\mathbb{F}_2$, with an explicit minimal XOR certificate verified by both engines!).
   - Prove the complex diagonal torus remark cleanly (diagonal torus preserving the 45 Albert monomials cannot absorb the $D_4$ sign obstruction over $\mathbb{C}$ either — grounding this honestly as an explicit finite combinatorial certificate for the classical non-splitting theorem of Adams–He, Thm. 4.16, arXiv:1608.00510, alongside Manin *Cubic Forms* and Jacobson *Exceptional Lie Algebras* — zero novelty overclaiming!).

## Two Zero-Shared-Code Exact Engines
Define "primary verifier" and "independent oracle" clearly on first use in `README.md` and `MANUSCRIPT.md`.
- **Primary verifier (`verify_cubic_albert_d4.py`):** Builds Picard lattice $\mathbb{Z}^{1,6}$, Zorn split octonions $\mathbb{O}_s$, Albert cubic 45-term expansion, exact $\mathbb{Q}$ tangent/stabilizer rank computation via Fraction Gaussian elimination, exact $\mathbb{F}_2$ bitmask row-reduction for $W(E_6)$, all proper subsets, the $D_4$ `(1,2,3,5)` subsystem, the 16-equation XOR certificate, and the $W(E_6)^+$ even-subgroup system.
- **Independent oracle (`independent_oracle.py`):** Zero shared code or helpers! Constructs the 27-line intersection graph via an independent Schläfli double-six model ($a_i, b_i, c_{ij}$), constructs the split Albert cubic via an independent explicit Cayley–Dickson / split-octonion structure-constant table (NO Zorn matrix helper copied from primary!), verifies all 45 monomials and bijection independently, computes the exact stabilizer Lie dimensions over $\mathbb{Q}$ via independent sparse-row pivot elimination over `Fraction` (or modular primes + exact rational nullspace check — strictly exact over $\mathbb{Q}$!), checks all 16 XOR equations directly by parity histogram AND independently solves the $\mathbb{F}_2$ systems over explicit integer 0/1 row lists (NO bitmask helper copied from primary!), and independently constructs and verifies the `W(E_6)^+` obstruction!

## Strict Hardening Requirements (Zero Known Audit Pitfalls!)
1. **100% Exact `int` & `from fractions import Fraction` ONLY:**
   - **NO `ast.Pow` or `pow`** anywhere in bundle Python files (use shifts `1 << k` or explicit products!).
   - **Only `from fractions import Fraction`** (ban `import fractions`!), ban `truediv` (only `Fraction(a, b)` for rational division, or explicit integer arithmetic!), ban `float`, `complex`, `round`, `Decimal`, `eval`, `exec`, `getattr`, `__import__`, float-producing `os.stat` attrs, and chained module re-export bypasses.
   - **Ban float parsing in `json.loads`:** pass `parse_float=reject_float` everywhere JSON is loaded, enforce this in the AST scanner, AND include a live negative control in `verify_bundle.py` for EVERY closed AST/float/JSON bypass!
2. **Paired Mutations + Cert Tampers + Dynamic Crash Accounting (`mutate_cubic_albert_d4.py`):**
   - At least 16 strictly paired source-logic mutations (32+ total) where EVERY `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical fault (e.g. flipped Albert cubic sign, broken Zorn/Cayley–Dickson sign, wrong $E_6$ intersection form, omitted $D_4$ generator, dropped Coxeter braid relation, corrupted XOR parity RHS, altered stabilizer target, etc.), ALL rejected by live mathematical checks in pure-math mode (separate from cert-tamper refusals!).
   - At least 16 certificate-tamper controls rejected by BOTH engines (strict UTF-8, no BOM).
   - Dynamic crash controls covering ALL 6+ exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`, and `SyntaxError` via runtime `raise SyntaxError("control")` inside the math probe function confirming execution genuinely reached the math stage!) at BOTH math stage AND certificate stage across BOTH engines (28 crash controls!), confirming `crash_as_kill == 0` AND verifying via a live self-check that wrongly scoring a crash as a rejection produces `crash_as_kill > 0` and fails!
3. **Self-Contained `verify_bundle.py`:**
   - **NO private/internal label deny-list** in public `verify_bundle.py` (keep only generic hygiene: reject absolute host user-home paths and NUL/control bytes).
   - Pure-path `TMPDIR`/`TEMP`/`TMP` containment guard NEVER creating any file inside `--root`, with a live negative control verifying zero created files.
   - Unresolved-component `os.lstat` walk on `--root`, ancestors, and all bundle files independently in ALL 4 entrypoints.
   - Clean distinct exit codes/labels (`10` `MATH-REJECT`, `11` `CERT-REJECT`, `12` `GUARD-REJECT`, `13` `TIMEOUT`), generous timeouts (`120s` child / `600s` outer) with kill/reap on timeout, real `-O` parity checked inside `verify_bundle.py`, binary CRLF + digest-mismatch + malformed-line manifest controls, and ZERO hardcoded constant receipt metrics!
4. **Prose (`apros`), Hygiene & 3-Mode + RO Replay:**
   - Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY of the 9 files.
   - `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
   - Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt`, then run ALL 3 modes AFTER final reseal:
     - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check`
     - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
     - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
     All 3 must exit `0`, empty stderr, byte-identical stdout, fast runtime (target `< 25s` per mode!).
   - Test a fresh `0444/0555` RO copy in `/dev/shm/ro_test_cubic_albert_d4` matching exact stdout SHA-256 and empty stderr, then clean up (`chmod -R u+w /dev/shm/ro_test_cubic_albert_d4 && rm -rf /dev/shm/ro_test_cubic_albert_d4`).
   - Write a concise `<= 22`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CUBIC_ALBERT_D4_PKG_RECEIPT.md`
