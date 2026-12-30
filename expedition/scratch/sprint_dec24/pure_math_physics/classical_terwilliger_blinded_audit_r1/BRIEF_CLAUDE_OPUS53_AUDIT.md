ALETHEIA-SCOPE: pure-lean

# Blinded Zero-Shared-Code Mathematical & Adversarial Audit: Classical Coding Theory Exact-Rational Terwilliger SDP Suite

## Target Snapshot (READ-ONLY — DO NOT MODIFY)
- Blinded candidate snapshot: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/classical_terwilliger_blinded_r1/`
- Your working & output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/classical_terwilliger_blinded_audit_r1/`

Do NOT access any external directories outside this snapshot and your working directory. Do NOT modify any file inside the read-only snapshot.

---

## Audit Mandate (Adversarial Multi-Basis Verification — Law 3 & Law 4)
You are auditing a candidate release claiming `101` exact-rational upper-bound certificates across `71` classical coding parameter sets (binary Hamming `A(n,d)`, Johnson constant-weight `A(n,d,w)`, ternary `A_3(n,d)`, and quaternary `A_4(n,d)`), `53` distinct integer improvements over Delsarte LP, `20` sharp code witnesses, `4,828` dual PSD blocks, and an independent disproof of three proposed distance-6 equalities, all tagged `N0`.

Perform a complete, ruthless, zero-shared-code verification in your working directory:

### 1. Snapshot Integrity & Candidate Suite Execution
1. Run `sha256sum -c SHA256SUMS` inside the read-only snapshot (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`).
2. Copy NOTHING into the snapshot; execute the candidate's own scripts against the snapshot (`verify_classical_terwilliger.py`, `independent_recheck.py`, `mutate_classical_terwilliger.py`, `run_r4.py` — or run from your working directory pointing to the snapshot if needed, without writing inside the RO snapshot) and verify exit codes, `0` stderr, `3x R4` byte-identical stdout, and zero float usage in both candidate checkers (inspect AST for `float`, `math.sqrt`, `numpy`, `scipy`, bare `assert`).

### 2. Zero-Shared-Code First-Principles Re-Derivation (`blinded_recheck_classical_terwilliger.py`)
Write a completely independent, pure-stdlib Python (`int` / `fractions.Fraction` only, `0` floats, `0` imports from the snapshot!) verifier from mathematical first principles:
1. **First-Principles Terwilliger Block Algebra:** Independently derive the exact integer / rational block-diagonalization matrices for:
   - Binary Hamming scheme $H(n, 2)$ (Schrijver 2005 three-point Terwilliger algebra),
   - Binary Johnson scheme $J(n, w)$ (Schrijver 2005 constant-weight three-point Terwilliger algebra),
   - Nonbinary Hamming scheme $H(n, q)$ for $q = 3, 4$ (Gijswijt-Schrijver-Tanaka 2006 three-point Terwilliger algebra, tracking the $h$-invariant of coordinates with 3 distinct symbols).
   Confirm that the candidate's block entries match your independent derivation on EVERY single block across ALL `101` certificates!
2. **Exact-Rational Dual Feasibility & Exact LDL^T / Schur PSD:** Independently verify every single one of the `4,828` dual PSD blocks across all `101` certificates (checking symmetry, exact rational pivot decomposition / zero-pivot null-space compatibility so no hidden nonzero Schur row slips through, nonnegativity of linear multipliers, exact pair/triple constraint accounting, and exact objective ceiling $\lfloor U \rfloor$).
3. **Additional Cuts & Odd-Cardinality Steps:** Independently audit the mathematical soundness of EVERY strengthened certificate (local degree/triple cuts, odd-cardinality parity step such as $A(17,6) \le 340$, etc.) to guarantee zero vacuous or unsound inequalities!
4. **Delsarte LP Primal-Dual Exactness & Sharp Code Witnesses:** Independently verify exact rational primal-dual Delsarte LP optimality on all `71` base parameter sets, and verify EVERY single one of the `13,747` witness codewords across all `20` sharp witnesses (alphabet, length, constant weight if Johnson, pairwise minimum distance $\ge d$, exact cardinality matching $\lfloor U \rfloor$).
5. **Distance-6 Disproof Audit:** Independently check the claimed mod-$p$ quadratic-residue coloring lower bounds (`142, 464, 875`) for the three distance-6 constant-weight cases (`A(22,6,6)`, `A(23,6,7)`, `A(24,6,8)`).

### 3. Adversarial Attack & Code-Hardening Probes (`blinded_adversarial_probes.py`)
Inspect both candidate verifiers (`verify_classical_terwilliger.py` and `independent_recheck.py`) line by line and run a comprehensive adversarial attack suite on temporary copies inside your working directory testing:
- Regex anchor bypasses (`re.match` + trailing `\n`, `"-0\n"`),
- Strict JSON parsing edge cases (lone UTF-16 surrogates, duplicate keys, booleans accepted as integers `True`/`False`, floats/NaN/Inf),
- Manifest / statement binding escapes (swapping statement vs certificate payload, weakening bound $U$ with valid dual, omitting a certificate),
- Zero-pivot PSD tampers leaving a nonzero Schur complement row,
- Unsound cut multipliers, duplicate codewords, wrong-alphabet symbols, unclosed file handles, bare `assert`s.

### 4. Prior-Art & Scope Audit (`PRIOR_ART_CLASSICAL_CODES.md`)
Audit the novelty tags (`N0` across all `101` certificates) and the cited comparisons against Brouwer (`B2`/`BJ`/`B3`/`B4`), Schrijver, Gijswijt-Schrijver-Tanaka, Polak, and the Dec 2026 nonbinary releases. Flag any misstatement or unsupported claim.

### 5. Deliverables
1. `blinded_recheck_classical_terwilliger.py` (run with `3x R4` parity: `-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) + JSON report.
2. `blinded_adversarial_probes.py` + JSON results showing exact rejected vs accepted probes.
3. If any verifier hardening bugs or edge-case bypasses exist, produce a clean unified diff patch `candidate_hardening.patch` relative to the snapshot root (and verify on a temporary patched copy inside your working directory that all adversarial probes drop to `0` escapes while all `101` certificates still pass!).
4. **`BLINDED_AUDIT_VERDICT.md`** stating an unambiguous verdict (`PASS`, `PASS_WITH_FIXES`, or `FAIL`), exact audited counts, every blocker/non-blocker finding (`B1..`, `N1..`), prior-art audit, and reproduction commands.
