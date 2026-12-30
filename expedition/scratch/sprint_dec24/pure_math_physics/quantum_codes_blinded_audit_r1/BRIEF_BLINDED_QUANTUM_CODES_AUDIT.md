ALETHEIA-SCOPE: pure-lean

# Blinded Mathematical Audit: Exact-Rational Dimension Upper Bounds for Single-Qubit Error Detection and AME Nonexistence

You are conducting an independent, adversarial, zero-shared-code mathematical audit of a candidate exact-rational certificate portfolio in quantum coding theory (`CANDIDATE-QEC`), claiming **nine strict integer upper-bound improvements** for general (potentially impure, nonadditive) distance-2 qubit error-detecting codes `((n, K, 2))_2` at all odd lengths `n in {9, 11, 13, 15, 17, 19, 21, 23, 25}` (including `K_max(9, 2)_2 <= 108`, matching the pure-code upper bound without assuming purity), alongside five classical control certificates (`((5, K, 2))_2 <= 6`, `((10, K, 3))_2 <= 24`, and `AME(4, 2)`, `AME(8, 3)`, `AME(12, 4)` nonexistence).

## Locations
- Read-only candidate snapshot (NEVER modify): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quantum_codes_blinded_r1/`
- Audit working directory (write ALL scripts, logs, patches, and verdict here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_codes_blinded_audit_r1/`
- Required final verdict file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_codes_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

## Core Mandate: Ruthless Mathematical Verification (Operator Proof + Exact Arithmetic + Prior Art)

The candidate's report openly notes that the operator-algebra reduction from the `2^n`-dimensional Hilbert space down to the finite rational Gram inequalities has NOT been formalized in a proof assistant and requires human mathematical verification. **Your highest-priority job is to try to BREAK that operator-algebra proof — and if it survives every attack, prove to yourself beyond doubt that every step is airtight!**

### Part 1: Snapshot Integrity & Candidate Baseline Reproduction
1. Verify `(cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quantum_codes_blinded_r1 && sha256sum -c SHA256SUMS)` passes 100%.
2. Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on `verify_quantum_codes.py`, `mutate_quantum_codes.py`, `audit_comparisons.py`, and `crosscheck_balance.py` (recording stdout SHA-256 digests and confirming `0` stderr bytes).

### Part 2: Line-by-Line Adversarial Audit of the Operator-Algebra Reduction (CRITICAL!)
Read EVERY equation in `CANDIDATE_REPORT.md` from start to finish and verify EVERY step independently from first principles:
1. **Knill-Laflamme / detection equations & MacWilliams / spin-flip shadow identities (`Eq. 1`)**:
   - Does local-unitary rotation to diagonalize every single-site expectation vector `(0, 0, r_j)` (`0 <= r_j <= 1`) preserve all Pauli shell norms `a_i` AND all distance-2 detection equations?
   - Does every higher rank `K >= K_0` genuinely contain a rank-`K_0` subspace satisfying the exact same distance-2 detection equations (`PEP = c_E P` restricted to a subprojector `P' <= P`)? Check carefully: for impure codes, does `P' <= P` preserve distance `d=2` and the exact scalar detection condition `P' E P' = c_E P'` with the SAME `c_E`? (Check `P' = P' P = P P'` -> `P' E P' = P' (P E P) P' = c_E P' P P' = c_E P'`! Verify!)
2. **Biased-complement positive operator (`Eq. 2`)**:
   - Verify `|0> U_+ + |1> U_-`, `U_+^dag U_+ = (1+r) I_K / 2`, `U_-^dag U_- = (1-r) I_K / 2`, `U_+^dag U_- = 0`, and `R = (1-r^2) I - T + r V = (1-r^2)(I - Q_+ - Q_-) >= 0`, INCLUDING all boundary cases `r = 0`, `r = 1` (vanishing `U_-` branch!), `Q_+ + Q_- = I`, and impure codes where `r_j` varies across sites `j = 1..n`!
   - Verify Eq. (3) (`sum t_F^2 = sum u_F^2 = h(1+r^2)`, `sum t_F u_F = 2 h r`, `(t_I, u_I) = (1, r)`), the weight-1 shadow expansion of `h R`, the `-N` term `N(3h-2)r^2 - N(h-1)r^4 <= N(3h-2)r^2` (check `h >= 1`!), AND every single sign in the odd/even 2x2 Gram blocks `(P_i, f_i; f_i, C - f_i)` and `(B, f_i; f_i, P_i)`!
3. **Low-weight projector identity & full summation over sites `j = 1..n` (`Eqs. 4-end`)**:
   - Audit EVERY remaining step of the reduction in `CANDIDATE_REPORT.md` — summation over sites `j = 1..n`, relation between `sum_j t_F^2`, `sum_j u_F^2`, `sum_j r_j^2 = s`, `a_i`, `W_1^2`, `Tr(P^2) = K` (the projector identity!), Cauchy-Schwarz / Jensen / convexity inequalities, any `r_j`-dependent cross-terms, and how the final rational inequality `0 <= -G` follows with ZERO hidden assumptions (e.g., check if ANY step secretly assumes all `r_j` are equal, or `s <= ...`, or `a_1` vanishes, or `h` lies in a range not checked by the verifier!).
4. **EMPIRICAL MATRIX STRESS TEST ON EXPLICIT PROJECTORS (`n = 3, 5` qubits, pure stdlib or numpy in an audit script)**:
   - Construct explicit impure and nonadditive distance-2 projectors on `n = 3` and `n = 5` qubits (including maximal-bias `r_j = 1` sites, inhomogeneous `r_j` sites, and exact `((5, 6, 2))_2`!) and directly evaluate EVERY intermediate operator inequality in `CANDIDATE_REPORT.md` (`Eq. 1`, `Eq. 2`, `Eq. 3`, shadow of `h R`, Gram bounds, low-weight projector identity, final summed inequality) on real `2^n x 2^n` matrices to verify every single inequality holds with zero counterexamples and exact signs!

### Part 3: Independent Zero-Shared-Code Exact-Rational Recheck (`independent_quantum_codes_recheck.py`)
Write a completely independent pure-stdlib Python verifier (`0` floats, `0` bare `assert`s, `0` imports from the candidate, every `/` over `Fraction` or exact integer arithmetic) that:
1. Rebuilds the Krawtchouk / MacWilliams matrices `M_{ji}` and spin-flip shadows `S_{ji}` from first principles.
2. Independently recomputes all `Phi_i`, `lambda_i`, `f_i`, `P_i`, Gram matrices (checking PSD via exact rational `LDL^T` or Bareiss elimination), dual linear combinations, and final contradiction gap `G > 0` for ALL `14/14` certificates (`detect09`..`detect25`, `code05`, `code10`, `ame04`, `ame08`, `ame12`).
3. Confirms 3x R4 byte-identical output with `0` stderr across `-I -B`, `-I -O -B`, `-I -B -W error`.

### Part 4: Boundary-Condition & Soundness Audit (`check_boundaries.py`) + Hardening Patch
1. Line-by-line review of `verify_quantum_codes.py` for AST/guard gaps, missing range checks (e.g., `h >= 1`, `n` odd, `K_0 >= 1`), malformed JSON / deep nesting / huge integer handling, or schema gaps.
2. Write `check_boundaries.py` testing negative/adversarial certificates and edge cases.
3. If ANY fixable low/medium/doc/guard defect is found, produce a clean `candidate_hardening.patch` (`patch -p1`) tested on a temporary copy `_tmp/` (delete `_tmp/` after capturing logs!).

### Part 5: Prior-Art & Novelty Audit
Check `PRIOR_ART_QUANTUM_CODES.md` and independently verify literature bounds (Xiang `2612.03867`, Rains 1999, Huber-Grassl, Munne-Nemec-Huber, codetables, Rigby-Olivier-Jarvis, Smolin-Smith-Wehner, Yu-Chen-Oh, Huber et al. AME bounds):
- Confirm whether ANY published or publicly posted bound beats or pre-empts any of the nine general-code distance-2 bounds (`n = 9..25`: `108, 449, 1835, 7453, 30159, 121737, 490511, 1973833, 7934974`), carefully distinguishing **general (impure/nonadditive)** vs **pure-only** vs **stabilizer/additive** scopes!
- Explicitly classify every one of the 14 rows (`N2` / `N1` / `N0`), downgrading ruthlessly if warranted.

### Required Output: `BLINDED_AUDIT_VERDICT.md`
Write a complete, self-contained verdict with:
- Explicit verdict: `PASS`, `PASS_WITH_FIXES`, or `FAIL` (if ANY gap or error exists in the operator-algebra proof, verdict MUST be `FAIL` unless fixed completely!)
- Detailed step-by-step operator-algebra proof verification + `n = 3, 5` explicit matrix stress-test results
- Complete 14-certificate independent exact-rational verification table + 3x R4 SHA-256 digests
- Boundary audit findings table + patch verification (if patched)
- Prior-art & novelty verdict for all 14 certificates
- Keep wording strictly mathematical and blinded (zero model, vendor, or tool-runner names).
