Build a clean, self-contained, 100% deterministic exact-Z/Q mathematical certification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_quantum_macwilliams/` for the Arbitrary-Local-Dimension D >= 2 Quantum MacWilliams Duality (Shor-Laflamme / Rains, Palomar P660) and Krawtchouk Projector LP Distance Bounds (target repo: `Foundation-0/gfq-codes`).

Strict requirements:
- Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO third-party imports, ZERO floating-point arithmetic anywhere, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
- Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_quantum_macwilliams/QUDIT_MACWILLIAMS_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps).
- DO NOT copy code from any external repository — derive and verify every formula from first principles!

Verify all 4 pillars with exact zero-shared-code cross-checks:

### Pillar 1 — Exact Arbitrary-D Quantum MacWilliams Involution & Krawtchouk Orthogonality
- Define the cleared-denominator bivariate Quantum MacWilliams transform over Z[D, x, y]:
  `T_D(P)(x, y) = P(x + (D^2 - 1)*y, x - y)`.
- Verify the EXACT involution `T_D(T_D(P))(x, y) = D^(2*n) * P(x, y)` for all homogeneous degree-n polynomials across `D in {2, 3, 4, 5, 7}` and `n in {1, 2, 3, 4, 5, 6, 7}` (verified symbolically on basis monomials `x^(n-j) y^j`).
- Define the exact qudit Krawtchouk polynomials `K_k^(D^2)(j; n) = sum_{r=0}^k (-1)^r (D^2 - 1)^(k - r) C(j, r) C(n - j, k - r)` and verify:
  - Exact matrix identity matching coefficients of `T_D(x^(n-j) y^j)` to `K_k^(D^2)(j; n)`,
  - Exact Krawtchouk involution `K^2 = D^(2*n) * I` and orthogonality `sum_k K_i(k) K_j(k) C(n,k) (D^2-1)^k = D^(2*n) C(n,i) (D^2-1)^i delta_{ij}` across `D in {2, 3, 4, 5, 7}` and `n <= 7`.

### Pillar 2 — Direct Discrete Weyl-Heisenberg Pauli-Group Projector Verification (Zero-Shared-Code Oracle!)
- Construct the exact integer/exact-cyclotomic (or exact stabilizer-group indicator!) discrete Weyl-Heisenberg error basis for n-qudit stabilizer codes (for prime `D in {2, 3, 5}`: symplectic inner product `<(a,b), (a',b')> = a.b' - b.a' mod D` over `F_D^(2n)`):
  - For ANY isotropic stabilizer subgroup `S <= F_D^(2n)` of size `|S| = D^(n-k)` with symplectic orthogonal `S^perp` of size `D^(n+k)`:
    - Exact Shor-Laflamme weight enumerators of the code projector `P = (1/|S|) sum_{g in S} E_g` (`tr(P) = K = D^k`) are:
      `A_j = |{g in S : wt(g) = j}| * K^2` (normalized: `a_j = |{g in S : wt(g) = j}|`),
      `B_j = |{h in S^perp : wt(h) = j}| * K` (normalized: `b_j = |{h in S^perp : wt(h) = j}|`),
      where `wt(a, b) = |{i : (a_i, b_i) != (0, 0)}|` is the symplectic/Pauli weight!
  - Explicitly construct and verify from scratch via symplectic group enumeration (independent zero-shared-code oracle!) BOTH `A(x,y)` and `B(x,y)`, exact Quantum MacWilliams identity `D^n * B(x, y) = K * A(x + (D^2-1)y, x - y)` (equivalently `b(x,y) = (1/|S|) a(x+(D^2-1)y, x-y)`), AND projector inequalities `0 <= A_j <= K * B_j` (equivalently `0 <= a_j <= b_j`) for:
    1. `[[5, 1, 3]]_2` five-qubit perfect code (`a = [1,0,0,0,15,0]`, `b = [1,0,0,30,15,18]`),
    2. `[[7, 1, 3]]_2` Steane CSS code,
    3. `[[9, 1, 3]]_2` Shor code (degenerate! Verify `a_2 > 0` while `b_1 = a_1 = 0` and `b_2 = a_2` — exact degenerate distance `d=3` criterion `K*B_j = A_j` for `j < d`!),
    4. `[[4, 2, 2]]_2` and `[[4, 2, 2]]_3` and `[[4, 2, 2]]_5` quantum MDS error-detecting codes,
    5. `[[5, 1, 3]]_3` five-qutrit perfect quantum MDS code over `F_3` AND `[[5, 1, 3]]_5` five-ququint perfect quantum MDS code over `F_5`!

### Pillar 3 — Universal Closed-Form Arbitrary-D Quantum MDS `[[5, 1, 3]]_D` Enumerator & Rains Shadow / Projector LP Dual Infeasibility Certificates
- Derive and verify the universal closed-form polynomial formula in `D` for ANY pure `[[5, 1, 3]]_D` quantum MDS code (`a_0 = 1, a_1 = a_2 = a_3 = 0`? Wait: check `a_3`! From `b_0 = 1, b_1 = b_2 = 0` and `a_0 = 1, a_1 = a_2 = 0`, solve the exact 3x3 linear system in `D` over `Q(D)` for `(a_3, a_4, a_5)` and `(b_3, b_4, b_5)`! Notice `[[5,1,3]]_2` has `a_3 = 0, a_4 = 15, a_5 = 0` while for general `D >= 3`, `a_3, a_4, a_5` are exact explicit polynomials in `D` matching your Pillar 2 symplectic enumerators for `D=2, 3, 5`!) — verify for all `D = 2..12` that `0 <= a_j <= b_j` holds identically!
- Construct explicit EXACT RATIONAL Farkas / LP dual infeasibility witnesses proving NO quantum code (pure OR degenerate!) can satisfy the Shor-Laflamme / Rains projector constraints `a_0 = 1, b_0 = 1, 0 <= a_j <= b_j, b_j = a_j` for `j < d`, and `b = (1/D^(n-k)) K_D a` for:
  1. `[[3, 1, 2]]_D` for ALL `D >= 2` (violates quantum Singleton bound `n - k >= 2(d - 1)` -> exact universal closed-form dual witness in `D`!),
  2. `[[4, 1, 3]]_D` for ALL `D >= 2` (violates quantum Singleton bound `4 - 1 = 3 < 4` -> exact universal closed-form dual witness in `D`!),
  3. `[[5, 2, 3]]_D` for ALL `D >= 2` (violates quantum Singleton bound `5 - 2 = 3 < 4`),
  4. `[[6, 1, 4]]_2` (exact rational dual witness: quantum Singleton allows `6-1 >= 6` false too — also certify a STRICTLY NON-SINGLETON LP wall such as `[[7, 0, 5]]_2` or `[[6, 0, 5]]_2` or `[[8, 1, 4]]_2` or `[[5, 0, 4]]_2` where Singleton `n-k >= 2(d-1)` is satisfied or tight, proving the Quantum MacWilliams LP strictly sharpens Singleton!).

### Pillar 4 — Negative Controls & Sharpness Falsifiers
- Verify that breaking the isotropic condition (`S not subset S^perp`) causes the exact MacWilliams identity `b = (1/|S|) T_D(a)` or projector inequalities `a_j <= b_j` to FAIL strictly.
- Verify that replacing `D^2 - 1` by classical `D - 1` fails on all quantum stabilizer codes (separating classical MacWilliams over `F_D` from quantum MacWilliams over `D^2`-dimensional Pauli operators!).

Execute and verify:
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_quantum_macwilliams/verify_qudit_macwilliams.py`.
2. Run all 3 R4 parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming identical total checks, `failures=0`, and identical `QUDIT_MACWILLIAMS_CERT.json` SHA-256.
3. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_quantum_macwilliams` (PASS, 0 leaks, 0 bare asserts).
4. Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_macwilliams_receipt.txt` summarizing:
   - Total checks (`N/N`, `failures=0`) across `3x -I`
   - `QUDIT_MACWILLIAMS_CERT.json` SHA-256
   - `audit-check` verdict
   - Universal `[[5,1,3]]_D` polynomial formulas, exact stabilizer enumerators, exact LP dual infeasibility witnesses (including non-Singleton wall!), and Pure-Init Lean v4.36.0 `[]`-axiom theorem blueprint for `Foundation-0/gfq-codes`.
