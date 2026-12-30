# Blinded Adversarial Audit — 2D Half-Filled Hubbard Model Mott Crossover Certificates (U in [0, 12])

## Role & Mandate
You are an independent, hostile mathematical-physics referee conducting a **blinded zero-shared-code verification** of an anonymous submission staged read-only at:

`$HOME/.cache/aletheia-snaps/hubbard_mott_blinded_r1/`

Do NOT trust any script, helper, or numerical claim in the snapshot. Your job is to **try to break the submission** — find any sign bug, factor-of-2 error, particle-hole shift discrepancy, missing thermodynamic-limit / stationarity hypothesis, invalid PSD pivot, broken concavity bound, vacuous check, or overclaimed novelty.

Work purely on CPU (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch any GPU or Lean toolchain. Write all your files inside your current working directory.

## What Is In the Blinded Snapshot
Read-only directory `$HOME/.cache/aletheia-snaps/hubbard_mott_blinded_r1/` contains:
- `REPORT.md` — full submission report claiming 14 exact rational certificates for the 2D square-lattice half-filled repulsive Hubbard model ($t = 1, n = 1$):
  - 5 exact energy lower bounds at $U \in \{2, 4, 6, 8, 12\}$ plus exact Machin $\pi$ lower bound at $U = 0$ and continuous piecewise-linear concavity curve across $U \in [0, 12]$, claiming strict improvements over Xizhi Han (`arXiv:2006.06002v2`, Table 2) at $U = 2, 4, 6, 8$ and the first bootstrap lower bound at $U = 12$.
  - 9 exact `[H_U, X]` stationarity double-occupancy certificates across $U \in \{2, 4, 6, 8, 12\}$, yielding both AFQMC-conditional and unconditional (infinite-lattice AF Slater determinant upper-bound) brackets.
- `cert_u{2,4,6,8,12}.json.gz` and 9 `cert_docc_*.json.gz` files.
- `verify_mott_curve.py`, `ed_sanity.py`, `LITERATURE_BENCHMARKS.md`.

## Mandatory Audit Protocol (4 Independent Axes)

### Axis 1 — Line-by-Line Mathematical & Physical Audit of `REPORT.md`
Inspect every mathematical derivation and physics convention with extreme skepticism:
1. **Hamiltonian & $U/4$ Particle-Hole Convention:** Independently verify the exact identity relating the standard repulsive Hubbard energy per site
   $$e_{\text{std}}(U) = \frac{1}{N} \langle H_{\text{std}} \rangle, \quad H_{\text{std}} = -\sum_{\langle i,j\rangle,\sigma}(c^\dagger_{i\sigma} c_{j\sigma} + \text{h.c.}) + U\sum_i n_{i\uparrow} n_{i\downarrow}$$
   to the particle-hole symmetric form $H_{\text{PH}} = -\sum_{\langle i,j\rangle,\sigma}(c^\dagger_{i\sigma} c_{j\sigma} + \text{h.c.}) + U\sum_i (n_{i\uparrow} - \tfrac12)(n_{i\downarrow} - \tfrac12)$ at half-filling $\langle n_{i\uparrow} + n_{i\downarrow}\rangle = 1$. Confirm the sign and exact constant $+U/4$ (watch for any $U/2$ or double-counted bond factor errors!).
2. **CAR Algebra, Signs, and Orbit Averaging:** Independently verify how the certificate's operator monomials, normal ordering, Hermitian adjoints, translation + $D_4$ + spin-flip + bipartite particle-hole symmetries map onto the infinite-lattice operator algebra. Check whether any symmetry assumption (e.g. spin $SU(2)$ or bipartite PH invariance of the ground state) is required and whether every translation-invariant ground state admits a symmetric convex average with the exact same energy and double occupancy!
3. **`[H_U, X]` Stationarity Rigor:** Critically audit the claim $\omega([H_U, X]) = 0$ for local $X$ in a thermodynamic-limit ground state $\omega$ of the 2D Hubbard model (Bratteli–Kishimoto–Robinson / KMS / GNS ground-state derivation). Is $\omega([H_U, X]) = 0$ unconditional for EVERY ground state of a finite-range lattice fermion Hamiltonian, or does it require a hidden hypothesis? State the exact mathematical theorem and verify whether any edge case or commutator factor/sign bug exists.
4. **Continuous Concavity Curve & Exact Bounds ($U=0$ and AF Slater Upper Bound):**
   - Independently prove whether $e_{\text{std}}(U)$ is concave on $U \ge 0$, whether the piecewise-linear lower envelope over $U \in \{0, 2, 4, 6, 8, 12\}$ is mathematically valid at ALL intermediate $U$, and verify the exact Machin-formula lower bound on $-16/\pi^2$ at $U = 0$.
   - Independently derive and verify the exact infinite-lattice antiferromagnetic Slater determinant variational energy upper bound used for the unconditional double-occupancy brackets (check the 2D Brillouin zone integral / rational quadrature or algebraic bound with zero float trust!).
5. **Literature Benchmarks & Scope Honesty:** Audit every comparison against `LITERATURE_BENCHMARKS.md` (Han 2020 Table 2 & 3, LeBlanc et al. 2015, Qin et al. 2016) and flag any discrepancy or rounding optimism.

### Axis 2 — Zero-Shared-Code Independent Pure-Python Exact Verifier (`indep_mott_verifier.py`)
Write a completely independent verifier `indep_mott_verifier.py` in pure Python stdlib (`int`, `fractions.Fraction`, `math.isqrt`, `gzip`, `json` ONLY — ZERO floats anywhere in certification logic, ZERO numpy/scipy, ZERO code copied from `verify_mott_curve.py` or `ed_sanity.py`, ZERO bare `assert` statements!).
Your independent verifier MUST:
1. Parse all 14 `.json.gz` certificates directly from the read-only snapshot.
2. Independently implement canonical fermionic anticommutation relations (CAR) from scratch (normal-ordering products of creation/annihilation operators on the 2D square lattice, computing exact commutators $[H_U, X]$, Hermitian adjoints, and orbit-reduced coefficients).
3. Independently verify exact operator polynomial identities (matching the target observable minus scalar bound to $\sum_k S_k^\dagger M_k S_k + [H_U, X]$ up to exact lattice translations / symmetries) with exact integer/rational arithmetic.
4. Independently verify positive semidefiniteness of EVERY certificate matrix via exact rational LDL^T / Sylvester pivot check (rejecting any negative pivot or nonzero residual column at a zero pivot).
5. Independently verify the $U=0$ Machin $\pi$ bound, the AF Slater determinant variational upper bound, the piecewise-linear concavity checks, and ALL 14 reported decimal lower/upper bounds (verifying rounding direction: lower bounds rounded strictly DOWN, upper bounds rounded strictly UP).
6. Run `3x R4` parity checks (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical outputs across all three runs.

### Axis 3 — Independent Small-Cluster Fermionic Fock-Space Exact Diagonalization (`indep_ed_check.py`)
Independently construct a bitstring Fock-space exact diagonalization verifier (e.g., $2 \times 2$ PBC and $2 \times 2$ OBC half-filled clusters, or $4 \times 2$ if fast) WITHOUT looking at `ed_sanity.py`. Verify directly on exact fermionic ground states and random states that:
- The exact operator identity inside representative certificates holds identically as a matrix equation on the Hilbert space (or after translation averaging on PBC).
- Every certified energy lower bound is strictly $\le$ the exact finite-cluster periodic ground-state energy per site (or check finite-size shift honestly) and every certified double-occupancy inequality holds on the exact finite-cluster ground state!

### Axis 4 — Independent Adversarial Mutation Suite (`>= 60` Mutations)
Write an independent mutation harness inside `indep_mott_verifier.py` (or `indep_mott_mutations.py`) that executes at least **60 distinct adversarial mutations** across all 14 certificates (flipping CAR signs, perturbing rational numerators/denominators by $\pm 1$, weakening bounds past certified values, corrupting $U/4$ shift, negating a PSD pivot, breaking a zero-pivot residual column, corrupting `[H_U, X]` commutator terms, breaking concavity/Slater bounds, corrupting orbit weights). Require **100% kill rate (0 survivors)**.

## Deliverables
Write inside your current working directory:
1. `indep_mott_verifier.py` (standalone, zero-shared-code, zero-float, zero bare `assert`s)
2. `indep_ed_check.py` (independent bitstring Fock-space ED cross-check)
3. `BLINDED_AUDIT_MOTT_REPORT.md` starting on line 1 with:
   `# Blinded Adversarial Audit — 2D Hubbard Mott Crossover`
   and line 3 with an explicit unambiguous verdict:
   `VERDICT: AUDIT_PASS` (only if EVERY mathematical step, ALL 14 certificates, independent ED, `3x R4` parity, and `>= 60` mutations pass with zero blocking defects) OR `VERDICT: AUDIT_FAIL` / `VERDICT: AUDIT_PARTIAL` with exact minimal counterexamples and file/line diagnostics.
   Include an exact comparison table of all 14 independently recomputed rational bounds vs the submission's claimed bounds, `3x R4` SHA-256 digests, mutation kill tally, and an honest novelty & scope assessment.
