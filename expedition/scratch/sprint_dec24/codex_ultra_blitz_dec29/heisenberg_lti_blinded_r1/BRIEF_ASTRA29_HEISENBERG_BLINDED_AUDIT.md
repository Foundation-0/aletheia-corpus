# Independent Blinded Mathematical & Code Verification: Exact-Rational Thermodynamic-Limit Bounds for 2D Spin-1/2 Heisenberg Antiferromagnets

You are performing a ruthless, independent, zero-shared-code adversarial mathematical and computational audit of a candidate mathematical-physics submission claiming 20 exact-rational thermodynamic-limit ($N \to \infty$) ground-state energy certificates for spin-1/2 Heisenberg antiferromagnets ($S = \sigma/2$, $H = \sum J_{ij} \mathbf{S}_i \cdot \mathbf{S}_j$, $J_1 = 1$), including strict `N1` exact-rational lower bounds for the 2D frustrated square $J_1$–$J_2$ lattice at $J_2 \in \{1/4, 1/2, 11/20, 3/5, 1\}$ — notably:
- $J_2 = 1/2$: $e_0 \ge -159417/312500 = -0.5101344$ (claimed tighter than Wang et al. floating-point 10×10 SDP `-0.510813`)
- $J_2 = 11/20$: $e_0 \ge -1009067/2000000 = -0.5045335$ (claimed tighter than floating-point 10×10 SDP `-0.504854`)
- $J_2 = 3/5$: $e_0 \ge -2521953/5000000 = -0.5043906$ (claimed tighter than floating-point 10×10 SDP `-0.505984`)
- $J_2 = 1/4$: $e_0 \ge -184563/312500 = -0.5906016$
- Plus exact two-sided rational brackets via 4×4 tile variational upper bounds, and auxiliary/diagnostic exact-rational certificates for $J_2 = 0$ (`-0.6943678`), 2D Kagome (`-0.4577195`), 2D Triangular (`-0.58359`), and 1D Chain (`-0.4473968`, Majumdar–Ghosh `-3/8`).

## Read-Only Snapshot & Writable Output Directory

- **Read-only candidate snapshot (do NOT modify):** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/heisenberg_lti_blinded_r1/`
  - `REPORT.md`, `PRIOR_ART_HEISENBERG_LTI.md`, `verify_heisenberg_lti.py`, `mutate_heisenberg_lti.py`, `verification.txt`, `mutation_audit.txt`, `SHA256SUMS`, `certificates/` (20 JSON certificates)
- **Writable audit workspace (write ALL scripts and reports here):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/heisenberg_lti_blinded_r1/`
- **Required final verdict report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/heisenberg_lti_blinded_r1/BLINDED_AUDIT_VERDICT.md`

Strictly CPU-only (`CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`). Use standard system `python3 -I -B` (pure Python stdlib `int`/`fractions.Fraction`, zero floats in any proof-checking path).

## Audit Mandate — Try to Break EVERY Mathematical Claim, Symmetry Reduction, Sign Convention, and Certificate

Treat this submission as potentially flawed until EVERY step is independently proved and independently re-verified from raw JSON certificates with zero shared code.

### 1. Mathematical Soundness of the LTI / Operator-Sum Thermodynamic-Limit Reduction
- Verify the **exact $S = \sigma/2$ convention** ($J_1 = 1$, singlet bond $= -3/4$, triplet $= +1/4$, $\mathbf{S}_i \cdot \mathbf{S}_j = \frac{1}{4}(2P_{ij} - I)$) consistently across EVERY lattice (`square J1-J2`, `kagome`, `triangular`, `chain`). Watch ruthlessly for factor-of-2 double-counting bugs on bonds, sublattice site counts (especially Kagome's 3-site unit cell!), or periodic boundary conditions!
- Verify the **translation/symmetry orbit-sum rule** for 2-spin, 4-spin, and 6-spin gauge operators:
  - Prove from first principles that if $\sum_{g \in G} g \cdot (O_{\text{cluster}}) = \sum_{\text{sites}} h_{\text{site}} - e_{\text{LB}} I$ on a periodic finite torus $\Lambda_L$ (for ALL sufficiently large $L$ so the cluster embeds without wrap-around), AND $O_{\text{cluster}} \succeq 0$ on the finite cluster Hilbert space $\mathcal{H}_{\text{cluster}}$, THEN $\frac{1}{|\Lambda_L|} \lambda_{\min}(H_{\Lambda_L}) \ge e_{\text{LB}}$ for ALL large $L$, and hence $e_0 = \lim_{L\to\infty} E_0(\Lambda_L)/|\Lambda_L| \ge e_{\text{LB}}$!
  - Check **every subtle trap** in that orbit-sum check:
    - Could a 4-spin or 6-spin operator have non-vanishing translation-averaged expectation on the infinite lattice when its orbit sum is checked on a cluster? Check EXACTLY how `verify_heisenberg_lti.py` defines lattice orbits, signs, commutators / hermiticity (is $O_{\text{cluster}}$ genuinely Hermitian, and are spin-product monomials on distinct sites commuting?), and whether every orbit's coefficient sum in the cluster operator really vanishes on the infinite lattice (except the target $J_1, J_2$ bonds and the identity term $-e_{\text{LB}}$)!
    - Could a bond or spin product wrap around or be miscounted between sublattices on **Kagome** (3-site unit cell, 4 bonds per unit cell -> 2 bonds per site? Wait: degree 4 -> 2 bonds/site! Check!), **Triangular** (degree 6 -> 3 bonds/site!), **Square $J_1$–$J_2$** (2 NN bonds/site + 2 NNN bonds/site!), **1D Chain** (1 NN bond/site + 1 NNN bond/site!)?
- Verify the **SU(2) highest-weight / middle-$S^z$ sufficiency theorem**:
  - The verifier checks positivity ONLY in the middle $S^z$ sector ($S^z = 0$ for even $n$, $S^z = 1/2$ for odd $n$). Prove rigorously (from $SU(2)$-invariance of $O_{\text{cluster}}$!) that if $O_{\text{cluster}}$ commutes with total spin $\mathbf{S}_{\text{tot}} = \sum_{i \in C} \mathbf{S}_i$, then EVERY irreducible $SU(2)$ multiplet of total spin $S \in \{0, 1, \dots, n/2\}$ (even $n$) or $S \in \{1/2, 3/2, \dots, n/2\}$ (odd $n$) has a representative vector in the minimal $|S^z|$ subspace ($S^z = 0$ or $S^z = 1/2$), so $O_{\text{cluster}}|_{S^z = 0 \text{ or } 1/2} \succeq 0 \iff O_{\text{cluster}} \succeq 0$ on the ENTIRE $2^n$-dimensional Hilbert space!
  - **CRITICAL CHECK:** Does `verify_heisenberg_lti.py` actually PROVE / CHECK that every monomial/term allowed in the JSON is genuinely $SU(2)$-invariant (built exclusively from scalar products $\mathbf{S}_i \cdot \mathbf{S}_j$, products of disjoint scalar products, etc., with zero $SU(2)$-breaking terms)? If a 4-spin or 6-spin term were NOT $SU(2)$-invariant, checking only $S^z = 0$ would be UNSOUND! Check EVERY allowed operator family in `verify_heisenberg_lti.py`!
- Verify the **spatial-symmetry block diagonalization** (is every spatial symmetry group element actually a symmetry of the cluster AND of $O_{\text{cluster}}$? Does the character/projector basis span the ENTIRE $S^z=0$ or $S^z=1/2$ subspace with exact dimension sum = $\binom{n}{\lfloor n/2 \rfloor}$? Could a missing irrep or non-orthogonal projector drop an eigenvalue?).
- Verify the **exact integer/rational $LDL^\top$ / Cholesky positivity certificate**:
  - Inspect how `chol` and `ldl` work in `verify_heisenberg_lti.py`! Notice in `verification.txt`: `b16` uses `chol=8` (`ldl=0`)! How does `verify_heisenberg_lti.py` certify PSD using `chol` with ZERO floats (e.g. exact integer `isqrt`, rational Gram/Gershgorin slack, or exact integer $L D^{-1} L^\top$)? Scrutinize EVERY inequality, rounding direction (`floor` vs `ceil`), scaling factor, and remainder bound (e.g. Gershgorin / Frobenius norm of $A - L L^\top$) — try ruthlessly to find ANY off-by-one or wrong-direction rounding!
- Verify the **exact 4×4 tile variational upper bounds** (`square_J2_*_upper_tile4x4.json`):
  - Prove that a product state of 4×4 tiles on the infinite square lattice has exact energy per site equal to the finite tile expectation (including inter-tile boundary bonds — DO inter-tile bonds vanish on a singlet/SU(2)-invariant tile state?! Wait: on a $S_{\text{tot}}=0$ singlet tile state $|\psi\rangle$, $\langle \psi | \mathbf{S}_i | \psi \rangle = 0$ for every site $i$, so $\langle \psi \otimes \psi | \mathbf{S}_i \cdot \mathbf{S}_j | \psi \otimes \psi \rangle = \langle \mathbf{S}_i \rangle \cdot \langle \mathbf{S}_j \rangle = 0$!! Verify that `verify_heisenberg_lti.py` actually CHECKS that the tile state has $\langle \mathbf{S}_i \rangle = 0$ — or $S_{\text{tot}} = 0$ — and non-zero norm, and exact energy ratio $\langle \psi | H_{\text{tile}} | \psi \rangle / (16 \langle \psi | \psi \rangle) \le e_{\text{UB}}$!).

### 2. Zero-Shared-Code Independent Verifier (`independent_heisenberg_recheck.py`)
Write your OWN completely independent, zero-shared-code pure-stdlib Python verifier (`independent_heisenberg_recheck.py` in your writable output dir, zero floats, `int`/`Fraction` only, zero imports from candidate scripts) that reads ONLY the raw 20 JSON files in `$SNAP/certificates/`:
1. Independently checks the orbit-sum rule for every certificate (confirming exact cancellation of every gauge spin-product orbit and exact recovery of the target lattice Hamiltonian $J_1, J_2$ and $-e_{\text{LB}}$).
2. Independently checks $SU(2)$-invariance of every operator term appearing in every certificate.
3. Independently builds the full cluster operator in the $S^z = 0$ (or $1/2$) basis (using symmetry blocks whose dimensions you explicitly verify sum to $\binom{n}{\lfloor n/2 \rfloor}$!) and independently proves $O_{\text{cluster}} \succeq 0$ via your OWN exact rational/integer positivity criterion (not copying candidate code!), checking ALL 20 certificates (all 14 lower bounds + all 6 upper bounds)!
4. On small clusters (`chain_J2_0p5_majumdar_ghosh_3site`, `chain_J2_0p0_aux_8site`, `kagome_aux_star12`), also independently checks exact positivity directly in the FULL unreduced $2^n$ (or full $S^z=0$) basis without spatial symmetry reduction, cross-checking against your symmetry-block check!
5. Run 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH candidate `verify_heisenberg_lti.py` and your `independent_heisenberg_recheck.py`, plus run `mutate_heisenberg_lti.py` and inspect every mutation test.

### 3. Independent Prior-Art & Novelty Audit
- Scrutinize `PRIOR_ART_HEISENBERG_LTI.md` and the novelty claims (`N1` on square $J_2 \in \{0.25, 0.5, 0.55, 0.6, 1.0\}$, beating floating-point 10×10 SDP at $J_2 \in \{0.5, 0.55, 0.6\}$).
- Verify whether any cited comparison has a convention factor (e.g., $\sigma\cdot\sigma$ vs $S\cdot S$, per-bond vs per-site, periodic 10×10 vs thermodynamic limit) or any subtle caveat that should be documented.

### 4. Structured Verdict (`BLINDED_AUDIT_VERDICT.md`)
Write a thorough, unsparing `BLINDED_AUDIT_VERDICT.md` in your writable output dir containing:
- Explicit verdict: `PASS`, `PASS_WITH_MINOR_HARDENINGS`, or `FAIL`.
- Itemized findings table (`F1`, `F2`, ...) classified by severity (`CRITICAL`, `MAJOR`, `MINOR`, `NOTE`).
- Full proof audit of every theorem/check (orbit sums, $SU(2)$-invariance, spatial-symmetry completeness, exact Cholesky/LDL remainder bound, tile upper-bound zero-inter-tile-coupling proof).
- Full numerical output and SHA-256 receipts from your zero-shared-code `independent_heisenberg_recheck.py` across all 20 certificates + 3× R4 parity checks.
- Exact list of any hardenings recommended before public publication to `Foundation-0/physics0`.
