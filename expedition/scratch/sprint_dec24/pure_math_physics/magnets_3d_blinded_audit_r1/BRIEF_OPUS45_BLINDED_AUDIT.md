ALETHEIA-SCOPE: pure-lean

# Independent Blinded Audit: Exact-Rational Cluster Lower Bounds for 3D Frustrated Spin-1/2 Quantum Magnets

You are conducting a strict, independent, zero-shared-code blinded audit of a candidate mathematical physics package located in a read-only directory:
- Candidate snapshot (READ-ONLY — do not modify): `$HOME/.cache/aletheia-snaps/magnets_3d_blinded_r1`
- Audit working directory (write all audit scripts, logs, patches, and verdict here): `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1`

Run all Python commands with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.

## Core Mission

Independently verify whether all 24 certificate files (40 lower-bound proofs across uniform pyrochlore, breathing pyrochlore, second-neighbor pyrochlore, hyperkagome, simple cubic $J_1$-$J_2$, and FCC spin-1/2 Heisenberg models) and their upper variational trial endpoints are mathematically sound, bug-free, and honestly classified under exact rational arithmetic.

## Required Audit Work

1. **Snapshot Integrity & Replay:**
   - Verify `sha256sum -c SHA256SUMS` inside the read-only snapshot.
   - Replay `verify_3d_magnets.py`, `mutate_3d_magnets.py`, and `replay_3d_magnets.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (confirm zero floats in verification path, zero bare asserts, zero stderr, byte-identical stdout, all 688 candidate mutations killed).

2. **Zero-Shared-Code Independent Verification (`independent_audit_3d_magnets.py`):**
   Write your own standalone pure-stdlib (`int`/`Fraction`, zero floats, zero imports from the candidate code) verifier in the audit working directory that independently checks ALL 24 certificate files and ALL 40 lower-bound proofs:
   - **Crystallography & Infinite-Lattice Covering:** Independently generate the 3D crystal coordinates, symmetry groups, coordination numbers, and nearest/second-neighbor bond sets for all four lattices (Pyrochlore, Hyperkagome, Simple Cubic, FCC) from first principles. Independently sum `(b/g) * K_image` over all symmetry/translation images and verify exact equality with the target per-spin Hamiltonian $H/N$ (including checking inactive shells vanish, signed internal cluster weights cancel/sum cleanly, and breathing A/B bond types are strictly preserved).
   - **SU(2) Sector Reduction Soundness:** Explicitly audit whether every cluster operator $K$ is strictly global-$SU(2)$ invariant (pure isotropic $S_i \cdot S_j$ plus scalar multiple of identity) so that every spin-$S$ multiplet intersects the $S_z = 0$ (even $n$) or $S_z = \pm 1/2$ (odd $n$) subspace even when $J_2 < 0$ (`Jm25`) or signed cluster couplings occur. Test small clusters against full $2^n$-dimensional exact spectra / exact rational bounds to confirm zero missed sectors!
   - **Symmetry-Block Decomposition & Exact PSD:** Independently verify that the candidate's block-diagonalization basis $P$ has strictly positive diagonal $P^\top P$, spans the entire $\binom{n}{\lfloor n/2 \rfloor}$-dimensional minimal-$|S_z|$ sector with exact dimension sum, preserves block separation (zero off-block leakage of $P^\top (K - L I) P$), and independently prove $P^\top (K - L I) P \succeq 0$ for every block via an independent exact rational PSD algorithm (e.g., independent exact rational Bareiss / Sylvester / fraction-free $LDL^\top$ with strict zero-pivot row/column vanishing checks, zero shared code with `verify_3d_magnets.py`).
   - **Independent Variational Upper Endpoints ($U$):** Independently reconstruct and check the upper-bound trial states (32 disjoint hexagons in the periodic $8\times 8\times 12$ pyrochlore box with exact disjointness and zero inter-ring expectation; hyperkagome singlet matching; simple-cubic and FCC dimer trial states) and confirm exact $L \le U$ for every certificate.

3. **Adversarial Verifier Soundness Audit & Novel Mutation Attacks:**
   Audit `verify_3d_magnets.py` line by line for any subtle soundness loophole, parser leniency, missing check, or vacuous pass. Test at least 10 novel adversarial attacks (e.g., missing basis states or rank-deficient involution splitting, subtle non-zero off-block coupling, zero-pivot row with non-zero trailing entry, negative or tiny-violation shift $L + 10^{-12}$, altered lattice multiplicity / asymmetric A-B breathing permutation, tampered digest or inactive-shell coupling leak, corrupted variational state normalization or overlap, `R4.json` tampering) against a temp copy of the snapshot (inside your audit working directory — NEVER modify the read-only snapshot!).

4. **Prior-Art, Normalization & Novelty (`N0`/`N1`/`N2`) Check:**
   - Audit all unit conventions ($S = \sigma/2$, unordered bond counted once, per-spin energy, Anderson baselines for every lattice/coupling) against `PRIOR_ART_3D_MAGNETS.md` and published literature values (confirm $L \le C$ for every variational/DMRG/mVMC/CCM comparison, check Kránitz-Penc 2026 16/18-site pyrochlore comparison, and check whether every `N0`/`N1` classification is honest and conservative).

5. **Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1/`):**
   - `independent_audit_3d_magnets.py` (re-runnable pure-stdlib zero-float independent verifier + adversarial audit suite)
   - `candidate_hardening.patch` (if any blockers or hardening improvements are found — unified diff against the snapshot files)
   - `BLINDED_AUDIT_VERDICT.md` starting with an explicit header line:
     - `VERDICT: PASS` (zero soundness defects, ready to ship as-is)
     - `VERDICT: PASS_WITH_FIXES` (mathematically sound bounds/proofs, with specific verifier/doc/packaging fixes enumerated cleanly as `B1, B2, ...` and `N1, N2, ...`)
     - `VERDICT: FAIL` (any mathematical or verification soundness failure, with minimal reproducible counterexample)
   Include exact counts of checked certificates/proofs/blocks/pivots, full-Hilbert-space cross-check results, adversarial test table, prior-art audit summary, and exact `sha256` digests of the audited snapshot's `SHA256SUMS`. Never include `/home/<user>` paths in `BLINDED_AUDIT_VERDICT.md`.
