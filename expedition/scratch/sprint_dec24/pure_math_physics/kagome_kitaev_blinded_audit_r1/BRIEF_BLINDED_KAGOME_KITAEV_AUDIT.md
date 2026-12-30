ALETHEIA-SCOPE: pure-lean

# Blinded Mathematical Audit: Exact-Rational Thermodynamic-Limit Energy Enclosures on the 2D Kagome J1-J2 and 2D Honeycomb Kitaev-Heisenberg Lattices

You are conducting an independent, adversarial, zero-shared-code mathematical audit of a candidate exact-rational Local Translation-Invariant (LTI) + periodic-tile energy enclosure portfolio (`CANDIDATE-KK`) covering 20 coupling points across two frustrated 2D spin-1/2 lattices:
- **2D Kagome $J_1$-$J_2$ Heisenberg** (`7` certificates: $q \in \{-1/10, 0, 1/20, 1/10, 3/20, 1/5, 1/4\}$; `6x N1`, `1x N0`)
- **2D Honeycomb Kitaev-Heisenberg** (`13` certificates: $(J, K) \in \{(1,-16), (1,-8), (1,-4), (1,-3), (1,-2), (1,-1), (1,0), (1,2), (1,4), (1,8), (1,16), (0,-1), (0,1)\}$; `5x N1`, `8x N0`, including exact Klein-dual control $e_0(1,-2) = -3/8$ and pure Kitaev integral comparison).

## Locations
- Read-only candidate snapshot (NEVER modify): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/kagome_kitaev_blinded_r1/`
- Audit working directory (write ALL scripts, logs, patches, and verdict here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kagome_kitaev_blinded_audit_r1/`
- Required final verdict file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kagome_kitaev_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

## Audit Tasks (Keep Execution Crisp & Complete Within 35 Minutes!)

### 1. Snapshot Integrity & Baseline Replay
1. Confirm `(cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/kagome_kitaev_blinded_r1 && sha256sum -c SHA256SUMS)` passes 100%.
2. Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on `verify_kagome_kitaev_lti.py` and `mutate_kagome_kitaev_lti.py` (plus single checks of `--torus-check`, `check_periodic_tiles.py`, `compare_bounds.py`), confirming byte-identical stdout digests and `0` stderr.

### 2. Independent Zero-Shared-Code Exact-Rational Recheck (`independent_kagome_kitaev_recheck.py`)
Write a completely independent pure-stdlib Python verifier (`0` floats, `0` bare `assert`s, `0` imports from the candidate, every `/` over `Fraction` or exact integer arithmetic) that reconstructs from first principles:
1. Both lattices (Kagome: 3 sites/cell, 6 $J_1$ bonds + 6 $J_2$ bonds/cell, $|G/T|=12$; Honeycomb: 2 sites/cell, 3 directional bonds $\gamma \in \{x, y, z\}$ per cell, spin-axis-coupled symmetries!).
2. Exact operator plane identity for ALL 20 certificates: verify that summing the translated/symmetry-transformed finite-patch operators reproduces $H_{\text{cell}} - L \cdot n_{\text{cell}} I$ identically (zero residual on every non-target Pauli/swap orbit, exact coefficient on every target bond orbit, careful sign & convention check on Kitaev $S_i^\gamma S_j^\gamma$ vs $\sigma_i^\gamma \sigma_j^\gamma$!).
3. Exact rational PSD certification of every patch block via independent exact `Fraction` $LDL^T$ (with zero-column checks on zero pivots!).
4. Exact rational variational periodic-tile upper bound $U$ recomputed directly from tile amplitudes (`L <= U` for all 20; exact `L = U = -3/8` at the Klein point `(1, -2)`).
5. Independent verification of the four-sublattice Klein duality transformation (`(J, K) <-> (-J, 2J+K)` or exact reported map!) and independent numerical/exact check of Kitaev's 2006 exact integral at `(0, +-1)` (`[-0.1968246546939868, -0.1968246546939867]`).
6. Confirm 3x R4 byte-identical output with `0` stderr.

### 3. Verifier Soundness, Boundary Testing (`check_boundaries.py`), & Hardening Patch
1. Line-by-line review of `verify_kagome_kitaev_lti.py` for AST/guard gaps, malformed JSON / deep-nesting / huge-integer / negative-denominator / symmetry-orbit / Klein-duality / schema defects.
2. Build `check_boundaries.py` testing adversarial/boundary mutants against `verify_kagome_kitaev_lti.py`.
3. If ANY fixable defect is found, produce a clean `candidate_hardening.patch` (`patch -p1`) tested on a temporary copy `_tmp/` (delete `_tmp/` once logs are captured!).

### 4. Prior-Art & Novelty Audit
Verify `PRIOR_ART_KAGOME_KITAEV.md` and `comparisons.txt`, checking conventions (`S = sigma/2` vs `sigma`), continuous interval formulas (`check_periodic_tiles.py`), the `6x N1` Kagome $J_1$-$J_2$ claims, the `5x N1` Kitaev-Heisenberg claims (including the fragile `(1, -1)` margin `0.0005435`), and whether any tag should be downgraded to `N0`.

### Required Output: `BLINDED_AUDIT_VERDICT.md`
Include:
- Explicit verdict: `PASS`, `PASS_WITH_FIXES`, or `FAIL`
- Complete 20-certificate independent recheck table (exact `L`, exact `U`, width, match status, torus/tile status) + Klein duality & Kitaev integral verification + 3x R4 SHA-256 digests
- Boundary audit & findings table (`F1..Fk`) + patch verification (if patched)
- Prior-art & novelty verdict for all 20 points
- Strictly mathematical, blinded wording (zero model, vendor, or tool-runner names).
