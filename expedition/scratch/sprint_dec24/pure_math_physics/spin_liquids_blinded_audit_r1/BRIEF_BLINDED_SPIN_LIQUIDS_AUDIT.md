ALETHEIA-SCOPE: pure-lean

# Independent Blinded Mathematical & Soundness Audit: 2D Frustrated Quantum Spin-System Energy Certificates

## Scope & Mandate
You are performing a rigorous, independent, zero-shared-code mathematical and software-soundness audit of a candidate exact-rational thermodynamic-limit energy-bound package stored read-only at:

`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/spin_liquids_blinded_r1/`

Write ALL your outputs, independent verification code, test logs, optional hardening patch, and final verdict inside your working directory:

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spin_liquids_blinded_audit_r1/`

Do NOT modify any file inside the read-only snapshot directory. First verify snapshot integrity via `(cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/spin_liquids_blinded_r1 && sha256sum -c SHA256SUMS)`.

## Audit Pillars (All 4 Required)

### 1. Soundness & Boundary-Condition Audit of the Candidate Verifiers
Inspect `verify_spin_liquids_lti.py`, `check_periodic_tiles.py`, and `mutate_spin_liquids_lti.py` line by line for any mathematical, algebraic, or parsing weakness:
- **Exact arithmetic & overflow bounds:** Check for any floating-point leakage, true division `/`, bare `assert`s, implicit `bool`-as-`int` acceptance (`isinstance(x, int) and not isinstance(x, bool)`), bit-packing / integer slot width limits, or silent rounding.
- **Strict JSON / schema validation:** Check duplicate JSON keys (`object_pairs_hook`), unknown/extra fields, negative or zero denominators, out-of-range site indices, duplicate sites/bonds, non-integer coefficients, and coupling-parameter mismatch against filenames/headers.
- **Infinite-plane identity & translation/point-group accounting:** Verify mathematically from scratch that the candidate's translation lattice, unit-cell site count (4 sites/cell for Shastry-Sutherland, 1 site/cell for Triangular), bond multiplicities (8 square + 2 dimer bonds per 4-site SS cell; 3 first-shell + 3 second-shell bonds per 1-site Triangular cell), patch supports, stabilizer groups, and cross-patch counterterm cancellations genuinely prove a global infinite-lattice thermodynamic-limit operator inequality $H_{\text{patch}} \succeq L \cdot I$ without boundary leakage or double-counting.
- **Exact PSD certification & variational upper bounds:** Verify that the exact rational PSD check (block decomposition, symmetry irreps, spin-flip/Sz sectors, exact LDL^T / rational Gram / Sylvester criterion) is mathematically airtight and cannot accept an indefinite matrix, and that every variational product-state / tiled upper bound is a valid quantum state expectation value with exact normalization and inter-tile bond accounting.
- Write a dedicated boundary-condition test script `check_boundaries.py` exercising edge cases (indefinite perturbation, duplicate JSON keys, bool indices, missing symmetry images, bad denominator, shifted coupling, wrong inter-tile bond count, etc.) against the candidate verifier and record exact pass/fail behavior for each edge case.

### 2. Zero-Shared-Code Independent Recheck (`independent_spin_liquids_recheck.py`)
Write a completely standalone, pure-Python-stdlib (`int`, `fractions.Fraction`, `json`, `math`) verifier `independent_spin_liquids_recheck.py` from first principles — importing ZERO code from the candidate scripts:
- Independently construct the exact spin-$1/2$ Heisenberg Hamiltonians ($\mathbf{S}_i = \boldsymbol{\sigma}_i/2$, swap $P_{ij} = 2\,\mathbf{S}_i\cdot\mathbf{S}_j + \frac{1}{2}I$) on the infinite Shastry-Sutherland lattice ($g X + D$) and infinite Triangular $J_1$-$J_2$ lattice ($Y + q Z$).
- Independently verify every certificate in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/spin_liquids_blinded_r1/certificates/*.json` (all 14 files):
  1. Exact infinite-plane Hamiltonian identity (both single-swap and disjoint-two-swap counterterms cancel identically across translations and point-group orbits).
  2. Exact rational PSD certification of every patch block (using exact rational LDL^T / Sylvester pivots directly in `Fraction` or exact integer arithmetic — zero floats).
  3. Exact variational upper bound $U$ directly from the explicit finite-tile quantum state / product-state specification, verifying exact norm and every intra-tile + inter-tile bond contribution.
  4. Verify $L \le U$ (and exact equality $L = U = -3/8$ at the Shastry-Sutherland dimer point $g = 1/2$).
- Run `independent_spin_liquids_recheck.py` under all three strict Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout and empty stderr (`3x R4` parity).

### 3. Independent Literature & Novelty-Tag Audit (`N0` / `N1` / `N2`)
Audit `PRIOR_ART_SPIN_LIQUIDS.md` and `CANDIDATE_REPORT.md` rigorously:
- Verify every cited bound, unit convention ($\mathbf{S}_i \cdot \mathbf{S}_j$ vs $\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j$, bond counting once vs twice, energy per spin vs per dimer/cell), and algebraic interpolation formula (especially the Shastry-Sutherland comparison line $-3/8 - 0.6735290 \max(0, g - 0.657072465)$ and the Triangular $J_1$-$J_2$ Su seven-site analytical curve $-(39+3\sqrt{141})/128$ at $q=1/8$ and adjacent-chord interpolation on $[0.06, 0.20]$).
- Check whether any stronger exact thermodynamic-limit lower bound exists in published literature or 2025-2026 preprints (exact SDP/LTI/Anderson/star/cluster bounds for 2D Shastry-Sutherland or 2D Triangular $J_1$-$J_2$) that would downgrade any `N2` or `N1` claim to `N0`.
- Independently verify the continuous-window enclosure widths stated in `CANDIDATE_REPORT.md` (`< 0.0511831` on $0.76 \le g \le 0.82$ and `< 0.0872447` on $0.06 \le q \le 0.16$) in exact `Fraction` arithmetic!

### 4. Structured Verdict & Optional Hardening Patch
- If you discover any soundness bug, missing input guard, documentation inaccuracy, or novelty-tag overclaim (`F1`, `F2`, ...), document each finding precisely with a minimal concrete reproduction AND produce a clean unified diff `candidate_hardening.patch` (applicable cleanly with `patch -p1` to a writable copy of the candidate files) fixing every finding.
- Write `BLINDED_AUDIT_VERDICT.md` in your working directory containing:
  1. **Executive Verdict:** `PASS`, `PASS_WITH_FIXES`, or `FAIL` (with exact finding count `F1..Fk`).
  2. **Snapshot Integrity & Independent Recheck Summary:** Exact `14/14` table of `(certificate, exact L, exact U, width, independent verdict, candidate match)` + `3x R4` SHA-256 digests.
  3. **Verifier Soundness & Boundary Audit Table:** Every edge case tested in `check_boundaries.py` and every finding `F1..Fk` (severity, exact line reference, minimal failing input, exact fix).
  4. **Literature & Novelty-Tag Audit Table:** Per-coupling verification of every `N2` / `N1` / `N0` tag, unit conversions, and continuous-window exact `Fraction` check.
  5. **Patch Verification (if `PASS_WITH_FIXES`):** Confirmation that applying `candidate_hardening.patch` to a temporary copy inside your working directory passes all `14/14` certificates, all boundary tests, and `3x R4`.

## Strict Rules
- Pure CPU, pure mathematical/software verification (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).
- Zero bare `assert`s, zero floating-point arithmetic in `independent_spin_liquids_recheck.py`.
- Delete any temporary scratch copies before exit; leave your working directory clean with `BLINDED_AUDIT_VERDICT.md`, `independent_spin_liquids_recheck.py`, `check_boundaries.py`, verification logs, and (if applicable) `candidate_hardening.patch`.
