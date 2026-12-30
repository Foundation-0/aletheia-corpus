# Independent Blinded Referee Audit: Kneser-Poulsen Wall-Local Criteria

You are an independent mathematical referee conducting a strict, adversarial, zero-shared-code audit of a read-only submission snapshot located at:
`$HOME/.cache/aletheia-snaps/kp599_kneser_poulsen_blinded_r1`

Write all outputs strictly inside your working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kp599_blinded_audit_r1/`). Do NOT modify or write inside the read-only snapshot.

## Scope and Primary Deliverables
1. **Verify snapshot integrity first:** Confirm `sha256sum -c SHA256SUMS` passes inside the read-only snapshot before and after your audit.
2. **Line-by-line adversarial hand audit of every mathematical theorem, lemma, proposition, and counterexample certificate** in `KNESER_POULSEN_599_REPORT.md`, `CLAIMS_SPEC.md`, and `PRIOR_ART_KP599.md` (including checking the bundled primary literature PDFs in `prior_art_sources/`: Bezdek-Connelly and Gorbovickis CDM 2014):
   - **Theorem A (Joint-affine-rank criterion):** Check every step of the continuous Bezdek-Connelly lift / Schlaefli volume derivative argument when `jrank(N_ij) <= d+2` for every intersecting changed pair, where `N_ij` is the initial triple-intersection influence set. Explicitly try to break it! Check boundary cases: vanishing/reappearing Voronoi/power walls, degenerate configurations, tangent balls, non-uniform radii, collinear/coplanar centers, higher multiplicity contacts, non-monotonicity of wall/radical disks (Certificate E2), and sharpness at `d+2` (Proposition A3).
   - **Theorem B (Radial-convexity criterion) & Triangle Identity:** Independently prove or falsify the radial-convexity volume monotonicity theorem lifting local rank from `d+2` to `d+4`, the sharp method limit `b >= 2k-4`, and the exact identity `Phi_{ij|l} + Phi_{jl|i} + Phi_{li|j} = -16 Area(p_i p_j p_l)^2` (especially sign conventions, unequal radii, degenerate triangles, and whether any global non-Theorem-A configuration exists or whether Theorem B is vacuous/non-vacuous).
   - **Track C (Gram-difference inertia):** Independently verify `jrank = rank(G + G')`, the sufficient inertia test `n_+(G' - G) <= 2` or `n_-(G' - G) <= 2`, separation from `rank(G' - G) <= 2` (Certificate E3b), and non-necessity (Certificate E3).
   - **Novelty and prior-art audit:** Check against the bundled Gorbovickis (CDM 2014) and Bezdek-Connelly PDFs whether Theorem A genuinely strictly generalizes Gorbovickis (counting balls `<= d+3`) without his perturbation step, and assign an honest novelty classification (`N0` / `N1_provisional` / `N2_provisional`).
3. **Independent zero-shared-code exact verification (`review/`):**
   - Write your own exact standard-library Python scripts (`int`, `fractions.Fraction`, `math.isqrt` — zero floats for exact claims, zero imports from the snapshot) to independently verify every algebraic identity, Gram/inertia certificate, triple-intersection/wall-disk counterexample, and triangle identity, PLUS run adversarial randomized exact-rational fuzz/falsification searches trying to construct a counterexample to Theorem A, Theorem B, Proposition A3, or any claimed lemma!
4. **Submission code & R4 audit:**
   - Copy the read-only snapshot to a temporary writable scratch copy (`review/suite/`) and replay full 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero stderr, byte-identical stdout) on `verify_kp599.py`, `independent_recheck.py`, and `mutate_kp599.py`.
   - Inspect AST of all submitted Python files for zero bare `assert` statements, hidden floats, silent fallbacks, tautological tests, Boolean-vs-integer loopholes, or unverified prose-vs-code discrepancies.
5. **Final Verdict (`BLINDED_AUDIT_VERDICT.md`):**
   - Start line 1 with `VERDICT: PASS`, `VERDICT: PASS_WITH_FIXES`, or `VERDICT: FAIL`.
   - Separate Blocking Defects (`B1`, `B2`, ...) from Non-Blocking Polish (`NB1`, `NB2`, ...).
   - If `PASS_WITH_FIXES`, provide a tested `review/candidate_hardening.patch` (or exact minimal patch instructions) so every blocker can be repaired cleanly before publication.
   - Maintain strict hygiene: zero `/home/<user>` paths in reports (use `$HOME/...` or relative paths) and zero references to model or tool names.
