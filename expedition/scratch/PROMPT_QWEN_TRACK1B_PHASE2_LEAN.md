# [FRONTIER_SCIENCE] Track 1B Phase 2 (`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`): Complete Pure-`Init` Lean 4.36.0 Proofs + Finite $L^1$ Cut–Obstruction Braid + `FINDINGS.md`

You are continuing Phase 2 of Track 1B inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/` where Phase 1 already built and verified:
- `spectral_gap.py` (`14,170 B`)
- `eisenstein_bifurcation.py` (`13,135 B`)

DO NOT rewrite Phase 1 from scratch! Read bounded slices (`<= 400L`) of `spectral_gap.py` and `eisenstein_bifurcation.py`, run them cleanly under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), and COMPLETE the remaining 3 deliverables cleanly within `900s`:

1. **Pure-`Init` Lean 4.36.0 Proofs (`0` sorry, `#print axioms` literal `[]`, checked via `LAKE_SERIAL=1 flock /tmp/lean_build.lock lean <file>.lean`):**
   - `RadonSpectralGap.lean`: prove the exact rational trigonometric identity $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$ algebraic characterization + exact crystallographic invariants $\eta_3^2 = \frac{3}{4}$, $\eta_4^2 = \frac{1}{4}$, $\eta_6^2 = \frac{1}{12}$ and exact finite circulant/Radon eigenvalue identities.
   - `EisensteinPolyiamondBifurcation.lean`: prove the universal $\forall m \ge 1$ exact closed-form identity showing `Y-star(m)` beats `HalfHex(m)` by exactly $+2m - 1$ on the Eisenstein lattice $\mathbb{Z}[\omega]$.
   - `FiniteL1CutObstruction.lean`: prove one exact finite $L^1$ / Schoenberg / cut-cone / $\mathbb{F}_3^*$ 4×4 grid obstruction lemma braiding `mgpai22/math` + `1337isnot1337` Wave 4 (`hadamard-sparse-cut-certificates`, `gnrs-edge-sums`) + `mgpai22/pvsnp`.
2. **Exact-$\mathbb{Q}$ Braid Verifier (`finite_l1_braid.py`):** 0 bare `assert`s, `3x -I` PASS, executing the 4-Step Bare-Form Transfer Test across `mgpai22/math`, `1337isnot1337` Wave 4, and `mgpai22/pvsnp` (do NOT open any 3rd-party PR to `mgpai22/*`).
3. **Final Report & Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/FINDINGS.md` with verbatim equations, `SOP-27` Why-peeling on the $k=3$ Eisenstein bifurcation, `3x -I` outputs, exact `lean` `#print axioms` receipts, Law-4 tags, and clean PR plan for `Foundation-0/incentre-lattices` / `Foundation-0/math0`.
   - Write a <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein_receipt.txt`.
