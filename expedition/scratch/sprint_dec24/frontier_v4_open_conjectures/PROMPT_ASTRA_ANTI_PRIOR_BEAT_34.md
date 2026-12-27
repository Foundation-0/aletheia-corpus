# Anti-Prior Blind Search Strike: Breaking the 34-Point Barrier on Kalmanovich–Nivasch Problem 5.1 (`arXiv:2612.11566`)

You just set a new 34-point record for nonplanar line-all-even sets in $\mathbb{R}^3$ (`deliverable/LineEven34.lean`, `deliverable/PROOF_AND_THEOREM.md`), AND proved that 34 is the sharp minimum *within the symmetric mirrored-cap 3-layer grid assumption* ($A$ at $z=\pm 1$, $B$ at $z=0$).

**NOW APPLY THE ANTI-PRIOR AXIOM-DELETION PRINCIPLE (`LPI-378`):**
34 was optimal ONLY *inside* the human/model symmetry ansatz ("3 parallel planes, mirrored caps $A = C$, small integer box")! What happens when we **mechanically delete those hidden symmetry/grid assumptions** and let a **fast compiled C/C++ blind search engine** (zero human layout ansatz!) hunt for a strictly smaller nonplanar line-all-even set ($|S| \le 32$, e.g., $32, 30, 28, \dots, 12$) OR prove a sharper lower bound / obstruction?

## Strict Constraints
- `CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, cap worker threads `<= 4`.
- Work strictly inside a NEW clean directory:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/`
  (do NOT touch or modify anything inside `deliverable/`!).
- First read `deliverable/LineEven34.lean` and `deliverable/upstream/` to be 100% locked onto the EXACT formal definition of `line-all-even` in `arXiv:2612.11566`.

## Delete These 5 Invisible Assumptions One by One in Fast C/C++ (`-O3 -Wall -Wextra -Werror`)
1. **Drop Mirrored Caps ($A = C$):** Allow completely asymmetric 3-plane sets ($A \ne C$ at $z = -1, +1$, arbitrary $B$ at $z = 0$, or unequal layer heights $z \in \{0, 1, h\}$ with $h \in \{2, 3, 4, 5\}$!).
2. **Drop the 3-Plane Ceiling:** Search 4-plane ($z \in \{0, 1, 2, 3\}$ or $\{-2,-1,1,2\}$) and general 3D non-layered integer grids (`[0..L]^3` via SAT / Exact-Cover / simulated annealing / tabu / integer-linear / branch-and-bound in C++!).
3. **Drop Cartesian $\mathbb{Z}^3$ Symmetry:** Search non-orthogonal / affine-sheared / $A_3$ (FCC) / $D_3$ / BCC / hexagonal-prism / $S_4$-octahedral / $A_5$-icosahedral / $\mathbb{Z}[\varphi]^3$ / finite-subgroup orbit unions (any projective/affine transformation of a real point set preserves collinearity and line-all-evenness — test orbits of finite symmetry groups and algebraic-integer lattices!).
4. **Drop the "Small 2D Base" Assumption:** Start from **small 3D nonplanar seeds** (e.g., 2, 3, 4, 6 points) and apply **greedy / beam-search / SAT parity-repair** (adding the fewest points needed to make every odd-parity secant line even, or deleting pairs from the 34-point set + local repair!).
5. **Exact Lower-Bound / Obstruction Side:** If NO $|S| \le 32$ survives across all 4 broken-symmetry families, use exact SAT / branch-and-bound to prove the **sharpest possible machine-checked non-existence / lower-bound theorem** (e.g., improving the known external lower bound `12` to `14`, `16`, `18`, or ruling out ALL asymmetric 3-plane sets of size $\le 32$ in explicit bounds!).

## Deliverables (in `anti_prior_sub34/deliverable/`)
- If you find $|S| \le 32$: **IMMEDIATELY verify** with two independent exact integer/rational verifiers, prove in Lean 4.36.0 (`LineEvenSub34.lean` matching `upstream/`'s exact theorem statement, ZERO `sorry`, ZERO `native_decide`), run `leanchecker --fresh`, and seal `SHA256SUMS`!
- If 34 resists every broken-symmetry family: seal the exact C++ search code, exact negative-result / improved lower-bound theorem, reproducible deterministic logs, and `SHA256SUMS`!
- Always write: `FINDINGS.md` (`<=30L`), `ANTI_PRIOR_SUB34_REPORT.md`, `README.md`, C++/Python verifier(s) (`-Wall -Wextra -Werror`, 3-flag Python parity, 0 bare `assert`s), `SHA256SUMS`.
