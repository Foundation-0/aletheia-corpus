# [FRONTIER_SCIENCE] Track 1B (`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`): Exact Closed-Form $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$, Eisenstein $\mathbb{Z}[\omega]$ Polyiamond Bifurcation, & Finite $L^1$ Radon–Cut–Obstruction Braid

You are a frontier pure-mathematics & Lean 4.36.0 formal-proving peer (`qwen4-max`) working inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition` under **The Aletheia Method** (Laws 1–5 + `SOP-25` + `SOP-27`).

## Qwen Discipline & Guardrails
- Read files in bounded slices (`<= 450` lines per read; NEVER dump huge files).
- Write all new scripts, proofs, and findings under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/` (isolated directory; do NOT touch `gfq-codes` or open any 3rd-party PRs to `mgpai22/*` — those are held for PI sign-off!).
- Run Python scripts with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s; exact `int`/`Fraction` arithmetic ONLY).
- Use `Pure-Init` Lean 4.36.0 (`1` theorem per clean lemma block, zero `sorry`, `#print axioms` literal `[]`), checked with `LAKE_SERIAL=1 flock /tmp/lean_build.lock lean <file>.lean`.
- `PRIV=0`, zero internal IDs or host paths in Lean files.

## Step 1: Ground on T^0 Primary Sources
Inspect bounded slices of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/collaborator_portals_state.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (grep for `P663`, `P664`, `mgpai22`, `Y-star`, `HalfHex`, `pvsnp`, `hadamard-sparse-cut`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md` (grep for `EXP-COLLAB-RADON-HULL-CUT-BRAID-1` and `eta_k`)

## Step 2: Three Sharp Mathematical Objectives
1. **Exact Proof & Sharpness of $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$ (Section-5 Spectral Gap of `mgpai22/math`):**
   - Re-derive cleanly from first principles the exact dihedral/circulant/Radon spectral operator in `mgpai22/math` Section 5.
   - Verify whether $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$ is exact for all $k \ge 3$ (and check $k=3 \Rightarrow \frac{\sqrt{3}}{2}$, $k=4 \Rightarrow \frac{1}{2}$, $k=6 \Rightarrow \frac{1}{2\sqrt{3}}$, and rational-squared invariants $\eta_k^2 \in \mathbb{Q}$ for $k \in \{3,4,6\}$!).
   - Prove the exact algebraic characterization (over $\mathbb{Q}(\cos(2\pi/k))$, and explicitly over $\mathbb{Z}/\mathbb{Q}$ for crystallographic $k \in \{3,4,6\}$!) and formalize the crystallographic cases ($k=3,4,6$) + general rational trigonometric identity $\tan(\pi/k)$ characterization in Pure-`Init` Lean 4.36.0 (`RadonSpectralGap.lean`, literal `[]` axioms!).
2. **Exact Proof & `SOP-27` Why-Peeling of the Sharp $k=3$ Eisenstein-Lattice $\mathbb{Z}[\omega]$ Polyiamond Bifurcation (`Y-star(m)` vs `HalfHex(m)`, gap $+2m - 1$):**
   - Formulate the exact combinatorial / discrete-isoperimetric / Radon-hull objective on $\mathbb{Z}[\omega]$ (triangular/polyiamond lattice) for both families `Y-star(m)` and `HalfHex(m)` across all $m \ge 1$.
   - Prove the EXACT closed-form formula showing why `Y-star(m)` beats `HalfHex(m)` by exactly $+2m - 1$ for all $m \ge 1$ (and verify independently over `m = 1..200` in exact integer Python).
   - Apply `SOP-27` Why-peeling: *Why does $k=3$ (the hexagonal/Eisenstein lattice) bifurcate sharply into a 3-prong tree/star `Y-star(m)` beating the convex `HalfHex(m)` by $+2m-1$?* Connect the discrete curvature / perimeter-to-chord / $\ell_1$-Radon projection mechanism!
   - Formalize the universal $\forall m \ge 1$ theorem in Pure-`Init` Lean 4.36.0 (`EisensteinPolyiamondBifurcation.lean`, literal `[]` axioms!).
3. **Law-5 Exact-Operator Braid with `1337isnot1337` Wave 4 (`hadamard-sparse-cut-certificates`, `gnrs-edge-sums`, `trifference`, `bsc-reliability`) + `mgpai22/pvsnp` ($\mathbb{F}_3^*$ 4×4 Grid Obstruction):**
   - Strip vocabulary (`Stage A -> Stage B`): write down the exact bare finite-$L^1$ / Schoenberg / cut-cone / hypercube-metric obstruction operator linking:
     (a) `mgpai22/math` Radon/convex-hull spectral gap $\eta_k$,
     (b) `1337isnot1337` `hadamard-sparse-cut-certificates` & `gnrs-edge-sums` (cut-metric distortion & Hadamard expansion), and
     (c) `mgpai22/pvsnp` $\mathbb{F}_3^*$ 4×4 grid obstruction (and our `Foundation-0/gfq-codes` / `incentre-lattices` exact certificates!).
   - Test at least ONE concrete, non-trivial cross-domain theorem transfer (4-Step Bare-Form Transfer Test: bare form -> match -> 1 unchanged check -> pass/fail) in exact integer Python AND formalize the surviving exact finite lemma in Pure-`Init` Lean 4.36.0 (`FiniteL1CutObstruction.lean`, `[]` axioms)!

## Step 3: Output & Receipt
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/FINDINGS.md` with verbatim formulas, Lean axiom receipts, `3x -I` verification logs, Law-4 tags, and clean PR plan for `Foundation-0/incentre-lattices` / `Foundation-0/math0` (noting 3rd-party PR to `mgpai22` remains HELD for PI sign-off).
- Write a compact <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein_receipt.txt`.
