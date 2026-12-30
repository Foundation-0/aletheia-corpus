# ASTRA-12: Infinite 2D Triangular-Lattice Spin-1/2 Heisenberg & J1-J2 Quantum Spin Liquid Exact-Arithmetic World Record

## Objective
Complete our 4-lattice quantum condensed-matter exact-arithmetic Grand Slam (following infinite 2D Kagome `-0.445942291`, infinite 2D Cuprate $t$-$t'$-$U$ Hubbard `-0.855754`, and infinite 2D Square $J_1$-$J_2$ `-0.503815` / `-0.678873`) by proving new **exact-arithmetic, zero-float lower bounds** on the ground-state energy per site $e_0(g)$ of the **infinite 2D triangular-lattice spin-1/2 $J_1$-$J_2$ Heisenberg antiferromagnet**:
$$H = J_1 \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j + J_2 \sum_{\langle\!\langle i,j\rangle\!\rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad J_1 = 1,\ g = J_2/J_1,\ \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i,$$
where each site has 6 nearest neighbors ($\langle i,j\rangle$, unit lattice vectors $\mathbf{a}_1, \mathbf{a}_2, \mathbf{a}_2-\mathbf{a}_1$) and 6 next-nearest neighbors ($\langle\!\langle i,j\rangle\!\rangle$, distance $\sqrt{3}$ vectors $\mathbf{a}_1+\mathbf{a}_2, 2\mathbf{a}_1-\mathbf{a}_2, 2\mathbf{a}_2-\mathbf{a}_1$).

Every bound MUST hold rigorously for **every periodic $L \times L$ triangular torus with $L \ge L_0$ and the infinite 2D thermodynamic limit** via an explicit exact translation-invariant cluster / reflection / operator decomposition identity (ZERO finite-size extrapolations, ZERO finite-torus-only loopholes!).

## Target Points & Physics Context
1. **Flagship Point 1 ($g = 0$, canonical 2D triangular-lattice Heisenberg antiferromagnet):**
   - Known thermodynamic ground-state energy (DMRG/VMC/QMC): $\approx -0.5513$ to $-0.5522$ per site (120-degree coplanar order).
   - Elementary Anderson 3-site triangle bound: $-0.75$. Elementary 7-site star / 6-site cluster bounds sit around $-0.61$ to $-0.59$.
   - **Goal:** Use symmetry-blocked 12-site, 16-site, or 18-site ($D_6$ / $C_{6v}$ / $S^z$ / spin-flip / reflection-positivity or translated-cluster with optimized long-range zero-sum gauge couplings!) exact integer Cholesky SOS to push the infinite-lattice exact-arithmetic lower bound as high as possible — **target `> -0.575`, stretch `> -0.565`!**
2. **Flagship Point 2 ($g = 1/8 = 0.125$, the premier 2D triangular-lattice Dirac / chiral quantum spin liquid!):**
   - Located dead center in the celebrated triangular $J_1$-$J_2$ quantum spin liquid window $g \in [0.06, 0.16]$ (Zhu–White 2015, Hu–Gong–Zhu–Sheng 2015, Iqbal et al. 2016, Drescher–Vanderstraeten–Moessner–Pollmann 2023; variational energy $\approx -0.5155$).
   - **Goal:** Prove the tightest possible **exact-arithmetic, infinite-lattice lower bound** at $g = 1/8$ (target **`> -0.540`, stretch `> -0.530`!**) using optimized cluster + zero-sum long-range couplings + symmetry-blocked exact integer Cholesky SOS!
3. **Spin-Liquid Concavity Envelope ($g \in \{1/16, 1/8, 3/16\}$ plus $g = 0$):**
   - Certify exact rational bounds at $g = 0, 1/16, 1/8, 3/16$ (or $g = 0, 1/10, 1/8, 1/5$ — choose clean dyadic/small-denominator rationals straddling the entire spin-liquid phase $[0.06, 0.16]$!) and combine them via exact concavity of $e_0(g) = \inf_\psi \langle\psi| H_1 + g H_2 |\psi\rangle$ to certify a **continuous exact piecewise-linear lower-bound envelope over the ENTIRE triangular spin-liquid window $g \in [0, 3/16]$**!
4. **Honest Literature Check & Structural Analysis:**
   - Check known exact lower bounds on the 2D triangular Heisenberg and triangular $J_1$-$J_2$ models (e.g. Anderson 1951, Tarrach–Valentí 1990, Wittmann–Stolze, Hastings/Kull/Wang SDP bounds) and compare honestly without making unverified unconditional worldwide priority claims.
   - Analyze carefully whether reflection positivity holds on any triangular sub-cut (for $g = 0$ or $g > 0$, noting frustration/non-bipartiteness!) vs direct translated-cluster optimization (12-site, 16-site $4\times 4$ parallelogram, 18-site $3\times 6$ / hexagon-extended, 19-site hexagonal star? — note 16-site $4\times 4$ or 15/16-site $C_6$/$D_3$/$D_2$ cluster with zero-sum long-range weights already crushed Kagome 16-site AND square $J_1$-$J_2$ $g = 3/5$!). Explicitly document any reflection-positivity obstruction (just as you did for $g = 3/5$ on the square lattice!).

## Reference Engines (Read-Only)
Reuse and adapt the battle-tested exact integer Cholesky SOS + symmetry-blocking + long-range zero-sum cluster optimization infrastructure from:
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/` (16-site Kagome `-0.445942291`)
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/` (18-spin reflection + 16-site $D_4$ zero-sum cluster `-0.503815` / `-0.678873`)

## Verification & Deliverables (Strictly in CWD `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra12_triangular_spin_liquid_sos/`)
1. **Zero-Float Exact Verifier (`verify_triangular_exact.py`):**
   - Pure stdlib Python (`int`, `fractions.Fraction`, `struct`, `hashlib`, `json`, `zlib` — ZERO `float`, ZERO `numpy`/`scipy` in the verifier, ZERO bare `assert`s).
   - Verifies exact translation-invariant bond-count conservation for EVERY $J_1$ (6 directions / 3 undirected edge classes) and $J_2$ (6 directions / 3 undirected edge classes) bond plus exact zero-sum cancellation of EVERY auxiliary long-range coupling across translates $\tau_x$ for all $L \ge L_0$!
   - Verifies exact symmetry block reconstruction, exact integer Cholesky positivity of EVERY pivot across EVERY block, exact rational bounds per site, and exact concavity envelope chords!
   - `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout SHA-256 and 0 stderr bytes (record in `R4.txt`).
2. **Adversarial Mutation Suite (`mutations.py`):**
   - `>= 24` distinct mutations covering $J_1$ bond drift, $J_2$ bond drift, nonzero long-range gauge sum, shifted bound numerator (`+1`), flipped/zeroed Cholesky pivot, corrupted off-diagonal entry, dropped symmetry sector, non-orthogonal basis vector, truncated binary block, corrupted `meta.json` hash — `100%` rejected!
3. **Clean Binary Storage + Compact Lean Handoff:**
   - Store binary Cholesky blocks cleanly in `certificate/*.bin` + `meta.json` + `CERTIFICATE_SHA256SUMS` (ready for HF dataset + `<2 MB` `Foundation-0/physics0` PR, zero `.bin` bloat in git!).
   - Emit a compact **6-site or 7-site or 9-site (`3x3` triangular) exact integer SOS handoff** (`lean_handoff.json` + `verify_handoff.py`) suitable for direct pure-`Init` Lean 4.37.1 formalization!
4. **Final Report (`ASTRA12_TRIANGULAR_SPIN_LIQUID_REPORT.md`) + `SHA256SUMS`:**
   - Full mathematical proof of infinite-lattice validity for all $L \ge L_0$, explicit tables of bounds & envelope, comparison with literature, any structural obstructions found, full R4 + mutation receipts, and honest scope limits.

## Resource & Hygiene Discipline (Strict)
- **CPU-ONLY:** Always run with `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`. NEVER touch the GPU!
- **Memory Cap:** Keep peak RSS **`<= 4 GiB`**!
- **NO Lean builds (`lake build` / `leanchecker`)** in this worker.
- **NO git commits, pushes, or `gh` commands.** Write strictly inside your CWD.
- Save progress early and often in `PROGRESS.md`!
