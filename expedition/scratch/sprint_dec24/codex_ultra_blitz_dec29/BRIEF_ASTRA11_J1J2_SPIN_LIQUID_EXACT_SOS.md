# ASTRA-11: Infinite 2D Square-Lattice J1-J2 Heisenberg Quantum Spin Liquid Exact-Arithmetic World Record

## Objective
Using exact rational / integer Sum-of-Squares (SOS) via symmetry-blocked cluster decomposition and exact integer Cholesky (`LDL^T` / `L D L^T` or scaled `L L^T`), establish new **exact-arithmetic world-record lower bounds** on the ground-state energy per site $e_0(J_2/J_1)$ of the **infinite 2D square-lattice spin-1/2 $J_1$-$J_2$ Heisenberg antiferromagnet**
$$H = J_1 \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j + J_2 \sum_{\langle\!\langle i,j\rangle\!\rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad J_1 = 1,\ \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i,$$
valid simultaneously for **every periodic $L \times L$ torus with $L \ge L_0$ and the infinite thermodynamic limit** (explicitly proved by exact translation-invariant tiling / reflection-positivity / cluster-operator decomposition — ZERO finite-torus-only shortcuts).

## Primary & Secondary Targets
1. **Primary Flagship Target ($J_2/J_1 = 1/2$, maximally frustrated quantum spin liquid):**
   - Current exact-arithmetic baseline in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum/OPUS_STRIKE03_REPORT.md`: **`-10451/20000 = -0.52255`** (on a 12-site half-block).
   - Floating-point finite `10x10` torus SDP literature benchmark cited in `OPUS_STRIKE03_REPORT.md`: **`-0.510813`** (numerical float only, finite torus only).
   - Known variational / DMRG / VMC thermodynamic ground-state energy estimate: $\approx -0.4968$ to $-0.4977$.
   - **Goal:** Smash BOTH `-0.52255` AND `-0.510813` with an **exact-arithmetic, zero-float, infinite-lattice certified lower bound**! Push as high as symmetry-blocked 16-site ($4\times 4$), 18-site ($6\times 3$ / tilted $\sqrt{18}\times\sqrt{18}$), or 20-site exact integer Cholesky SOS + cluster-coupling / Anderson-decomposition / gauge optimization allows (target: **`> -0.506`**, ideally **`> -0.503`**!).
2. **Spin-Liquid Envelope ($J_2/J_1 \in \{2/5, 3/5\}$):**
   - Certify exact-arithmetic infinite-lattice lower bounds at $J_2/J_1 = 2/5$ and $J_2/J_1 = 3/5$ (and combine with $J_2/J_1 = 1/2$ via exact concavity of the ground-state energy $e_0(J_2)$ in $J_2$, since $e_0(J_2) = \inf_\psi \langle\psi| H_1 + J_2 H_2 |\psi\rangle$ is an infimum of affine functions of $J_2$!) to certify a continuous piecewise-linear exact rational lower-bound envelope over the ENTIRE putative spin-liquid window $J_2/J_1 \in [2/5, 3/5]$!
3. **Secondary Benchmark ($J_2 = 0$, unfrustrated 2D square-lattice Heisenberg antiferromagnet):**
   - Beat `opus_strike03_manybody_continuum`'s exact bound (`-0.68...` — inspect `OPUS_STRIKE03_REPORT.md` to confirm the exact prior rational!) with the upgraded symmetry-blocked cluster SOS engine (known thermodynamic energy $\approx -0.66944$; aim for `> -0.678`, ideally `> -0.674`!).

## Reference Codebases & Starting Assets (Read-Only)
- Your own 16-site exact integer Cholesky SOS engine (which just set the `-0.445942291` infinite 2D kagome world record with `19,305` integer pivots):
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/`
- Prior exact-arithmetic `J1-J2` and `square` reflection-positivity / cluster bounds:
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum/`

## Mathematical & Verification Architecture (Mandatory)
1. **Thermodynamic Validity Proof:** Write out explicitly the exact operator identity
   $$H_{L\times L} = \sum_{x \in (\mathbb{Z}/L\mathbb{Z})^2} \tau_x(H_{\text{cluster}}) + \text{(optional exact reflection-positivity / boundary gauge terms)}$$
   proving that the bond weights on every nearest-neighbor ($\langle i,j\rangle$) and next-nearest-neighbor ($\langle\!\langle i,j\rangle\!\rangle$) edge sum to $J_1$ and $J_2$ respectively across all translates $\tau_x$ for EVERY $L \ge L_0$, with ZERO overlap-counting error or finite-torus artifacts.
2. **Symmetry Reduction & Optimization:** Exploit total $S^z$, spin-flip ($Z_2$ at $S^z = 0$), and spatial cluster symmetry ($D_4$ for $4\times 4$, $D_2$ for $6\times 3$, or lattice automorphism group) to decompose the cluster Hamiltonian into small irreducible blocks. Optimize internal cluster bond weights / gauge parameters (subject to exact translation-sum = $J_1, J_2$) using numerical SDP / eigenvalue optimization (e.g. `scipy`, `numpy`, or `cvxpy`/`scs` in `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`), then rationalize all weights and shifts to exact rationals and extract exact integer Cholesky factors ($M = L D^{-1} L^T$ or scaled integer $S \cdot M = L L^T$ / `LDL^T` with strictly positive integer pivots!) just like `astra07_kagome_beat_446`.
3. **Zero-Float Exact Verifier (`verify_j1j2_exact.py`):**
   - Pure standard-library Python (`int`, `fractions.Fraction`, `struct`, `hashlib`, `json`, `zlib` — ZERO `float`, ZERO `numpy`/`scipy` in the verifier!).
   - Zero bare `assert` statements (use explicit `if not ...: raise RuntimeError(...)` so `-O` parity is exact).
   - Verifies: (a) exact tiling bond-count conservation for all $J_1$ and $J_2$ bonds, (b) exact block symmetry / orthogonality / basis reconstruction, (c) exact integer matrix identity $M_b = L_b D_b^{-1} L_b^T$ (or exact `L L^T` / `LDL^T` pivot positivity for every single pivot across every block!), (d) exact rational energy lower bound per site, (e) exact concavity chord envelope over $[2/5, 3/5]$.
   - **3x R4 Parity:** Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (3 runs each or 1 each + byte-identical SHA-256 stdout verification, 0 stderr bytes).
   - **Adversarial Mutation Suite (`mutations.py`):** `>= 24` distinct mutations covering bond-weight drift, shifted energy bound (`+1` in numerator), flipped pivot sign, zeroed pivot, corrupted off-diagonal entry, dropped symmetry block, basis non-orthogonality, truncated binary block, corrupted `meta.json` hash — `100%` rejected!
4. **Clean Storage & Lean Handoff:**
   - Store any large binary Cholesky blocks cleanly in `certificate/*.bin` + `meta.json` + `CERTIFICATE_SHA256SUMS` (ready for public HF dataset upload + lightweight `<2 MB` GitHub PR to `Foundation-0/physics0`, zero `.bin` bloat in git!).
   - Also emit a compact, self-contained **8-site or 12-site (e.g. $2\times 4$ or $3\times 4$) exact integer SOS handoff certificate** (with exact integer verifier `verify_handoff.py`) suitable for direct pure-`Init` Lean 4.37.1 formalization.

## Resource & Hygiene Discipline (Strict)
- **CPU-ONLY:** Always run with `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`. NEVER touch the GPU!
- **Memory Cap:** Keep peak RSS **`<= 4 GiB`** (the host has another active Lean check running concurrently; check `free -h` if running large sparse diagonalizations and prefer $S^z$-blocked / $D_4$-blocked matrices).
- **NO Lean builds (`lake build` / `leanchecker`)** in this worker (`lean.lock` is held by another worker).
- **NO git commits, pushes, or `gh` commands.** Write all deliverables strictly inside your working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/`).
- **Incremental Output Discipline:** Save scripts, `meta.json`, and progress milestones early and often; write the complete final report to `ASTRA11_J1J2_SPIN_LIQUID_REPORT.md` and `SHA256SUMS` before exiting.
