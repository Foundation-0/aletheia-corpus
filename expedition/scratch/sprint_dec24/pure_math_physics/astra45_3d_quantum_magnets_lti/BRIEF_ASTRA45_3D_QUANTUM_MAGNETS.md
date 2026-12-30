# Frontier Pure-Physics & Mathematical Optimization Strike: Exact-Rational 3D Frustrated Quantum Magnetism LTI Lower Bounds

## Mission
Establish the **first exact-rational, machine-checkable, zero-float Local-Translation-Invariant (LTI) / cluster-SDP ground-state energy lower bounds** for **3D frustrated spin-1/2 quantum magnets and 3D quantum spin liquids**, where quantum Monte Carlo suffers the sign problem and exact diagonalization is severely size-limited!

This directly extends the verified 1D/2D exact-rational certificate suites (`Foundation-0/physics0#40/#41/#42`, 54 certificates across Square, Shastry-Sutherland, Triangular, Kagome, Honeycomb, and 1D Chain) into **three-dimensional frustrated quantum magnetism** across four canonical 3D lattices:
1. **3D Pyrochlore $S=1/2$ Antiferromagnet ($J_1 = 1$, plus $J_1$-$J_2$ and Breathing Pyrochlore $J_A, J_B$):** Corner-sharing tetrahedra — the flagship 3D quantum spin liquid!
   - Exact cluster decompositions (Anderson tetrahedron bound $e_0 \ge -3/8 = -0.375$ per bond / $-3/4$ per site is the trivial 4-site baseline!).
   - Push to **larger multi-tetrahedron LTI / SDP-decomposed clusters**:
     - 7-site double-tetrahedron (2 corner-sharing tetrahedra, $2^7 = 128$ states, exact $SU(2)$ / $S^z$ block-diagonalization -> tiny exact-rational blocks!),
     - 10-site supertetrahedron / 3-tetrahedron star / 12-site hexagonal-loop pyrochlore cluster ($S^z$ + point-group symmetry reduction + SDP-optimized edge weights / LTI decomposition!),
     - **Breathing Pyrochlore** ($J_A = 1$, $J_B \in \{0.2, 0.5, 0.8, 1.0\}$) and **Pyrochlore $J_1$-$J_2$** ($J_2/J_1 \in \{-0.25, 0, 0.1, 0.25\}$).
2. **3D Hyperkagome $S=1/2$ Antiferromagnet ($\text{Na}_4\text{Ir}_3\text{O}_8$ geometry):** Corner-sharing triangles in 3D (degree-4 lattice, 12-site unit cell, 10-site / 12-site / 13-site hyperkagome loop & multi-triangle clusters + exact Anderson triangle baseline $-3/8$ per bond / $-1/2$ per site!).
3. **3D Simple-Cubic $J_1$-$J_2$ ($S=1/2$) Antiferromagnet:** Highly frustrated 3D phase diagram around $J_2/J_1 \in \{0, 0.2, 0.25, 0.3, 0.5\}$ (plaquette / 8-site unit cube / 12-site double-cube exact LTI + SDP-optimized bond/plaquette weights!).
4. **3D BCC $J_1$-$J_2$ or 3D FCC $S=1/2$ Antiferromagnet** (tetrahedral/octahedral clusters on FCC — famously frustrated 3D lattice with edge-sharing tetrahedra and octahedra, Anderson tetrahedron vs 6-site octahedron vs 8-/10-/12-site exact LTI cluster SDP!).

## Mandatory Method & Verification Discipline
1. **Strict Prior-Art Calibration (`N0` / `N1` / `N2` — Law 4):**
   - Check published ground-state energy lower bounds AND variational/DMRG/VMC/FRG/ED upper estimates for 3D Pyrochlore (e.g., Hagymasi et al. 2021 PRL, Astrakhantsev et al. 2021 PRX, Schäfer et al. 2020/2023, Iqbal et al., Anderson 1951/1956, Wittmann/Tarrataca/Kull/Schuch/Barthel/Hübener LTI/RDM bounds), Breathing Pyrochlore, 3D Hyperkagome (Lawler et al., Bergholtz et al., Zhou et al., Iqbal et al.), 3D Simple-Cubic $J_1$-$J_2$ (Majumdar & Datta, Farnell et al., Oitmaa, Anderson/RDM), and 3D FCC!
   - Record EVERY cited benchmark bound (with exact source, method, normalization — per site vs per bond, $S=1/2$ $\mathbf{S}_i\cdot\mathbf{S}_j$ vs Pauli $\boldsymbol{\sigma}_i\cdot\boldsymbol{\sigma}_j$ — NEVER conflate $1/4$ factors!) in `PRIOR_ART_3D_MAGNETS.md`.
   - Tag novelty conservatively:
     - `N0`: known exact bound reproduced (e.g. Anderson 4-site tetrahedron or 3-site triangle control).
     - `N1`: first exact-rational machine-checkable certificate matching/confirming a known analytical or floating-point lower bound, OR exact-rational multi-cluster LTI bound beating Anderson on a lattice/parameter where exact-rational certified bounds were not previously published.
     - `N2`: ONLY if strictly improving the best published *certified* ground-state energy **lower bound** (verified against full-text prior art, with explicit separation from Anderson AND from exact-rational smaller-cluster LTI bounds!).
2. **Exact-Rational Zero-Float Certificates (`certificates/*.json`):**
   - Use **exact operator decomposition** of the infinite 3D lattice Hamiltonian $H = \sum_\alpha H_\alpha$ (with explicit verified translation/symmetry covering multiplicity so EVERY nearest-neighbor $J_1$ and next-nearest-neighbor $J_2$ bond in the 3D crystal is covered with **exact rational total weight equal to $J_1$ or $J_2$**!).
   - Verify the covering identity **explicitly on a periodic 3D supercell** (e.g. $2\times 2\times 2$ or $3\times 3\times 3$ Bravais supercell with periodic boundary conditions) so there is **ZERO possibility of bond-overcounting or missing-bond errors**!
   - For each cluster Hamiltonian $H_\alpha$ (block-diagonalized in exact rational total-$S^z$ + spatial/spin-flip symmetry sectors using exact rational orthonormal or integer-scaled bases $P^\top P = D$!), certify $H_\alpha - E_\alpha I \succeq 0$ via **exact rational $LDL^\top$ (`int` / `fractions.Fraction`)** with ALL diagonal pivots strictly $\ge 0$ (`0` floats anywhere in verified certificates!).
   - **Aim for 16 to 24 exact-rational certificates** spanning all 4 3D lattices (including mandatory `N0` Anderson controls on each lattice AND deep multi-site LTI/SDP-optimized bounds!).
   - **Explicit Cross-Check:** Verify every certified lower bound $e_{\mathrm{LB}}$ is **strictly $\le$ an explicit exact-rational variational upper bound $e_{\mathrm{var}}$** (e.g. dimer/Neel/plaquette/tetrahedron product or exact finite-torus ground state computed independently in exact rational arithmetic or verified Rayleigh quotient $\langle \psi | H | \psi \rangle / \langle \psi | \psi \rangle$!), proving **ZERO sign errors and ZERO over-claiming**!
3. **Standalone Pure-Stdlib Verifier, Mutation Suite, & `3x R4` Parity:**
   - Write `verify_3d_magnets.py` (pure Python stdlib `int`/`Fraction`, ZERO external imports, ZERO floats, ZERO bare `assert`s):
     - Reconstructs the 3D crystal Bravais lattices (Pyrochlore, Breathing Pyrochlore, Hyperkagome, Simple-Cubic $J_1$-$J_2$, FCC) from scratch on periodic 3D supercells and verifies exact bond-weight covering for every certificate!
     - Reconstructs the exact cluster Hamiltonians $H_\alpha$ from scratch from spin-1/2 Pauli operators (zero precomputed matrix trust!), checks basis orthogonality $P^\top P = D$ (diagonal positive integer), checks block transform $P^\top (H_\alpha - E_\alpha I) P = L D_{\mathrm{ldl}} L^\top$ with all $D_{\mathrm{ldl}} \ge 0$, and verifies exact rational variational upper-bound sandwich $e_{\mathrm{LB}} \le e_{\mathrm{var}}$!
     - Checks `SHA256SUMS` integrity and produces deterministic JSON output.
   - Write `mutate_3d_magnets.py` (pure Python stdlib, ZERO bare `assert`s): runs `>= 150` distinct negative mutation attacks (perturbing energy bound $+10^{-6}$ above true min eigenvalue, breaking bond covering weights, corrupting $L$ or $D_{\mathrm{ldl}}$ pivot signs, breaking symmetry basis orthogonality, swapping $J_1/J_2$ signs, tampering supercell periodicity, corrupting JSON/SHA256) achieving **100% kill rate (`0` survivors)**.
   - Run **3x R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on BOTH `verify_3d_magnets.py` and `mutate_3d_magnets.py`: exit `0`, `0` stderr, byte-identical JSON output across all 3 runs, sealed in `R4.json` and `SHA256SUMS` (`sha256sum -c SHA256SUMS` OK).
4. **Compute & Payload Hygiene:**
   - **Pure CPU ONLY** (`CUDA_VISIBLE_DEVICES=""`, NEVER touch GPU — another experiment owns the RTX 3080!).
   - Keep working memory modest (`< 4 GiB` RAM, use `scipy`/`numpy`/`cvxpy`/`scs`/`clarabel` inside `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` ONLY for solving/generating certificates, then convert strictly to exact `int`/`Fraction` and verify with **pure system `python3 -I -B`** zero-external-dep verifier!).
   - Keep total `certificates/` size compact (`< 4 MiB` total!) so the audited package can be shipped directly to `Foundation-0/physics0` and `ahrazzle/frustrated-quantum-magnet-certificates` v3.
   - Write the complete, brutally honest summary report to **`ASTRA45_3D_MAGNETS_REPORT.md`** (with exact rational fractions AND 6-digit decimals, exact gaps vs Anderson and vs best published variational/DMRG/VMC energies, full per-certificate novelty tags, and honest limitations!).
