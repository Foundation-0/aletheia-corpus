# Frontier Ultra Blitz — Rigorous Zero-Float Thermodynamic-Limit Ground-State Energy Lower Bounds for 2D Frustrated Quantum Magnets (Square, J1-J2, Kagome Spin Liquid, Triangular) & 2D Fermi–Hubbard Model via Operator-SOS / 2-RDM Hierarchies + Pure-Init Lean 4.37.1

You are an elite condensed-matter theoretical physicist, quantum many-body semidefinite optimization specialist, and Lean 4 formalization engineer. You have full local compute (`CPU`, `Python`, `C/C++/gcc/g++`, `Lean 4.37.1` at `lean` / `lake` / `$HOME/.local/bin/leanchecker`, network read access to arXiv/published condensed-matter benchmark papers).

## Workspace & Hard Resource Guardrails
- Write all code, certificates, logs, verifiers, Lean files, and the final report inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door80_manybody_thermodynamic_sdp/`
- **STRICT HOST RESOURCE SAFETY (DO NOT OOM THE MACHINE):**
  - Keep peak RSS strictly `<= 2.5 GiB` at all times! Limit parallelism to `<= 2` CPU threads (`OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`).
  - Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Mission: Zero-Float, Rational-Certified Thermodynamic-Limit Ground-State Lower Bounds (and Variational Brackets) for Grand-Challenge Strongly Correlated Quantum Systems
Standard variational methods (DMRG, PEPS, neural quantum states, QMC) only yield **upper bounds** (or sign-problem-limited estimates) on ground-state energy per site $e_0 = \lim_{N \to \infty} E_0(N)/N$. Conversely, **local-Hamiltonian operator sum-of-squares (SOS) / reduced-density-matrix (RDM) semidefinite relaxations** (Anderson 1951, Tarrach–Valentí, Baumgratz–Plenio `arXiv:1106.5275`, Mazziotti 2-RDM, Kull–Schuch–Dive–Navascués `arXiv:2212.03014`, Wang–et al. `arXiv:2310.05844`) yield **provable thermodynamic-limit LOWER BOUNDS** valid for the infinite $N \to \infty$ lattice!

Fetch the exact published thermodynamic lower-bound benchmarks (and DMRG/QMC reference estimates) from arXiv/literature, recording exact citations, URLs, and UTC retrieval timestamps, and produce **100% zero-float, exact rational ($\mathbb{Q}$) certified thermodynamic-limit lower bounds** — proved via explicit exact rational Hermitian LDLᵀ/Cholesky PSD certificates (`H_eff - e_LB * I = L D L†` with exact rational `D >= 0` or exact zero-remainder cluster decomposition `H_inf = ∑_T U_T H_cluster U_T†`) — across FIVE grand-challenge models:

1. **2D Square-Lattice Spin-1/2 Heisenberg Antiferromagnet** ($H = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$, with $\mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i$):
   - Compare against exact Anderson cluster bounds (`2`-site `-0.75`, `4`-site `-0.75`, `2×3`/`3×3`/`4×4` weighted bond decompositions) AND published RDM-SDP thermodynamic lower bounds (Baumgratz–Plenio, Kull–Schuch–Dive–Navascués `2212.03014`, Wang et al. `2310.05844`) and QMC reference (`-0.669437`).
   - Exploit **translation-invariance + $SU(2)$ spin-rotation + $D_4$ lattice symmetry + reweighted bond/plaquette Hamiltonians + overlapping-marginal compatibility (`Kull–Schuch–Dive–Navascués` dual operator-SOS multipliers $\Lambda$ whose infinite-lattice sum cancels identically!)** to push the exact rational thermodynamic lower bound as close to `-0.669437` as possible (strictly certified in exact $\mathbb{Q}$, zero floats)!

2. **2D Frustrated Square-Lattice $J_1$–$J_2$ Heisenberg Antiferromagnet** ($J_2/J_1 \in \{0.25, 0.45, 0.50, 0.55, 0.60, 1.0\}$, especially the maximally frustrated spin-liquid regime $J_2/J_1 = 0.50$ where QMC suffers a severe sign problem!):
   - Certify sharp, exact rational thermodynamic-limit lower bounds across the entire $J_2/J_1$ phase diagram using symmetry-adapted operator-SOS / overlapping-cluster duals, beating naive Anderson cluster bounds by a wide margin and comparing against published RDM-SDP / DMRG / VMC benchmarks!

3. **2D Kagome-Lattice Spin-1/2 Heisenberg Antiferromagnet** (the iconic quantum spin liquid candidate; DMRG reference $e_0 \approx -0.4386$ per site):
   - Use exact triangle, bowtie, hexagon, star-of-David (`6`-site / `9`-site / `12`-site) overlapping-cluster operator-SOS duals with exact $SU(2)$ + $D_6$ symmetry reduction to certify rigorous zero-float rational thermodynamic lower bounds! Push aggressively toward (or past!) published rigorous thermodynamic lower bounds!

4. **2D Triangular-Lattice Spin-1/2 Heisenberg Antiferromagnet** (geometric frustration benchmark; DMRG/QMC reference $e_0 \approx -0.551$ per site):
   - Certify rigorous zero-float rational thermodynamic lower bounds via overlapping triangle / diamond / hexagon / 7-site star operator-SOS duals with $SU(2) \times D_6$ symmetry!

5. **2D Square-Lattice Spin-1/2 Fermi–Hubbard Model** ($H = -t \sum_{\langle i,j\rangle, \sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.}) + U \sum_i n_{i\uparrow} n_{i\downarrow}$, the canonical high-$T_c$ cuprate superconductivity model — severe QMC sign problem away from half-filling!):
   - Certify rigorous zero-float rational thermodynamic-limit lower bounds on $e_0(\mu, U/t)$ (grand-canonical $\hat{H} - \mu \hat{N}$, and Legendre-transformed fixed-density $n = 1.0$ half-filling and $n = 0.875$ doped cuprate regime!) at $U/t \in \{0, 2, 4, 8, 12\}$ using exact rational fermionic Jordan–Wigner / 2-RDM / plaquette operator-SOS dual certificates!
   - Also certify **exact rational variational UPPER bounds** (explicit finite-cluster/product/RVB/dimer states with exact rational expectation values!) so EVERY model has a **100% zero-float certified `[e_LB, e_UB]` rigorous bracket**!

## Exact Operator-SOS Zero-Float Certification & Pure-Init Lean 4.37.1 Formalization
1. **Exact Rational Dual Certification (ZERO FLOATS in Final Verification):**
   - Solve the dual operator-SOS / RDM-SDP problem in floating-point (`scipy`/`cvxpy`/custom C/Python solver), project the dual multipliers cleanly to exact rationals (`fractions.Fraction`), add a tiny exact rational shift $\epsilon \in \mathbb{Q}_{>0}$ if needed so `M_dual = H_eff - e_LB * I + ∑_a λ_a (O_a - T_a(O_a))` is strictly positive definite, and verify EVERY symmetry block of `M_dual` via **exact integer/rational LDLᵀ factorization (`D_i > 0` for all pivots, exact matrix equality `L D L† = M_dual`)** AND **exact algebraic telescope cancellation `∑_x (O_a(x) - T_a(O_a)(x)) = 0`**!
2. **Pure-`Init` Lean 4.37.1 Formalization (`ManyBodyRdmCert.lean`):**
   - Write a self-contained pure-`Init` Lean 4.37.1 module `ManyBodyRdmCert.lean` (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, compiled with `lean -j1 -M 1500 -DwarningAsError=true`) formally proving:
     - Exact finite-dimensional Hermitian/symmetric `LDLᵀ` positivity soundness (`∀ i, D_i ≥ 0 → vᵀ (L D Lᵀ) v ≥ 0`);
     - Exact Anderson–Tarrach–Kull–Schuch translation-invariant cluster-decomposition + zero-sum telescoping-operator thermodynamic lower-bound theorem (`∀ N ≥ L, E_0(N)/N ≥ e_LB`);
     - Exact grand-canonical Legendre-transform lower-bound theorem (`e_0(n) ≥ sup_μ (e_GC(μ) + μ n)`) for the Fermi–Hubbard model;
     - Exact finite-state variational Rayleigh–Ritz upper-bound bracketing theorem (`e_LB ≤ e_0 ≤ e_UB`)!
3. **Independent Zero-Float Python Verifier (`verify_manybody_sdp_exact.py`) + 3x R4 Parity (`run_r4_all.py`):**
   - 100% pure-stdlib Python (`int`, `fractions.Fraction`, `hashlib`, `json`) — ZERO floats, ZERO bare `assert`s (raise explicit `ValueError`), ZERO external libraries!
   - Independently rebuilds every cluster Hamiltonian (`Square`, `$J_1$–$J_2$`, `Kagome`, `Triangular`, `Fermi–Hubbard`) from scratch in exact rational Pauli/Jordan–Wigner algebra, checks exact translation-telescope cancellation to `0`, checks exact `L D Lᵀ = M_dual` with `D_i ≥ 0` across every symmetry block, checks every variational upper bound, and rejects `100%` of comprehensive semantic mutations!
   - Run full **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical stdout SHA-256 across all 3 modes; save `R4.txt` and `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
4. **Honest Novelty Accounting (`N0` / `N1` / `N2` / `OBSTRUCTION`):**
   - Tag `N1` ONLY for strict improvements over the named live published thermodynamic lower-bound benchmarks (citing exact arXiv/paper, table/fig/value, old bound, new exact rational certified bound). Tag exact rational certification of known bounds or stricter-than-Anderson-but-below-largest-GPU-SDP bounds honestly with exact gap ratios (`e_LB / e_DMRG`), never inflating novelty!
   - ZERO internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`), host `[REDACTED_SECRET:unix_home_path]` paths, or model/CLI names in the report or code!

## Required Output Deliverable
Write a publication-grade final report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door80_manybody_thermodynamic_sdp/DOOR80_MANYBODY_THERMODYNAMIC_SDP_REPORT.md`
containing complete comparator tables for all 5 quantum many-body models (`[e_LB, e_UB]` exact rational brackets vs published rigorous lower bounds & DMRG/QMC references), exact finite-cluster `OBSTRUCTION` gaps, full reproduction commands, `3x R4` SHA-256 + mutation counts, and the `ManyBodyRdmCert.lean` theorem index & Lean 4.37.1 compile receipt.
