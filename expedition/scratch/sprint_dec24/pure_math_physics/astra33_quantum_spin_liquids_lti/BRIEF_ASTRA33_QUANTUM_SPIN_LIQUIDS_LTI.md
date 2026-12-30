# ASTRA-33: Exact-Rational Thermodynamic-Limit ($N \to \infty$) Ground-State Energy Bounds for 2D Quantum Spin-Liquid Magnets (Shastry–Sutherland & Triangular $J_1$–$J_2$)

**Working directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra33_quantum_spin_liquids_lti/`
**Target report:** `ASTRA33_SPIN_LIQUIDS_REPORT.md`
**Hardware:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, max 4 worker threads, keep RAM strictly `< 4 GiB` so GPU jobs on this host are never starved!).

## 1. Scientific Goal (High-Impact Condensed Matter & Quantum Many-Body Physics)

Two of the most important real quantum spin-liquid (QSL) Hamiltonians in modern condensed-matter physics are:
1. **2D Spin-1/2 Shastry–Sutherland Heisenberg Antiferromagnet** (real material $\text{SrCu}_2(\text{BO}_3)_2$):
   $$H_{\text{SS}} = J \sum_{\langle i,j \rangle_{\text{sq}}} \mathbf{S}_i \cdot \mathbf{S}_j + J' \sum_{\langle\langle i,j \rangle\rangle_{\text{dimer}}} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i, \quad J'=1.$$
   - Exact analytical control: for $J/J' \le 1/2$, the exact product of orthogonal dimer singlets gives $e_0 = -3/8$ per spin!
   - Open frontier (exact dimer → plaquette singlet → putative QSL window $0.76 \lesssim J/J' \lesssim 0.82$ → Néel): target couplings $J/J' \in \{1/2\text{ [exact control]}, 27/40=0.675, 7/10=0.70, 3/4=0.75, 39/50=0.78, 4/5=0.80, 17/20=0.85, 1\}$.
2. **2D Spin-1/2 Frustrated Triangular-Lattice $J_1$–$J_2$ Heisenberg Antiferromagnet** (real QSL candidate materials $\text{KYbSe}_2$, $\text{YbZn}_2\text{GaO}_5$, $\text{NaYbSe}_2$):
   $$H_{\text{Tri}} = J_1 \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j + J_2 \sum_{\langle\langle i,j \rangle\rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i, \quad J_1=1.$$
   - Putative $U(1)$ Dirac / $\mathbb{Z}_2$ QSL regime is $0.06 \lesssim J_2/J_1 \lesssim 0.16$ (between $120^\circ$ Néel and stripe antiferromagnet).
   - Target couplings: $J_2/J_1 \in \{3/50=0.06, 1/10=0.10, 1/8=0.125, 3/20=0.15, 1/5=0.20\}$ (plus $J_2=0$ control).

**Objective:** Produce **rigorous, zero-float, exact-rational (`int`/`Fraction`) thermodynamic-limit ($N \to \infty$) ground-state energy lower bounds** (via translation/point-group-invariant LTI cluster decomposition + symmetry-reduced exact-rational $LDL^\top$/Cholesky certificates on 12–16 site clusters!) AND matched **exact-rational finite-tile variational upper bounds** (exact-rational Rayleigh quotients on periodic tiles that give honest certified two-sided windows `[e_lb, e_ub]`), establishing verifiable `N1`/`N2` world records across the QSL regimes of both models!

## 2. Mandatory Live Prior-Art Survey FIRST (2026-12-30, ZERO Title-Memory!)

Before writing any novelty label (`N0`/`N1`/`N2`), perform a thorough live search of Zenodo (especially 2025–2026 exact-rational cluster-RDM / LTI / SDP certified lower-bound preprints!), arXiv, PRX, SciPost, and PRB for:
- Exact-rational OR floating-point thermodynamic-limit / finite-torus certified lower bounds on the **2D Shastry–Sutherland model** (check Wang et al., Kull et al., Zenodo 2025–2026, Anderson bounds, dimer/plaquette cluster bounds!).
- Exact-rational OR floating-point thermodynamic-limit / finite-torus certified lower bounds on the **2D Triangular $J_1$–$J_2$ Heisenberg model** (check Zenodo `25643657`, `25027064`, `25526038`, `25563872`, `25774407`, Kull et al. PRX 2024, Wang et al. PRX 2024 / SciPost 2026, and any 2025–2026 triangular $J_1$–$J_2$ SDP/LTI postings!).
- Record every located DOI/arXiv/URL, exact Hamiltonian convention ($S=\sigma/2$ vs $\sigma$, per-site vs per-bond, $J=1$ vs $J'=1$), finite-size vs thermodynamic-limit scope, and exact bound value in **`PRIOR_ART_SPIN_LIQUIDS.md`**.
- Tag EVERY single certificate honestly:
  - `N0`: equal or tighter certified TL bound located, or exact analytical control ($J/J'=1/2$ Shastry–Sutherland).
  - `N1`: first rigorous exact-rational TL lower bound located at this coupling (explicitly noting whether linear interpolation from published points gives a weaker bound!).
  - `N2`: strictly improves an earlier published exact-rational or floating-point TL lower bound located in the literature.

## 3. Exact Mathematical Method & Day-0 Soundness Hardening

1. **Cluster LTI Decomposition (Thermodynamic Limit $N \to \infty$):**
   - For each lattice (Shastry–Sutherland: 4-site square unit cell with alternating diagonal dimers; Triangular $J_1$–$J_2$: 1-site Bravais unit cell with 6 NN and 6 NNN bonds per site), construct a finite cluster $\Lambda$ (12 to 16 sites — e.g., $4\times 4$ 16-site Shastry–Sutherland block preserving full $D_4$/glide symmetry and exact dimer structure; 12–16 site symmetry-rich triangular cluster!) and an exact-rational decomposition of the translation-invariant infinite-lattice Hamiltonian density into shifted/symmetry-related copies of a local cluster operator $W$:
     $$h_{\text{cell}} = \frac{1}{|G|} \sum_{g \in G} \sum_{\text{shifts}} (\text{exact-rational gauge terms}) \implies \frac{H_N}{N} - e_{\text{lb}} I = \frac{1}{N_{\text{cells}}} \sum_R T_R(W - e_{\text{lb}} \cdot n_{\text{cell}} I) \succeq 0.$$
   - **CRITICAL:** Prove from first principles in `ASTRA33_SPIN_LIQUIDS_REPORT.md` that:
     1. Every bond in the infinite lattice (NN and NNN/dimer) receives **exact** target coupling weight ($J, J'$ or $J_1, J_2$) when summed over lattice translations + point group $G$, AND every added multi-spin / gauge operator (2-spin, 3-spin, 4-spin $SU(2)$-invariant singlet/permutation/chiral terms) sums to **identically zero** under lattice translation + symmetry averaging (including an explicit **periodic torus bookkeeping check** `--torus-check` on finite periodic tori!).
     2. Because $W$ is $SU(2)$-invariant and spin-flip symmetric, checking $W - e_{\text{lb}} I \succeq 0$ on the middle $S^z$ sector ($S^z = 0$ for even $n$, $S^z = \pm 1/2$ for odd $n$) is necessary and sufficient for global positivity on all $2^n$ states! (Prove this elementary $SU(2)$ highest-weight ladder fact concisely!)
2. **Numerical Optimization + Exact Rationalization:**
   - Use fast NumPy/SciPy (from `$HOME/.venvs/aletheia-gpu/bin/python3` or pure Python / Clarabel / SCS / CVXPY / custom projected dual / augmented Lagrangian / bundle SDP solver — check what solvers are installed in `$HOME/.venvs/aletheia-gpu`!) inside the middle-$S^z$ + spatial-symmetry irrep blocks to find tight dual LTI gauges $W$, keeping total runtime comfortably under 25 minutes and peak RAM `< 4 GiB`!
   - Rationalize all gauge coefficients cleanly (small denominators, e.g. $\le 10^7$), add a small rigorous safety margin, and prove exact positivity $M_b \succeq 0$ of every symmetry block via **pure-stdlib zero-float exact integer/rational $LDL^\top$** (or exact integer Cholesky with exact overflow-free arbitrary-precision integers!).
3. **Day-0 Verifier Soundness Architecture (Zero Known Bugs!):**
   - Write **`verify_spin_liquids_lti.py`** in 100% pure Python standard library (**ZERO `float`, ZERO `math`, ZERO `numpy`, ZERO bare `assert`s** — use explicit `require(cond, msg)` raising `ValueError`!).
   - Build in ALL five soundness hardenings from Day 0:
     1. **Arbitrary-precision integer arithmetic ONLY** (or if any bit-packing is used, an explicit, mathematically proved exact-overflow guard BEFORE packing AND before every row/column operation!). Better yet: use clean arbitrary-precision exact integers directly or verify every packing bound strictly!
     2. **Strict JSON duplicate-key rejection** (`object_pairs_hook=unique_fields` at every nesting depth) + `parse_float` / `parse_constant` rejecting all floats/NaN/Inf.
     3. **Strict exact-key-set checks** on every certificate and coupling dictionary (rejecting unknown extra couplings or omitted fields).
     4. **Strict `is_int` (`type(x) is int`, rejecting `bool`)** on ALL permutation indices, coordinates, denominators, and coefficients.
     5. **Strict positive tile checks** (`lx > 0 and ly > 0`) for variational upper-bound certificates.
   - Include `--torus-check` independently verifying exact infinite-lattice / periodic-torus cancellation of every gauge term!
4. **Mutation & Boundary Audit (`mutate_spin_liquids_lti.py`):**
   - Test `>= 200` targeted mutations (tampered `e_lb`, tampered denominator, flipped coupling, non-canceling gauge term, broken symmetry permutation, corrupted block, PLUS all 5 schema/boundary edge cases: duplicate JSON key, boolean permutation index, unknown coupling, negative tile dims, out-of-range indefinite matrix!) -> **`100%` killed, `0` survivors**!
5. **`3× R4` Byte-Identical Receipts & `SHA256SUMS`:**
   - Run `verify_spin_liquids_lti.py`, `verify_spin_liquids_lti.py --torus-check`, and `mutate_spin_liquids_lti.py` under all three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming byte-identical stdout and empty stderr across all three!
   - Save `verification.txt`, `torus_verification.txt`, `mutation_audit.txt`, and `SHA256SUMS` (strictly zero `/home/` host paths, zero internal IDs, zero model/CLI/vendor names!).

## 4. Deliverables

In `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra33_quantum_spin_liquids_lti/`:
- `certificates/` (all exact-rational lower & upper bound JSONs for Shastry–Sutherland and Triangular $J_1$–$J_2$)
- `verify_spin_liquids_lti.py` (pure-stdlib zero-float hardened verifier)
- `mutate_spin_liquids_lti.py` (comprehensive mutation + boundary suite)
- `PRIOR_ART_SPIN_LIQUIDS.md` (live 2026-12-30 survey with DOIs/URLs & exact conventions)
- `ASTRA33_SPIN_LIQUIDS_REPORT.md` (complete theorems, proofs, tables comparing `[e_lb, e_ub]` vs prior bounds & DMRG/QMC/VMC estimates across the QSL phases, novelty tags, verification receipts)
- `verification.txt`, `torus_verification.txt`, `mutation_audit.txt`, `SHA256SUMS`
