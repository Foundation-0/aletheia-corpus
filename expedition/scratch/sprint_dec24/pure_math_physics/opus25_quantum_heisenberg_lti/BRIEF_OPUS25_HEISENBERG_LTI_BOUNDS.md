ALETHEIA-SCOPE: pure-lean

# Frontier Mathematical Physics Strike: Exact-Rational Thermodynamic-Limit Ground-State Energy Lower Bounds for 2D Frustrated Spin-1/2 Heisenberg Antiferromagnets

## Mission
Establish **unconditional, exact-rational, thermodynamic-limit ($N \to \infty$) ground-state energy-per-site lower bounds** for the iconic frustrated 2D quantum spin-1/2 Heisenberg antiferromagnets — specifically the **kagome lattice** and the **frustrated square-lattice $J_1$–$J_2$ Heisenberg antiferromagnet** (especially the maximally frustrated spin-liquid regime $J_2/J_1 \in \{0, 0.25, 0.5, 0.6, 1.0\}$, plus the **triangular lattice** if feasible) — using **Local Translation-Invariant (LTI) / cluster-gauge operator decompositions** certified purely in exact integer/rational (`int`/`Fraction`) arithmetic with ZERO floating-point operations in the final proof verifier.

We want **genuine new certified mathematical-physics advances** (either strictly improving the sharpest published rigorous thermodynamic lower bounds, OR delivering the first computer-assisted **exact-rational** zero-float certificates matching/surpassing floating-point SDP bounds from the literature, with honest `N0`/`N1`/`N2` accounting).

## Core Mathematical Structure (Zero Finite-Size Error!)
Let $H = \sum_e J_e \mathbf{S}_i \cdot \mathbf{S}_j$ (explicitly state and lock the convention: $\mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i$, so a singlet has $\mathbf{S}_i \cdot \mathbf{S}_j = -3/4$ and a triplet $+1/4$; also report converted values if comparing against papers using $\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j = 4 \mathbf{S}_i \cdot \mathbf{S}_j$!).

For any finite cluster $C$ of spins on an infinite periodic lattice $\Lambda$ with translation group $\mathcal{T}$ (and optional point-group symmetries $\mathcal{G}$):
1. Suppose $W$ is an exact-rational Hermitian operator supported on $C$ such that its lattice translate average equals the exact infinite-lattice Hamiltonian density:
   $$\frac{1}{|U|} \sum_{t \in \mathcal{T}} \tau_t(W) = H_{\Lambda}$$
   (meaning $W = h_C + \sum_k c_k \Delta_k$ where $h_C$ sums over translates to $H_\Lambda$, and each gauge operator $\Delta_k$ satisfies $\sum_{t \in \mathcal{T}} \tau_t(\Delta_k) = 0$ identically — for instance $\Delta_k = A - \tau_v(A)$ for ANY Hermitian operator $A$ supported inside an overlap $C \cap \tau_{-v}(C)$, including 2-spin bonds $\mathbf{S}_i \cdot \mathbf{S}_j$, 3-spin terms, and **4-spin dimer-dimer / plaquette-exchange operators $(\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l)$**!).
2. If $W - e_{\mathrm{lb}} \, I_C \succeq 0$ on the finite cluster Hilbert space $\mathcal{H}_C = (\mathbb{C}^2)^{\otimes |C|}$, then for **EVERY** finite periodic lattice of arbitrary size $N$ containing translates of $C$ (and hence in the thermodynamic limit $N \to \infty$), the exact ground-state energy per site satisfies:
   $$e_0(\Lambda) \ge e_{\mathrm{lb}}.$$
3. **Exact Rational Positivity Certification (Zero Floats!):**
   - Because $H$ and all $SU(2)$-invariant multi-spin products ($\mathbf{S}_i \cdot \mathbf{S}_j$, $(\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l)$) commute with total $S^z$ and total $\mathbf{S}^2$ (and spatial symmetries of $C$), $W - e_{\mathrm{lb}} I_C$ block-diagonalizes into small rational symmetric matrices (real symmetric in the computational $S^z$ basis, or even smaller irreducible $SU(2)$ / point-group blocks!).
   - Better yet: by spin-flip symmetry ($S^z \leftrightarrow -S^z$), only $S^z \ge 0$ sectors need checking — and by $SU(2)$ invariance, **positivity on the single $S^z = 0$ sector (for even $|C|$) or $S^z = 1/2$ sector (for odd $|C|$) IMPLIES positivity on ALL other $S^z$ sectors!** (PROVE this standard lowering-operator $S^-$ lemma explicitly in the report AND check it in the verifier!)
   - Even better: inside the $S^z = 0$ (or $1/2$) sector, you can exploit exact rational orthogonal/congruence decomposition under cluster spatial symmetries (e.g. dihedral/reflection/inversion involutions with entries in $\{-1, 0, +1\}$) so every block is modest enough that **exact rational $LDL^\top$** (all $D_{ii} \ge 0$ verified in pure `int`/`Fraction`, or exact rational congruence $P^\top (W - e_{\mathrm{lb}} I) P = L D L^\top$ with zero floating-point division!) runs in seconds!

## Mandatory Execution Plan (Incremental Cadence — Keep Deliverables Clean)

### Phase 0: Full-Text Prior-Art Harvest (`PRIOR_ART_HEISENBERG_LTI.md`)
Before optimizing anything, perform a thorough literature check (arXiv / web via `curl` or python in `/tmp/heis_src/`) for the sharpest published **rigorous thermodynamic-limit lower bounds** on:
- **2D Kagome Spin-1/2 Heisenberg Antiferromagnet** (Anderson `-0.50`, Tarrach–Valenti, Barthel–Hübener 2012 `PRL 108, 200404`, Baumgratz–Plenio 2012, Kull–Schuch–Bény 2024 `PRL 132, 116501` / `arXiv:2212.03014`, Wang–Christensen–... 2024 `arXiv:2310.05844`, plus any 2025–2026 arXiv papers!).
- **2D Square-Lattice $J_1$–$J_2$ Spin-1/2 Heisenberg Antiferromagnet** at $J_2/J_1 \in \{0, 0.25, 0.5, 0.6, 1.0\}$ (Anderson, Barthel–Hübener 2012, Kull–Schuch–Bény 2024, Wang et al. 2024, 2025–2026 updates).
- **2D Triangular Spin-1/2 Heisenberg Antiferromagnet** & **1D Heisenberg / Majumdar–Ghosh reference case**.
Record exact conventions ($\mathbf{S}_i \cdot \mathbf{S}_j$ vs $\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j$), exact cluster sizes, exact published bounds, whether published bounds used floating-point SDPs or exact arithmetic, and best known variational/DMRG upper bounds (`e_0` window!). Do NOT claim novelty unless verified against exact published numbers (`N0` default!).

### Phase 1: Exact Reference Cases + Dual Search Engine (Scratch in `/tmp/heis_work/`)
You may use `scipy`/`numpy` (from system `python3`, strictly CPU-only) ONLY in `/tmp/heis_work/` to discover optimal gauge coefficients $c_k$ (via cutting-plane / analytic-center / subgradient / BFGS / SDP / Lanczos over the lowest eigenvalue of $W(c)$ on the $S^z = 0$ or $1/2$ symmetry blocks!).
- First verify the pipeline on two exact reference cases:
  1. **1D Majumdar–Ghosh chain ($J_2/J_1 = 1/2$):** exact lower bound $e_0 \ge -3/8$ certified by a 3-site cluster (sanity check matching exact ground state!).
  2. **1D Spin-1/2 Heisenberg chain:** certify a sharp exact-rational lower bound approaching Bethe Ansatz $e_0 = \frac{1}{4} - \ln 2 \approx -0.44314718056$.
- Then push the **2D frontier** aggressively:
  1. **2D Kagome Spin-1/2 Heisenberg Antiferromagnet:** Use rich overlapping clusters (e.g., 12-site kagome star / 12-site 2×2 unit-cell patch / 15-site or 18-site cluster if symmetry-block $LDL^\top$ stays fast!) with ALL symmetry-respecting zero-sum 2-spin AND 4-spin dimer-dimer / plaquette-exchange gauge shifts $\Delta_k = A - \tau_v(A)$! Can you push past Anderson (`-0.50`), Barthel–Hübener (`-0.446`?), and approach or beat Kull–Schuch–Bény / Wang et al. (`~ -0.4404` / `-0.439x`) with a **100% exact-rational zero-float proof**?!
  2. **2D Frustrated Square $J_1$–$J_2$ Spin-1/2 Heisenberg Antiferromagnet ($J_2/J_1 \in \{0, 0.25, 0.5, 0.6, 1.0\}$):** Use overlapping clusters (e.g., $3 \times 3$, $3 \times 4$, $4 \times 3$, $4 \times 4$ — note $4\times 4$ with $S^z = 0$ has dim `12,870`, and under $D_4 \times \mathbb{Z}_2^{\text{spin}}$ reflection/rotation symmetry splits into blocks of size `~800–1600`; or $2 \times 4$ / $3 \times 4$ (`12` sites, $S^z=0$ dim `924`, under $D_2 \times \mathbb{Z}_2$ max block dim `~125`!) / 13-site cross / 14-site tilted square) with BOTH 2-spin AND 4-spin zero-sum gauge shifts! Especially focus on the famous **maximally frustrated $J_2/J_1 = 0.5$ spin-liquid point** (variational DMRG $e_0 \approx -0.4976$) and the unfrustrated $J_2 = 0$ reference case (QMC $e_0 \approx -0.669437$).
  3. **2D Triangular Spin-1/2 Heisenberg Antiferromagnet** (if time permits, e.g. 12-site / 13-site hexagonal cluster with 2-spin + 4-spin zero-sum shifts).
- **Crucial Cross-Check:** For EVERY lattice and parameter value, also verify an independent **exact finite-torus / variational upper bound** (or exact small-cluster upper bound where appropriate, noting periodic vs open) and confirm our certified lower bound is strictly below all known variational/DMRG upper bounds!

### Phase 2: Standalone Zero-Float Exact-Rational Certificate Verifier (`verify_heisenberg_lti.py`)
Write a self-contained, zero-third-party-dependency Python 3 standard-library verifier (`int`, `fractions.Fraction`, `json`, `hashlib`, `math` ONLY — ZERO `float`, ZERO `numpy`, ZERO `scipy`, ZERO bare `assert`s!) in the working directory:
- Loads rational certificate JSON (`certificates/*.json`).
- **Independently verifies from scratch:**
  1. Every cluster coordinate, periodic translation map, and exact zero-sum operator identity $\sum_{t} \tau_t(W) = H_{\Lambda}$ (checking EVERY distinct lattice orbit of 2-spin, 3-spin, and 4-spin Pauli/spin-product monomials sums to the exact target lattice coupling coefficient $J_e$ or `0`!).
  2. Exact $SU(2)$-invariance of $W$ (confirming $[W, S^+] = 0$ or explicit verification that $W$ is built purely from $\mathbf{S}_i \cdot \mathbf{S}_j$ and $(\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l)$ products!).
  3. Exact rational construction of $M = W - e_{\mathrm{lb}} I_C$ in the $S^z = 0$ (even $|C|$) or $S^z = 1/2$ (odd $|C|$) basis, exact rational orthogonal/congruence block-diagonalization via cluster involutions/symmetries (verifying $Q^\top Q = d I$ in exact integer arithmetic and checking zero cross-block entries!), AND **exact rational $LDL^\top$ factorization** of every diagonal block verifying $D_{ii} \ge 0$ (strictly $> 0$ for strict inequality) and $P^\top M P = L D L^\top$ identically!
  4. Runtime budget: full exact-rational verification of ALL certificates MUST run in **under 120 seconds** on CPU!
  5. **Self-contained audit & mutation suite (`mutate_heisenberg_lti.py`):**
     - Verified `0` floating-point divisions (`/` audited or avoided via `Fraction(a, b)`), `0` bare `assert`s (`ast` verified).
     - **Adversarial mutations (`>= 60` distinct mutations):** perturb $e_{\mathrm{lb}}$ upward by tiny $\epsilon$, break zero-sum gauge cancellation on a single 2-spin or 4-spin orbit, break symmetry-block orthogonality, perturb a single matrix entry, corrupt $SU(2)$ invariance, drop a sector -> **100% kill rate (`0` survivors)!**
  6. **`3x R4` Parity:** Run `verify_heisenberg_lti.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` -> all 3 MUST exit `0` with byte-identical stdout SHA-256 and empty stderr!

### Phase 3: Write Complete Mathematical Report & Checksums
Deliverables in the current working directory (`$PWD`):
- `PRIOR_ART_HEISENBERG_LTI.md` (exact citations, published bounds, conventions, gap to variational upper bounds, honest `N0`/`N1`/`N2` novelty tags)
- `certificates/` (all exact rational certificate JSONs)
- `verify_heisenberg_lti.py` (stdlib-only, zero floats, zero bare `assert`s)
- `mutate_heisenberg_lti.py` (adversarial mutation + zero-float audit suite)
- `OPUS25_HEISENBERG_LTI_REPORT.md` (complete self-contained mathematical proof of the LTI thermodynamic-limit reduction, the $S^z = 0$ / $1/2$ $SU(2)$ sufficiency lemma, the exact rational congruence + $LDL^\top$ positivity lemma, comparison table vs prior art & DMRG/QMC upper bounds, exact rational fractions & decimals, runtime & parity hashes, honest scope/limitations)
- `SHA256SUMS` covering all deliverables (verified via `sha256sum -c SHA256SUMS`, zero `/home/` paths in any file!).

## Constraints
- Strictly CPU-only, zero Lean calls, zero GitHub writes (report locally only).
- Save all temporary optimization scratch in `/tmp/heis_work/` and delete `/tmp/heis_work/` before exit so only clean deliverables remain in `$PWD`.
- Zero `/home/` host paths in any deliverable file.
- Be ruthlessly honest: if a bound does not beat the sharpest floating-point SDP paper, report the exact margin honestly and highlight what IS new (e.g., first exact-rational zero-float proof at that cluster/4-spin level, or beating specific published baselines, or closing a specific $J_2/J_1$ point).
