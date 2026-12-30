ALETHEIA-SCOPE: pure-lean

# Frontier Condensed Matter Physics & Pure-Init Lean 4.37.1 Strike:
# Exact Rational Certified Thermodynamic Lower Bound for the Infinite 2D Kagome Spin-1/2 Heisenberg Antiferromagnet

## Scientific Mission
Establish the **first exact-rational, machine-checked (pure-`Init` Lean 4.37.1) thermodynamic-limit ground-state energy lower bound** for the **infinite 2D spin-1/2 Heisenberg antiferromagnet on the kagome lattice**:

$$H = \sum_{\langle i, j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j = \frac{1}{4}\sum_{\langle i, j \rangle} \left(\sigma_i^x \sigma_j^x + \sigma_i^y \sigma_j^y + \sigma_i^z \sigma_j^z\right),$$

normalized per site: $e_0 = \lim_{N \to \infty} \frac{E_0(N)}{N}$ (every site has coordination number $z = 4$, so $2$ bonds per site; each unit cell has 3 sites and 6 bonds arranged in 1 up-triangle and 1 down-triangle).

### Benchmark Landscape (Honest Context, Law 4)
- **Single-triangle Anderson bound:** $-0.5000$ per site ($E_0(\triangle) = -3/4$ on 3 sites, 2 triangles per 3 sites $\implies 2 \times (-3/4)/3 = -1/2$).
- **Best variational / DMRG / PEPS upper bounds:** $e_0 \lesssim -0.4386$ per site (Yan–Huse–White 2011; Depenbrock–McCulloch–Schollwöck 2012; Liao et al. 2017).
- **Best published floating-point certified lower bounds:**
  - Small cluster Anderson bounds (star / 12-site / 18-site): $\approx -0.453$ to $-0.443$.
  - Translation-invariant SDP / reduced-density-matrix / RG bootstrap (Kull–Schuch–Verstraete, PRX 14, 021008, 2024; Wang–Christensen et al. 2024): **floating-point** lower bounds around **`-0.4401` to `-0.4395`** per site.
- **Target:** Push an **EXACT RATIONAL** (`fractions.Fraction` / integer LDL^T!) certified thermodynamic-limit SOS lower bound on $e_0$ as close to **`-0.4386`** as possible — aim to break **`-0.445` -> `-0.441` -> `-0.440` -> beat `-0.4395`!** — with **zero floating-point trust** in the final certificate and a **pure-`Init` Lean 4.37.1** formal proof of the operator SOS identity and thermodynamic-limit lower bound!

## Mathematical Architecture (Exploit Full $SU(2) \times D_6 \times \mathbb{Z}^2$ Symmetry!)
1. **Exact Translation-Invariant Operator SOS Identity (Thermodynamic Limit):**
   Every kagome unit cell $R \in \mathbb{Z}^2$ contains 3 sites $(R, 0), (R, 1), (R, 2)$ and 6 nearest-neighbor bonds (3 in the up-triangle, 3 in the down-triangle). The Hamiltonian per site is
   $$h_{\text{site}} = \frac{1}{3} h_{\text{cell}}, \qquad h_{\text{cell}} = \sum_{b \in \text{cell}} \mathbf{S}_{b_1} \cdot \mathbf{S}_{b_2}.$$
   A certified lower bound $e_0 \ge B \in \mathbb{Q}$ in the infinite thermodynamic limit holds unconditionally if we exhibit finite local operators $O_k$ (polynomials in Pauli/spin operators supported on finite clusters around the origin) and positive rational weights (or exact rational PSD Gram matrices $Q_r \succeq 0$ factored via exact rational LDL^T $Q_r = L_r D_r L_r^\top$, $D_r > 0$) such that as an **exact algebraic identity in the translation-invariant infinite-lattice spin-1/2 Pauli algebra (modulo total translation divergences $\sum_R (A_R - A_{R+\delta}) = 0$)**:
   $$h_{\text{cell}} - 3 B = \sum_r \sum_{\alpha,\beta} (Q_r)_{\alpha\beta} \, \mathcal{O}_{r,\alpha}^\dagger \mathcal{O}_{r,\beta} \pmod{\text{translations}}.$$
   Equivalently, on any periodic $L \times L$ torus with $L$ exceeding the cluster diameter, summing over all unit cells $R$ gives $H - B N = \sum_R \sum_r (\dots)^\dagger (\dots) \succeq 0$ with ZERO boundary approximation, so $E_0(N)/N \ge B$ for ALL sufficiently large tori and hence $e_0 \ge B$ in the thermodynamic limit!
2. **Massive Symmetry Compression:**
   - **Pauli-product algebra:** Every product of $\sigma_i^{x,y,z}$ on distinct sites is Hermitian or anti-Hermitian with exact multiplication table in $\mathbb{Z}[i]$ (and in fact $SU(2)$-invariant sectors + spin-flip / time-reversal $\mathcal{T}$ make all reduced Gram blocks purely **REAL**!).
   - **Exact $SU(2)$ Spin-Rotation Symmetry:** Decompose local operator bases into $SU(2)$ irreducible tensor operators:
     * Scalar ($J = 0$): $1$, $\mathbf{S}_i \cdot \mathbf{S}_j$, $(\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l)$, scalar triple products $\mathbf{S}_i \cdot (\mathbf{S}_j \times \mathbf{S}_k)$ (time-reversal odd!),
     * Vector ($J = 1$): $\mathbf{S}_i$, $\mathbf{S}_i \times \mathbf{S}_j$, $\mathbf{S}_i(\mathbf{S}_j \cdot \mathbf{S}_k)$, etc.,
     * Rank-2 traceless symmetric ($J = 2$): $S_i^{(a} S_j^{b)} - \frac{1}{3}\delta^{ab}(\mathbf{S}_i \cdot \mathbf{S}_j)$, etc.,
     * Plus **exact finite-cluster Anderson / RDM-consistency blocks** (e.g., 12-site kagome star, 12-site double-hexagon, 18-site / 21-site / 24-site kagome clusters decomposed by $S_{\text{tot}}$ and $D_6$ irreps — note that combining exact $S_{\text{tot}}$-block cluster PSD constraints with translation-invariant SOS / 2-RDM / 3-RDM moment consistency is **strictly stronger than either pure cluster Anderson bounds OR small-degree Pauli SOS alone!**).
   - **CRITICAL INSIGHT (Exact Hybrid Cluster-RDM + Translation-Invariant Spin-SOS):**
     In a translation-invariant ground state $\rho$, BOTH:
     (a) For any finite cluster $C$ (e.g. the 12-site kagome star = hexagon + 6 outer triangles, or 15/18-site cluster), the reduced density matrix $\rho_C \succeq 0$ commutes with $S_{\text{tot}}^2$, $S_{\text{tot}}^z$, and $\text{Aut}(C)$ (so $\rho_C$ block-diagonalizes into tiny $S_{\text{tot}} \times \text{irrep}$ blocks!), AND its marginals agree on all translated/rotated subclusters $C \cap (C + R)$!
     (b) Simultaneously, translation-invariant Pauli/spin-SOS Gram matrices $M_{J,\Gamma} \succeq 0$ (whose basis operators span beyond $C$, e.g. 2nd/3rd/4th-neighbor pairs, bow-ties, hexagons, double-hexagons, triangles!) enforce global infinite-lattice positivity!
     By **strong SDP duality**, EVERY dual-feasible combination of cluster-RDM PSD blocks ($W_C \succeq 0$ on cluster Hilbert space $\mathcal{H}_C$, decomposed into exact $SU(2) \times \text{Aut}(C)$ blocks) + Pauli-SOS Gram blocks ($Q_r \succeq 0$) gives an **EXACT operator decomposition**
     $$H - B N = \sum_R \left( \iota_R(W_C) + \sum_r \mathcal{O}_{R,r}^\dagger Q_r \mathcal{O}_{R,r} \right) \succeq 0$$
     that can be verified **100% exactly in rational arithmetic (`fractions.Fraction` / integer LDL^T) with ZERO floating-point trust**!
3. **Exact Rational Rounding & Rigorous Verification:**
   - Build a fast custom C++ (OpenMP/single-node, `-O3`) symmetry-reduced operator/cluster generator + interior-point SDP solver (or use exact sparse Cholesky/LDL^T + rational projection onto the exact translation-invariant equality constraints, absorbing rounding slack into $B$!).
   - Verify the final certificate in a **zero-float, zero-bare-`assert`, stdlib-only Python exact verifier** (`fractions.Fraction` / `int` ONLY):
     * Exact rational LDL^T check on EVERY dual PSD block (every pivot strictly positive: $d_k > 0$),
     * Exact symbolic coefficient identity check verifying that the sum of translated dual blocks equals $h_{\text{cell}} - 3 B$ with **ZERO remainder** on every independent Pauli monomial (modulo translations!),
     * Independent sanity check on small periodic kagome clusters (e.g., 3-site triangle, 6-site hexagon, 12-site kagome torus where exact diagonalization gives the exact ground-state energy $E_0(12)/12$, confirming $B \le E_0(12)/12$ and $B \le -0.4386$!),
     * Adversarial mutation suite (flipping signs / perturbing pivots / perturbing $B \to B + \epsilon$ must ALL fail!),
     * 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, all RC=0, empty stderr, byte-identical stdout + SHA-256).
4. **Pure-`Init` Lean 4.37.1 Formal Verification:**
   - Build a pure-`Init` Lean 4.37.1 project (`lean/`, `import Init` ONLY, zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`):
     * Formalize the finite Pauli/spin algebra (`X, Y, Z, I`), exact multiplication/hermiticity/commutation rules, exact translation-invariant operator SOS positivity theorem (if $M = L D L^\top$ with $D > 0$ over $\mathbb{Q}$, then $\sum_R \mathcal{O}_R^\dagger M \mathcal{O}_R$ has nonnegative expectation in every state $\implies e_0 \ge B$!),
     * Formalize the exact rational LDL^T positivity verifier and operator-coefficient match in Lean 4.37.1 — kernel-check as large a certificate as compiles cleanly within budget (ideally the full main certificate if compact, or clearly and honestly distinguish the kernel-checked core certificate vs the full Python-checked record certificate per Law 4 — never exaggerate!).
   - **CRITICAL HOST GUARD & LEAN 4.37.1 BUG:**
     * **NEVER run `leanchecker --help` or `leanchecker --version`!** (15+ GiB RAM-leak bug in Lean 4.37.1!)
     * Always wrap `lake build` and `timeout 300 $HOME/.local/bin/leanchecker --fresh <Module>` in `flock "$HOME/.cache/aletheia-pools/lean.lock"` after verifying `MemAvailable >= 12 GiB` and GPU idle (`< 200 MiB`).
     * Run `#print axioms` on all main theorems (standard axioms only).

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus11_kagome_heisenberg_sos/OPUS11_KAGOME_HEISENBERG_REPORT.md` containing:
1. Exact rational lower bound $B = p/q$ (decimal to 6+ digits) and exact comparison against Anderson ($-0.500$), cluster bounds, Kull–Schuch–Verstraete PRX 2024 ($\approx -0.4401/-0.4395$), and DMRG upper bound ($\approx -0.4386$).
2. Exact symmetry decomposition ($SU(2) \times D_6 \times \mathbb{Z}^2$), cluster + SOS operator basis sizes, block sizes, and progression table of bounds achieved across relaxations.
3. Exact rational verification summary (pivot counts, zero residual check, adversarial mutations rejected, 3x R4 parity SHA-256).
4. Pure-`Init` Lean 4.37.1 summary (theorem count, `#print axioms`, `lake build` + `leanchecker --fresh` RC=0 + honest Law-4 scope).
5. Exact paths to all scripts, certificates, and Lean files ready for immediate `Foundation-0/physics0` PR packaging.
