# SOP-27 Retrodictive Future-Back Inversion, Recursive "Why?" Peeling & 5-Lens Neighbor Excavation (`U-1`–`U-5`)
## On Terence Tao's `arXiv:2612.21477v1` — Unlock A ($\mathbb{Q}[i]$ / Pure-$\mathbb{Q}$ Spectral Shielding) & Unlock B (Fejér–Riesz / Kac–Murdock–Szegő Dual LP)

- **Source Portal:** Terence Tao, *A motivated explanation of the negative solution to the invariant subspace problem*, `arXiv:2612.21477v1` (Dec 2026); `FULL_PAPER_DOSSIER.md`; `src/main.tex` §§13–15; companion exact report `fejer_riesz_isp/FEJER_RIESZ_ISP_REPORT.md` (`FEJER_RIESZ_ISP_CERT.json` SHA-256 `3e3ed1fad8f10d6949c51c7953f31b2976ce8cbd7440ac5ef2d112feca8f055e`); Lean Pure-`Init` reference `track-s265-isp-pure-init/STAGE1_REPORT.md` (`ISPPureInit`: `542` decls / `376` thms, Pure-`Init` Lean `4.36.0`, `packages=[]`).
- **Independent Exact-$\mathbb{Q}$ / $\mathbb{Z}$ Verifier (this treatise):**
  - Script: `verify_sop27_isp_unlocks.py` (SHA-256 `4c1992ca7816794e4e00ffa31b4cf67be8da73935ea14bb94f368e2a9e6eb7ec`; zero floats, zero bare asserts, `aletheia audit-check --safety-scan` `PASS`, `leak_count=0`, `3x -I` bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
  - Certificate: `SOP27_ISP_UNLOCKS_CERT.json` (SHA-256 `853213e2bb41858a0a4164fc240702b6fa29bec7ec4bb126b16c0dd61e5c2739`, `aletheia audit-check --safety-scan` `PASS`).
- **Law-4 Honest Novelty & Scope Accounting:**
  - `N0`: Tao's §15 nilpotent cyclic extension, Badea's real-scalar remark (`Badea2026b`), Tradacete's cyclic companion $B_\eta$, classical Fejér–Riesz / Carathéodory–Toeplitz / Kac–Murdock–Szegő (KMS) tridiagonal inverse, Schur–Cohn / Rouché / Bauer maximum principle, continuant tridiagonal nilpotents.
  - `N1` (exact deductions & machine-checked witnesses here; no global prior-art claim prior to full-text literature audit):
    1. **Theorem 1 (All-$M$ KMS Quadrinomial, Chebyshev, & Blaschke Primal-Weight Theorem):** Exact genus-0 rational parametrization $t = \frac{u(1+u^M)}{1+u^{M+2}}$, $W^*(M,\varepsilon) = 2(U_M(\cosh\alpha)-1)$, master quadrinomial $P_{M,t}(z) = tz^{M+2}-z^{M+1}-z+t = 0$, and exact closed-form primal weights $w_j$ for every $M \ge 1$ (verified exact-$\mathbb{Q}$ mod $V(z)$ and order-12 series match for $M=1..6$, plus $10^{-40}$ `mpmath` spot-checks).
    2. **Theorem 2 (Pure-$\mathbb{Q}$ Block-Companion Elimination Theorem):** Self-peel of Unlock A showing $\mathbb{Q}[i]$, FTA, `Classical.choice`, square roots, AND real-space dimension doubling ($D_{\mathbb{R}} = D_{\mathbb{C}}$) are ALL artifacts of forcing $1\times 1$ lower-bidiagonal blocks. Verified in pure $\mathrm{Mat}_D(\mathbb{Q}[T]/(T^d))$: $d=6, q=1 \implies D=6$; $d=6, q=2 \implies D=38$ (exact root-radius & entrywise-$\ell^\infty$ integer optimum, `50.9x` smaller than Claude's `1,933`, `4.5x` smaller than naive $\mathbb{Q}[i]$'s `170`) and $D=42$ via unfactored $g^{10}$ under **strict** operator-norm budget $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} < 2\varepsilon = 1$ (`46.0x` smaller than Claude).
    3. **Theorem 3 (Non-Normal Companion Strict Beat Past $W^*(M,\varepsilon)$ for ALL $M \ge 4$):** Self-peel of Unlock B showing the scalar root-disk lower bound $W^*(M,\varepsilon) = 2r^M + 2r^{M-2} + O(r^{M-3})$ is strictly beaten under the **identical strict operator-norm budget** $\|Y_{\mathrm{mid}}(T)\|_{\mathrm{op}} \le 2\varepsilon$ by unfactored $2M\times 2M$ pure-$\mathbb{Q}$ companion blocks: $W_{\mathrm{comp}}^{\mathrm{strict}}(M,\varepsilon) = 2r^M + \left(\frac{M}{M-1}\right)^2 r^{M-2} + O(r^{M-3}) < W^*$ for every $M \ge 4$ (saving `56,002,656` blocks strictly below $W^*$ at $M=6, q=10$).
    4. **Theorem 4 (Exact Discrete Integrality Walls):** Exact Bauer-vertex parity collapse at $M=1$ ($D^*_{\mathrm{int}}(3,\varepsilon) = D^*_{\mathrm{int}}(4,\varepsilon) = 2 + 2\lceil \varepsilon^{-2}\rceil$ for all $\varepsilon > 0$); exact $M=2, n=6$ optimum $r_{\max} = 2/\sqrt{3}$ ($c_6 = 3/8$, gap $6 - \frac{4}{3}(1+\sqrt{7}) \approx 1.139$); and universal all-$M$ Schur–Cohn $n=2M+1$ integrality wall ($D^*_{\mathrm{int}}(2M+1,\varepsilon) \ge 2M+4$ for all $\varepsilon < 1$).
    5. **Integrated `FEJER_RIESZ_ISP_REPORT.md` Results (`N1` exact):** Perron-root SDP collapse, bounded rounding loss $D^*_{\mathrm{int}} = 2 + W^* + O_M(1)$, exact $M=2$ even-$r$ integer optimum $D^* = 2 + 2(r^2+2)$, and exact commutator cut rank $= 2d$ persisting to the norm limit across Tao's §15 nested chain (leaving basis-free tridiagonal ISP `OPEN`).

---

## Section 1. Stage A $\to$ Stage B: Bare Exact Operators (Zero Domain Vocabulary)

Stripping all operator-theory vocabulary ("invariant subspace," "nilpotent ampliation," "cyclic vector," "Hilbert space," "Read/Enflo/Tao") leaves **four bare, coordinate-free mathematical operators**. Every theorem in this treatise lives strictly inside the algebra and analysis of these four objects.

### Operator B1 — The Commutative Power-Sum Shielding Operator (Discrete & Algebraic)
Let $R$ be a commutative unital ring, $d \ge 2$ an integer, and $u_1, \dots, u_n \in \mathbb{C}$ with $|u_j| \le \varepsilon$ ($\varepsilon > 0$, $r \coloneqq \varepsilon^{-2}$, $t \coloneqq \varepsilon^2 = r^{-1}$). Define the shielding polynomial $Q(z) \coloneqq \prod_{j=1}^n (1 - u_j z)$. The spectral-shielding condition is purely the $T$-adic congruence:
$$(1 - z^2)\,Q(z) \equiv 1 \pmod{z^d} \quad \Longleftrightarrow \quad \log Q(z) \equiv -\log(1 - z^2) = \sum_{m=1}^{\infty} \frac{z^{2m}}{m} \pmod{z^d}.$$
Equating coefficients of $z^k$ ($1 \le k \le d-1$) yields the exact **Newton power-sum system**:
$$p_k(u_1, \dots, u_n) \coloneqq \sum_{j=1}^n u_j^k = \begin{cases} 0 & \text{if } k \text{ is odd, } 1 \le k \le d-1, \\ -2 & \text{if } k \text{ is even, } 2 \le k \le d-1. \end{cases}$$
- **Discrete Integer Optimization Problem:** $D^*_{\mathrm{int}}(d, \varepsilon) \coloneqq 2 + \min\{n \in \mathbb{Z}_{\ge 0} : \exists\, u_1, \dots, u_n \in \overline{\mathbb{D}}_\varepsilon \text{ satisfying } p_k(u) = -2\cdot\mathbf{1}_{2|k}\ (1 \le k \le d-1)\}$.
- **Algebraic Matrix Realization (Block-Companion Lift):** Given ANY monic $P(z) = z^D + \sum_{k=1}^D c_k z^{D-k} \in R[z]$ with $P(z) \equiv z^D - z^{D-2}\cdots$ (specifically $z^D Q(1/z)(1 - z^{-2}) = z^D + O(z^{D-d})$), ANY block-lower-triangular matrix $Y \in \mathrm{Mat}_D(R[T]/(T^d))$ with $\det(\lambda I - Y) = \lambda^D + \dots$ matching $(1 - T^2 \lambda^{-2})Q(T\lambda^{-1})\lambda^D$ and subdiagonal $\varepsilon$ satisfies $Y^D = 0$ identically by Cayley–Hamilton over the commutative ring $R[T]/(T^d)$ — **requiring zero roots of $Q$ in $R$**.

### Operator B2 — 2D Logarithmic Potential Exterior-Multipole Screening (`point-charges`)
Let $\mu = \sum_{j=1}^n \delta_{u_j}$ be a positive discrete charge measure supported in $\overline{\mathbb{D}}_\varepsilon \subset \mathbb{C}$, paired with two unit positive anchor charges at $u_0 = -1$ and $u_{n+1} = +1$ (total charge $D = n + 2$). The exterior 2D logarithmic potential for $|w| > \max(1, \varepsilon)$ is:
$$\Phi(w) = -\log|w^2 - 1| - \int_{\overline{\mathbb{D}}_\varepsilon} \log|w - u|\,d\mu(u) = -(n+2)\log|w| + \operatorname{Re}\!\sum_{k=1}^{\infty} \frac{1}{k w^k}\!\left(\bigl(1 + (-1)^k\bigr) + \int_{\overline{\mathbb{D}}_\varepsilon} u^k\,d\mu(u)\right).$$
Therefore $p_k(\mu) = -2\cdot\mathbf{1}_{2|k}$ ($1 \le k \le d-1$) IS **exact identity (not analogy)** with **2D logarithmic-potential exterior multipole screening through order $d-1$**: all interior shielding charges in $\overline{\mathbb{D}}_\varepsilon$ neutralize the dipole, quadrupole, $\dots$, $2^{d-1}$-pole moments of the exterior anchor pair $\{-1, +1\}$ so that $\Phi(w) + D\log|w| = O(|w|^{-d})$ as $|w| \to \infty$!
- **Harmonic-Measure Sweep (Balayage):** By the subharmonic mean-value property, replacing any interior point $u \in \mathbb{D}_\varepsilon$ by its Poisson harmonic measure $\omega_u$ on $\partial\mathbb{D}_\varepsilon$ preserves total mass $\int d\mu$ AND all analytic moments $\int u^k d\mu$ identically. Thus the continuous relaxation ALWAYS attains its minimum on the boundary circle $|u| = \varepsilon$.

### Operator B3 — Trigonometric Carathéodory–Toeplitz / Kac–Murdock–Szegő Gram-SOS Cone (`quotient-lp-bounds`)
Symmetrizing any boundary measure $\mu$ on $|u| = \varepsilon$ under the Klein four-group $V_4 = \{u \mapsto \pm u,\ u \mapsto \pm\bar u\}$ kills all odd moments via sign ($u \mapsto -u$) and makes all even moments real via conjugation ($u \mapsto \bar u$). Setting $M \coloneqq \lfloor (d-1)/2 \rfloor$ and pushing forward to $z = (u/\varepsilon)^2 = e^{i\phi} \in S^1$, the continuous mass minimization problem becomes the **primal–dual trigonometric moment / Fejér–Riesz Gram-SOS LP**:
$$W^*(M, \varepsilon) = \inf\!\left\{\int_{S^1} d\nu(\phi) : \nu \ge 0,\ \int_{S^1} \cos(m\phi)\,d\nu(\phi) = -2 r^m\ (1 \le m \le M)\right\}$$
$$= \sup\!\left\{-2\sum_{m=1}^M c_m : c \in \mathbb{R}^M,\ 1 - \sum_{m=1}^M c_m t^m \cos(m\phi) \ge 0\ \forall\phi \in \mathbb{R}\right\}$$
$$= \min\!\left\{W \in \mathbb{R} : H_{M,r}(W) \coloneqq W I_{M+1} - A_{M,r} \succeq 0\right\} = \lambda_{\max}(A_{M,r}),$$
where $(A_{M,r})_{ij} = 2 r^{|i-j|}\,(1 - \delta_{ij})$ ($0 \le i,j \le M$), so $A_{M,r} = 2(K_{M,r} - I_{M+1})$ with the **Kac–Murdock–Szegő AR(1) kernel** $(K_{M,r})_{ij} = r^{|i-j|}$ ($r = t^{-1} = \varepsilon^{-2} > 1$).

### Operator B4 — Non-Normal Block-Companion Norm Functional (Relaxation Beyond the Spectral Disk)
In Tao's §15 operator construction, what actually enters the norm convergence estimate $\sum_n \|T_{n+1} - T_n\| < \infty$ is NOT the scalar root modulus $\max_j |u_j| \le \varepsilon$, but the **Hilbert-space operator norm** of the middle perturbation $Y_{\mathrm{mid}} \coloneqq Y - \operatorname{diag}(-T, 0, \dots, 0, +T)$ on $\ell^2(\{0,\dots,D-1\}) \otimes \mathcal{H}$ (for $\|T\| \le 1$).
- For a lower-bidiagonal $Y$ with scalar entries $u_j T$ ($|u_j| \le \varepsilon$) and subdiagonal $\varepsilon$, $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le \varepsilon + \max_j |u_j| \le 2\varepsilon$.
- For a block-companion $Y$ built from $k\times k$ companion blocks $C_\varepsilon(g_b; T)$ of polynomials $g_b(z) = 1 + \sum_{j=1}^k a_{b,j} z^j$ with exact subdiagonal $\varepsilon$ and final column entries $-a_{b,j}\varepsilon^{-(j-1)} T^j$, the exact operator-norm budget is bounded by:
$$\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le \varepsilon + \max_b \left(\sum_{j=1}^k |a_{b,j}|^2 \varepsilon^{-2(j-1)}\right)^{1/2} \le 2\varepsilon \quad \Longleftarrow \quad \sum_{j=1}^k |a_{b,j}|^2 \varepsilon^{-2j} \le 1.$$
Because companion matrices are **non-normal**, a polynomial $g_b$ can satisfy the strict column-$\ell^2$ budget $\sum_{j=1}^k |a_{b,j}|^2 r^j \le 1$ (hence strictly $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$) **while having roots strictly outside $\overline{\mathbb{D}}_\varepsilon$**! This is the exact operator behind Layer `L3`'s strict break past $W^*(M,\varepsilon)$.

---

## Section 2. The Complete Recursive "Why?" Peeling Ladder (`SOP-27`)

Following `SOP-27` (`RETRODICTIVE_RECURSIVE_WHY.md`), each layer peels a concrete, previously unexamined structural assumption of the layer above it, seals every buildable unlock with an exact equation and machine-verified check, and **halts deterministically** when marginal buildable yield hits zero at physical/logical bedrock (zero metaphysics, Law 4).

```
L0: Discovery Baseline (Tao §15 + Unlock A Q[i] 4-orbits + Unlock B Fejér-Riesz LP)
 │
 ├─► L1: Why #1 — Ordered-Field Positivity Wall, Z_2 Parity, Z_M Haar C_M=2, & KMS AR(1) Master Quadrinomial
 │        [Peels: why R fails at d>=3; why odd d is free; why Claude/Tao overshot 1,500x; why the M+1 SDP has exact genus-0 KMS solution & Blaschke primal weights]
 │
 ├─► L2: Why #2 — Self-Peel of Unlock A: Why Did We Even Need Q[i] or Root Factorization?
 │        [Peels hidden 1x1 lower-bidiagonal assumption -> Pure-Q Block-Companion Theorem: D_R = D_C, zero Q[i], zero FTA, zero Choice, D=38/42 at d=6,q=2]
 │
 ├─► L3: Why #3 — Self-Peel of Unlock B: Why Did We Assume Spectral Radius |u_j| <= eps?
 │        [Peels hidden normal-diagonalization assumption -> Non-Normal Companion Strict Beat BELOW W*(M,eps) for ALL M >= 4 under identical ||Y_mid||_op <= 2*eps]
 │
 ├─► L4: Why #4 — Global Conservation Laws: Dimension vs Splitting-Degree, Discrete Integrality Walls, & Commutator-Rank Geometry
 │        [Peels fixed block degree 2M -> Tradacete B_eta conservation law; peels continuous measure -> Bauer M=1 & Schur-Cohn 2M+1 walls; peels cut rank -> exact 2d barrier]
 │
 └─► L5: DETERMINISTIC HALT AT MATHEMATICAL / PHYSICAL BEDROCK (shouldContinuePeeling = false)
          [4 hard walls: Cone/Essential-Norm Positivity, Harmonic-Measure/Condition-Number Conservation, Discrete Lattice Quantization, Constructive vs Separable-Limit Boundary]
```

---

### Layer `L0` — Baseline Unlocks (Starting Portal)

- **Tao's §15 Cyclic Nilpotent Ampliation (`N0`):** Given nilpotent $T$ of index $d$ ($T^d = 0$, $T^{d-1}e \neq 0$), form $\mathcal{H}' = \mathcal{H} \otimes \mathbb{C}^D$ with $X = T \otimes I_D$ and $Y$ acting on $\mathbb{C}^D$ with entries in $\mathbb{C}[T]/(T^d)$. Choose $u_0 = -1$, $u_{D-1} = +1$, and $D-2$ middle multipliers $|u_j| \le \varepsilon$ solving $(1 - z^2)\prod_{j=1}^{D-2}(1 - u_j z) \equiv 1 \pmod{z^d}$. Then $Y$ has $Y^D = 0$, $Y^d e_0 = 0$, $Y^d \text{ kills last column}$, and $S = X + \delta R$ (rank-1 shift $R$ connecting $X^{d-1}Y^j e' \mapsto Y^{j+1} e'$) is a cyclic nilpotent of index $dD$ extending $T$ up to $O(\varepsilon + \delta)$ on the endpoint embedding $J$.
- **Unlock A (`N1` baseline):** Newton power sums $p_k(u_{\mathrm{mid}}) = -2\cdot\mathbf{1}_{2|k}$ ($1 \le k \le d-1$) immediately rule out $u_j \in \mathbb{R}$ for $d \ge 3$ ($p_2 = \sum u_j^2 \ge 0 > -2$) and admit constructive $\mathbb{Q}[i]$ 4-orbit witnesses with zero FTA and zero `Classical.choice`: $D = 2q^2 + 2$ for $d \le 4$ and $D = 8q^4 + 10q^2 + 2$ for $d \le 6$ ($D = 170$ vs Claude's $1,933$ at $d=6, q=2$).
- **Unlock B (`N1` baseline + `FEJER_RIESZ_ISP_REPORT.md`):** Identifying $\log Q = O(z^d)$ with 2D log-potential multipole shielding yields the Fejér–Riesz Gram-SOS dual LP with exact strong duality $W^*(M,\varepsilon) = \lambda_{\max}(A_{M,r})$, universal leading constant $C_M = \lim_{\varepsilon\to 0}\varepsilon^{2M} W^*(M,\varepsilon) = 2$, exact $M=2$ formula $W^*(2,\varepsilon) = r^2 + \sqrt{r^4 + 8r^2}$ (`20,004` vs Claude's `30,000,013` at $\varepsilon=1/10$ = `1,500x` sharper), bounded rounding loss $D^*_{\mathrm{int}} = 2 + W^* + O_M(1)$, and exact commutator rank $2d$ across the old $d$-space.

---

### Layer `L1` — Why #1: Ordered-Field Positivity, $\mathbb{Z}_2/\mathbb{Z}_M$ Symmetry Collapse, & The KMS AR(1) Master Quadrinomial

#### L1.1 Why does the real-scalar obstruction happen precisely at $k = 2$ ($d \ge 3$)?
Because $\mathbb{R}$ is a **formally real (orderable) field**: the cone of squares $\Sigma\mathbb{R}^2 = [0,\infty)$ is strictly salient ($\Sigma\mathbb{R}^2 \cap (-\Sigma\mathbb{R}^2) = \{0\}$). The anchor pair $\{-1,+1\}$ carries positive quadrupole moment $(-1)^2 + (+1)^2 = +2 \in \Sigma\mathbb{R}^2 \setminus \{0\}$. To screen it with real scalars requires $\sum_{j=1}^n u_j^2 = -2 \in -\Sigma\mathbb{R}^2 \setminus \{0\}$, which is **algebraically impossible in ANY ordered field** (including $\mathbb{Q}$, $\mathbb{R}$, or any real-closed field). At $d = 2$ ($k = 1$ only), the dipole constraint $\sum u_j = 0$ is linear and has no sign cone, so $u_{\mathrm{mid}} = \emptyset$ ($D = 2$) works over $\mathbb{R}$; the moment $d \ge 3$ activates $k = 2$, the quadratic cone slams shut, directly explaining `Badea2026b`.

> **Cross-Track Law-5 Inversion (`W-I` Orderability Wall Inverted):** In ultrametric / $p$-adic obstructions (`Q_p` vs `R`), the non-orderability of $\mathbb{Q}_p$ (where $-1 = x^2 + y^2 + z^2 + w^2$ is a sum of squares) breaks real convex inequalities and acts as an *obstruction*. Here the exact same algebraic invariant — **the Stufe (level) $s(K) = \min\{m : -1 = \sum_{i=1}^m x_i^2\}$ of the scalar field $K$** — **INVERTS its role**: $s(\mathbb{R}) = \infty$ is the obstruction, while $s(\mathbb{Q}[i]) = 1$ ($i^2 = -1$, non-orderability of $\mathbb{Q}[i]$) is the **ENABLER**! (In fact, ANY field $K$ of finite level $s(K) < \infty$ — including $\mathbb{Q}(\sqrt{-1})$ with $s=1$, $\mathbb{Q}(\sqrt{-2})$ with $s=2$, or $\mathbb{F}_p$ with $s \le 2$ — breaks the $k=2$ wall, while NO formally real field can.)

#### L1.2 Why is odd $d$ continuously free ($M = \lfloor (d-1)/2 \rfloor$)?
Because the antipodal involution $\tau(u) = -u$ acts on the monomials $u^k$ as $\tau^*(u^k) = (-1)^k u^k$. For ANY positive measure $\mu$ on $\overline{\mathbb{D}}_\varepsilon$, its $\mathbb{Z}_2$-symmetrization $\tilde\mu = \frac{1}{2}(\mu + \tau_*\mu)$ has identical total mass $\tilde\mu(\overline{\mathbb{D}}_\varepsilon) = \mu(\overline{\mathbb{D}}_\varepsilon)$, identical even moments $p_{2m}(\tilde\mu) = p_{2m}(\mu)$, and **identically vanishing odd moments** $p_{2m-1}(\tilde\mu) = 0$ for all $m \ge 1$.
- Note the crucial asymmetry identified in `FEJER_RIESZ_ISP_REPORT.md` §1: **sign ($\tau: u \mapsto -u$) kills odd moments; complex conjugation ($u \mapsto \bar u$) alone only makes moments real** (it cannot kill a nonzero real odd moment).
- Therefore, in the continuous relaxation, the constraints for $d = 2M+1$ and $d = 2M+2$ define the **exact same feasible value** $W^*(M,\varepsilon)$: adding the odd constraint $p_{2M+1} = 0$ costs literally zero continuous mass! *(Discrete caution — peeled in Layer `L4`: integer atom counts $n$ DO feel parity because symmetrizing an odd $n$ forces a dead atom at $u = 0$ or breaks $\tau$-symmetry!)*

#### L1.3 Why did Claude's $Q = g^\mu$ and Tao's Taylor truncation overshoot $W^*(M,\varepsilon)$ by $1,500\times$ (and exponentially in $M$)?
Three compounding sub-optimalities — one *structural* (analytic truncation vs boundary quadrature) and one *padding* (over-conservative $\mu$):
1. **Structural overshoot (Taylor truncation vs Gauss–Szegő boundary atoms):** Any Taylor truncation $P_L(z) = \operatorname{Tay}_{\le L}\bigl(\exp\sum_{m=1}^M \frac{z^{2m}}{m}\bigr)$ forces its roots to lie along the Szegő curve of the truncated exponential — a smooth interior/exterior contour whose max root modulus grows only slowly with $L$, requiring $L \sim c_M r^M$ with $c_M$ growing with $M$ (Tao's certified bound uses $l = \lfloor \frac{3}{2}(p(2r)+p(r))\rfloor \sim \frac{3}{2M}(2^M + 1) r^M$, giving a factor $\approx \frac{3 \cdot 2^{M-1}}{M}$ above $2r^M$: $3.8\times$ at $M=2$, $6.4\times$ at $M=4$, $16.3\times$ at $M=6$!). In contrast, the Carathéodory–Fejér optimum puts **100% of its mass directly on the boundary circle $|u| = \varepsilon$** at the $2M$ Blaschke angles asymptotically equal to the $2M$-th roots of $-1$ ($u^{2M} = -\varepsilon^{2M}$), where EVERY atom contributes maximal negative $2M$-th moment $-\varepsilon^{2M}$ simultaneously!
2. **Claude's binomial-power padding overshoot:** Taking $Q = g^\mu$ with $g(z) = \operatorname{Tay}_{\le 2M}((1-z^2)^{-1/\mu})$ actually only needs $\mu = 1 + \sum_{m=1}^M r^m$ to force all roots of $g$ inside $|u| \le \varepsilon$ (`FEJER_RIESZ_ISP_REPORT.md` §2), giving degree $2M\mu \approx 2M r^M$ — already only a factor $M$ above $2r^M$! The `1,500x` gap at $M=2, q=10$ (`30,000,013` vs `20,004`) came from Claude's padded $\mu = d q^d = 6 \cdot 10^6$ (paying an extra factor of $q^2 = r$ for using $d = 6$ instead of $2M = 4$ in the exponent!). **Honest Law-4 diagnosis:** removing Claude's exponent padding drops $D_C$ from $O(r^{M+1})$ to $2M r^M$; removing the factor-$M$ gap from $2M r^M$ down to $2 r^M$ requires replacing a single low-degree polynomial power $g^\mu$ by boundary-concentrated Carathéodory–Fejér / Blaschke quadrature atoms!

#### L1.4 Why does $C_M = \lim_{\varepsilon\to 0} \varepsilon^{2M} W^*(M,\varepsilon) = 2$ hold universally for ALL $M \ge 1$?
Because the dual trigonometric cone admits an exact **$\mathbb{Z}_M$-group Haar projection**! For ANY dual-feasible nonnegative trigonometric polynomial $P(\phi) = 1 + \sum_{k=1}^M a_k \cos(k\phi) \ge 0$ (where $a_k = -c_k t^k$), averaging over the $M$-element cyclic subgroup $\phi \mapsto \phi + \frac{2\pi j}{M}$ annihilates every harmonic $1 \le k < M$ and leaves:
$$\overline{P}(\phi) \coloneqq \frac{1}{M}\sum_{j=0}^{M-1} P\!\left(\phi + \frac{2\pi j}{M}\right) = 1 + a_M \cos(M\phi) \ge 0 \quad \Longrightarrow \quad |a_M| \le 1,$$
while ordinary Fourier integration against $1 \pm \cos(k\phi) \ge 0$ gives $|a_k| \le 2$ for $1 \le k < M$. Therefore:
$$2 r^M \le W^*(M,\varepsilon) = \sup\left\{2\sum_{k=1}^M a_k r^k\right\} \le 2 r^M + 4\sum_{k=1}^{M-1} r^k \quad \Longrightarrow \quad \lim_{r\to\infty} \frac{W^*(M,\varepsilon)}{r^M} = 2.$$
The lower bound $2 r^M$ is achieved at the **Fejér–Riesz boundary rank-1 SOS polynomial** $P(\phi) = 1 + \cos(M\phi) = 2\cos^2(M\phi/2) = \frac{1}{2}|1 + e^{iM\phi}|^2$, whose unique zeros $e^{i\phi_j}$ are the $M$ roots of $z^M = -1$ (equivalently $u^{2M} = -\varepsilon^{2M}$)! Because $\mathbb{Z}_M$ averaging is dimension-independent, **zero combinatorial blowup in $M$ can ever occur**.

#### L1.5 Deep Peel (`N1` Theorem 1): WHY Does the Entire $(M+1)\times(M+1)$ Toeplitz SDP Collapse to a Single Genus-0 Quadrinomial, Chebyshev Polynomials, & Closed-Form Blaschke Weights?
Peeling `FEJER_RIESZ_ISP_REPORT.md` §1 (*"Why does $\det(XI_n - C)$ have degree $1 + \lfloor M/2 \rfloor$ and why does $v$ have such clean analytic structure?"*) reveals an astonishing exact operator identity:

The shifted Toeplitz matrix $K_{M,r} \coloneqq I_{M+1} + \frac{1}{2} A_{M,r}$ has entries $(K_{M,r})_{ij} = r^{|i-j|}$ ($0 \le i,j \le M$) — the **Kac–Murdock–Szegő (KMS) / Ornstein–Uhlenbeck AR(1) kernel**! Its inverse is **explicitly tridiagonal** (a discrete 1D Helmholtz / Laplacian operator with Robin boundary conditions):
$$(1 - r^2)\,K_{M,r}^{-1} = \begin{pmatrix} 1 & -r & 0 & \cdots & 0 \\ -r & 1+r^2 & -r & \ddots & \vdots \\ 0 & -r & \ddots & \ddots & 0 \\ \vdots & \ddots & \ddots & 1+r^2 & -r \\ 0 & \cdots & 0 & -r & 1 \end{pmatrix}.$$
Therefore the Perron eigenvalue equation $A_{M,r} v = W^* v \iff K_{M,r} v = \lambda v$ ($\lambda = 1 + W^*/2$) is equivalent to the **constant-coefficient 2nd-order linear recurrence** $K_{M,r}^{-1} v = \lambda^{-1} v$ with symmetric boundary conditions! Writing the characteristic roots of the interior recurrence as $u, u^{-1}$ with $u = e^{-\alpha} \in (0, t)$ ($x \coloneqq \cosh\alpha = \frac{u+u^{-1}}{2} > 1$) gives:

> **Theorem 1 (Exact All-$M$ KMS Quadrinomial, Chebyshev, & Blaschke Primal-Weight Theorem — `N1`, exact-$\mathbb{Q}$ verified in `SOP27_ISP_UNLOCKS_CERT.json`):**
> For EVERY $M \ge 1$ and EVERY $r = t^{-1} = \varepsilon^{-2} > 1$, let $u \in (0, t)$ be the unique root of the genus-0 rational relation
> $$t = \frac{u(1 + u^M)}{1 + u^{M+2}} \qquad \Longleftrightarrow \qquad r(x) = \begin{cases} T_{k+1}(x)/T_k(x) & (M = 2k \text{ even}), \\ \dfrac{U_{k+1}(x)-U_k(x)}{U_k(x)-U_{k-1}(x)} & (M = 2k-1 \text{ odd}), \end{cases}$$
> where $x = \frac{u+u^{-1}}{2} = \cosh\alpha > 1$ and $T_k, U_k$ are Chebyshev polynomials of the first and second kinds. Then:
> 1. **Exact Perron Optimum & Algebraic Degree:**
>    $$W^*(M,\varepsilon) = 2\bigl(U_M(x) - 1\bigr) = 2\!\left(\frac{1 - u^{2M+2}}{u^M(1 - u^2)} - 1\right), \qquad \deg_x = 1 + \left\lfloor\frac{M}{2}\right\rfloor,$$
>    and the unique (up to scale) Perron eigenvector is $v_k = u^k + u^{M-k}$ ($0 \le k \le M$).
> 2. **Single Master Quadrinomial Controlling BOTH Dual Eigenvalue & Primal Charge Locations:**
>    The $M+2$ roots of the **single 4-term polynomial**
>    $$P_{M,t}(z) \coloneqq t z^{M+2} - z^{M+1} - z + t = 0$$
>    factor cleanly as $(1 - uz)(u - z)\,V(z)/(1 + u^{M+2})$: its 2 real reciprocal roots $\{u, u^{-1}\}$ determine $W^*$ and $v$, while its **$M$ simple unit-circle roots $z_1, \dots, z_M = e^{i\phi_j} \in S^1$** solve the **Blaschke level-set equation**
>    $$B_{M,t}(z) \coloneqq z^{M+1}\,\frac{1 - t z}{z - t} = -1 \qquad \Longleftrightarrow \qquad \frac{\cos\!\bigl(\frac{M+2}{2}\phi\bigr)}{\cos\!\bigl(\frac{M}{2}\phi\bigr)} = r,$$
>    and are the **exact unique optimal primal charge support points** (zeros of $V(z) = \sum_{k=0}^M v_k z^k$)!
> 3. **Exact Closed-Form All-$M$ Primal Weights (Zero Matrix Inversion Needed):**
>    The Carathéodory–Herglotz numerator $U(z)$ has the odd/$\sinh$ twin coefficients $u_k = \frac{2(1+u^M)(1+u^{M+2})}{u^M(1-u^2)}(u^k - u^{M-k})$, yielding the **exact manifestly-positive primal weights** for every $M \ge 1$ and every $j \in \{1,\dots,M\}$:
>    $$w_j = \bigl(W^*(M,\varepsilon) + 2\bigr)\,\frac{t}{u}\,\frac{|z_j - u|^2}{|z_j - t|^2}\,\frac{1}{M + 1 - P_t(\phi_j)}, \qquad P_t(\phi) \coloneqq \frac{1 - t^2}{|e^{i\phi} - t|^2}.$$
>    Here $M + 1 - P_t(\phi_j) = \frac{d}{d\phi}\arg B_{M,t}(e^{i\phi})\big|_{\phi=\phi_j} > 0$ is the exact **Blaschke phase velocity Jacobian**!

**Verification (`SOP27_ISP_UNLOCKS_CERT.json`):** For all $M \in \{1,2,3,4,5,6\}$, exact-$\mathbb{Q}$ polynomial arithmetic proves: (a) $A_{M,r} v = W^* v$ identically at sample $u = 2/5$, (b) the Chebyshev minimal polynomial has exact degree $1+\lfloor M/2\rfloor$, (c) the order-12 series $y_M(t) = t^M W^*/2$ matches all 6 certified series in `FEJER_RIESZ_ISP_CERT.json` **bit-for-bit**, (d) the polynomial congruence $\bigl(U(z) - \text{residue formula}\bigr) \equiv 0 \pmod{V(z)}$ holds **identically over $\mathbb{Q}$**, and (e) `mpmath` 40-digit spot-checks confirm $|w_j^{\text{formula}} - w_j^{\text{Vandermonde}}| \le 1.8 \times 10^{-40}$.

---

### Layer `L2` — Why #2: Self-Peeling Our OWN Unlock A — Why $\mathbb{Q}[i]$ Replaced FTA, AND Why Pure $\mathbb{Q}$ Eliminates $\mathbb{Q}[i]$ Too!

#### L2.1 Why did $\mathbb{Q}[i]$ suffice WITHOUT $\mathbb{C}$ or the Fundamental Theorem of Algebra?
Tao's §15 exposition and Claude's proof used the Fundamental Theorem of Algebra (and hence `Classical.choice` / topological completeness of $\mathbb{C}$) to factor $Q(z) = \prod (1 - u_j z)$ into linear factors over $\mathbb{C}$. Unlock A bypassed FTA by **inverting the map**: instead of choosing coefficients of $Q$ and solving for roots, construct finite $C_4$-orbits $\{u, iu, -u, -iu\} \subset \mathbb{Q}[i]$ whose Newton power sums are rational integers/fractions (`p_k = 0` for $4 \nmid k$, $p_{4m} = 4 u^{4m}$), and solve a **linear integer/rational system** for orbit multiplicities!
- **Why naive $\mathbb{Q}[i]$ (`D = 8q^4 + 10q^2 + 2`) paid a $4\times$ penalty over $2 r^2$:** Placing the 4-orbit at $u = \frac{1\pm i}{2q}$ puts $|u| = \frac{\varepsilon}{\sqrt{2}}$ strictly inside the disk $\overline{\mathbb{D}}_\varepsilon$, losing $(\sqrt{2})^{2M} = 2^M$ in the $2M$-th moment ($4\times$ at $M=2$).
- **Pythagorean $\mathbb{Q}[i]$ Cure (`N1`):** Placing 4-orbits on the **boundary** of $\overline{\mathbb{D}}_\varepsilon$ via primitive Pythagorean Gaussian rationals $u = \varepsilon \frac{a + bi}{c}$ ($a^2 + b^2 = c^2$, e.g. $(3,4,5) \implies \cos(4\theta) = -\frac{527}{625}$ giving leading constant $2.3719$; $(20,21,29) \implies 2.0096$) plus $O(c^4)$ integer packet repair achieves $\liminf_{r\to\infty} D_{\mathbb{Q}[i]}/r^M = 2$ for ALL $M \ge 1$!

#### L2.2 Self-Peeling Unlock A: *Why did we even need $\mathbb{Q}[i]$ or linear root factorization in the first place?*
Turn `SOP-27`'s *"Why?"* onto our own Unlock A! Why did we insist on having scalar multipliers $u_j \in \mathbb{C}$ or $\mathbb{Q}[i]$ on the diagonal of $Y$?
- **The hidden assumption we inherited from Tao §15:** That $Y$ must be **lower-bidiagonal** ($1\times 1$ diagonal blocks $u_j T$ with subdiagonal $\varepsilon$). Only a $1\times 1$ diagonal block demands linear factorization $Q(z) = \prod (1 - u_j z)$!
- **Why naive real $2\times 2$ skew-blocks FAIL (verified counterexample in `SOP27_ISP_UNLOCKS_CERT.json`):** A natural first attempt to stay over $\mathbb{R}$ is to embed $\pm i b T$ as the skew block $\begin{pmatrix} 0 & -bT \\ bT & 0 \end{pmatrix}$ and add the subdiagonal shift $\varepsilon$ to get $\begin{pmatrix} 0 & -bT \\ bT + \varepsilon & 0 \end{pmatrix}$. **This FAILS `Y^10 == 0` (`False`)!** Reason: adding $\varepsilon$ to the $(2,1)$ entry inside the block corrupts its characteristic polynomial from $\lambda^2 + b^2 T^2$ to $\lambda^2 + b^2 T^2 + \varepsilon b T$, destroying the power-sum cancellation!
- **Law 2b Transformational Steelman — Scaled Frobenius Companion Blocks over Pure $\mathbb{Q}$:**
  Instead of fighting the subdiagonal $\varepsilon$, **MAKE $\varepsilon$ THE EXACT SUBDIAGONAL OF A FROBENIUS COMPANION MATRIX!** For ANY real polynomial factor $g(z) = 1 + \sum_{j=1}^k a_j z^j \in \mathbb{Q}[z]$ (e.g., a quadratic factor $1 - t_b z + \delta_b z^2$ of a conjugate pair, a quartic factor $1 - 2x_b\varepsilon^2 z^2 + \varepsilon^4 z^4$ of a 4-orbit with $x_b = \cos(2\theta_b) \in [-1,1]\cap\mathbb{Q}$, OR an unfactored degree-$2M$ polynomial $g(z)$!), define the $k\times k$ **pure-$\mathbb{Q}$ scaled companion block** in $\mathrm{Mat}_k(\mathbb{Q}[T]/(T^d))$:
  $$C_\varepsilon(g; T) \coloneqq \begin{pmatrix}
    0 & 0 & \cdots & 0 & -a_k \varepsilon^{-(k-1)} T^k \\
    \varepsilon & 0 & \cdots & 0 & -a_{k-1} \varepsilon^{-(k-2)} T^{k-1} \\
    0 & \varepsilon & \ddots & \vdots & \vdots \\
    \vdots & \ddots & \ddots & 0 & -a_2 \varepsilon^{-1} T^2 \\
    0 & \cdots & 0 & \varepsilon & -a_1 T
  \end{pmatrix}.$$
  Place block $0$ as $[-T]$, followed by blocks $C_\varepsilon(g_1; T), \dots, C_\varepsilon(g_B; T)$ coupled ONLY by subdiagonal $\varepsilon$ between consecutive blocks, followed by block $D-1$ as $[+T]$.

> **Theorem 2 (Pure-$\mathbb{Q}$ Block-Companion Elimination Theorem — `N1`, exact-$\mathbb{Q}$ verified in `SOP27_ISP_UNLOCKS_CERT.json`):**
> For ANY polynomial factorization $Q(z) = \prod_{b=1}^B g_b(z) \in \mathbb{Q}[z]$ with $(1 - z^2)Q(z) \equiv 1 \pmod{z^d}$ and $\sum_b \deg g_b = D - 2$, the block-lower-triangular operator $Y \in \mathrm{Mat}_D(\mathbb{Q}[T]/(T^d))$ built from $C_\varepsilon(g_b; T)$ satisfies:
> 1. **Exact Characteristic Polynomial & Nilpotency over Pure $\mathbb{Q}$:** $\det(\lambda I_D - Y) = (\lambda^2 - T^2)\prod_{b=1}^B \lambda^{\deg g_b} g_b(T/\lambda) \equiv \lambda^D \pmod{T^d}$, hence $Y^D = 0$ identically by Cayley–Hamilton over the commutative ring $\mathbb{Q}[T]/(T^d)$ (with $Y^{D-1} \neq 0$).
> 2. **Exact Full Cyclicity & Endpoint Properties `(d)` & `(e)`:** Because the subdiagonal of $Y$ is $\varepsilon \neq 0$ on EVERY row $1, \dots, D-1$, $\{X^i Y^j e'\}_{0 \le i < d,\, 0 \le j < D}$ has exact rank $dD$ over $\mathbb{Q}$, AND $Y^d$ kills row $0$ and column $D-1$ identically!
> 3. **Total Elimination of $\mathbb{Q}[i]$, FTA, `Classical.choice`, Square Roots, AND Real-Space Doubling:** Every entry is a rational number in $\mathbb{Q}$. Over $\mathbb{R}$-Hilbert spaces, **$D_{\mathbb{R}} = D_{\mathbb{C}}$** (eliminating the $2\times$ complexification overhead!).

**Machine-Verified Pure-$\mathbb{Q}$ Witnesses (`SOP27_ISP_UNLOCKS_CERT.json`):**

| Case $(d, \varepsilon)$ | Pure-$\mathbb{Q}$ Construction | $D$ | `Y^D==0`, `Y^{D-1}!=0`, `rank==dD`, `(d)&(e)` | `max_mid_coeff` | Periodic $\|Y_{\mathrm{mid}}\|_{\mathrm{op}}$ (compare $2\varepsilon$) | vs Claude / Naive $\mathbb{Q}[i]$ |
|---|---|---:|:---:|:---:|:---:|---|
| $d=4, \varepsilon=1/2$ | 4 blocks of $2\times 2$ $C_{1/2}(1+\frac{1}{4}z^2)$ | **10** | ALL `True` (`40/40`) | `1/2` | `1.000000` (`= 2eps` exact!) | `20.1x` smaller than Claude (`201`) |
| $d=6, \varepsilon=1$ | 2 blocks of $2\times 2$ $(1\mp z + z^2)$ (irrational 6th roots!) | **6** | ALL `True` (`36/36`) | `1` | `1.618..` (entrywise $\ell^\infty = 1$) | `7.2x` smaller than Claude (`43`) |
| $d=6, \varepsilon=1/2$ | 9 quartic blocks $C_{1/2}(1 - 2x_k\varepsilon^2 z^2 + \varepsilon^4 z^4)$, $x = (-\tfrac{1}{18}, -\tfrac{7}{18}, 7\times -\tfrac{2}{9})$ | **38** | ALL `True` (`228/228`) | **`1/2`** | `1.0915` (entrywise $\ell^\infty = \varepsilon$, root-radius $= \varepsilon$) | **Absolute root-disk integer optimum!** `50.9x` vs Claude (`1,933`), `4.5x` vs $\mathbb{Q}[i]$ (`170`) |
| $d=6, \varepsilon=1/2$ | **Unfactored Claude $g_9(z)^9$** ($9$ copies of $C_{1/2}(1+\frac{1}{9}z^2+\frac{5}{81}z^4)$) | **38** | ALL `True` (`228/228`) | **`40/81 < 1/2`** | `1.0259` (zero root finding!) | **Matches exact integer optimum $D=38$ with ZERO root finding!** |
| $d=6, \varepsilon=1/2$ | **Unfactored $g_{10}(z)^{10}$** (strict operator-norm budget!) | **42** | ALL `True` | `11/25 < 1/2` | **`< 0.9834 < 1.000 = 2eps` STRICT!** (`col_l2^2 = 146/625 < 1/4`) | `46.0x` vs Claude (`1,933`), `4.05x` vs $\mathbb{Q}[i]$ (`170`) |
| $d=4, \varepsilon=1/2$ | *Falsified Control:* naive skew block $\begin{pmatrix}0&-bT\\bT+\varepsilon&0\end{pmatrix}$ | 10 | **`Y^10==0: False`** | `1/2` | — | Explains why companion structure is necessary |

*(Generalization to ALL even $r \ge 4$ at $M = 2$ in pure $\mathbb{Q}$:* The quartic-block system $\sum_{k=1}^J x_k = -r/2$ and $\sum_{k=1}^J x_k^2 = (J - r^2/2)/2$ with $J = (r^2+2)/2$ requires $\sum_{k=1}^J (x_k + \frac{r}{2J})^2 = \frac{1}{2}$ — which by **Lagrange's Four-Square Theorem** ALWAYS has a pure rational solution $x_k \in [-1,1]\cap\mathbb{Q}$ for every even $r \ge 4$, replacing the irrational $\sqrt{2J/(J-1)}$ of `FEJER_RIESZ_ISP_REPORT.md` §2 with pure rationals!)*

---

### Layer `L3` — Why #3: Self-Peeling Our OWN Unlock B — Non-Normal Companion Blocks Strictly BEAT $W^*(M,\varepsilon)$ for ALL $M \ge 4$!

Now turn `SOP-27`'s *"Why?"* onto our **OWN Unlock B**! Unlock B proved the airtight, zero-duality-gap lower bound:
$$W^*(M,\varepsilon) = 2 r^M + 2 r^{M-2} + O(r^{M-3}) \qquad (M \ge 3).$$
**WHY did we believe $2 + W^*(M,\varepsilon)$ was an unbreakable lower bound on Tao's §15 operator dimension $D$?**

- **The hidden assumption inside Unlock B:** That every middle block is *normal / diagonalizable* into $1\times 1$ scalars $u_j$ satisfying the **spectral-radius constraint** $|u_j| \le \varepsilon$!
- **What Tao's §15 convergence proof ACTUALLY requires:** Only that the Hilbert-space operator norm satisfies $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$ (matching the lower-bidiagonal operator norm $\| \varepsilon S + \operatorname{diag}(u_j T) \|_{\mathrm{op}} \le 2\varepsilon$ for $\|T\| \le 1$).
- **The Non-Normal Breakthrough:** Take $\mu$ copies of the **unfactored $2M \times 2M$ pure-$\mathbb{Q}$ companion block** $C_\varepsilon(g_\mu; T)$ of $g_\mu(z) = \operatorname{Tay}_{\le 2M}\bigl((1 - z^2)^{-1/\mu}\bigr) = 1 + \sum_{k=1}^M a_k(\mu) z^{2k}$, where $a_k(\mu) = \frac{1}{k!}\prod_{j=0}^{k-1}(\mu^{-1} + j)$. Its total middle dimension is $W_{\mathrm{comp}} = 2M\mu$. By Operator B4, the **strict** Hilbert-space operator-norm bound $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$ holds unconditionally whenever the exact rational column-$\ell^2$ inequality holds:
  $$\sum_{k=1}^M \bigl(a_k(\mu)\,r^k\bigr)^2 \le 1.$$
  Expanding $a_M(\mu) = \frac{1}{M\mu}\left(1 + \frac{H_{M-1}}{\mu} + O(\mu^{-2})\right)$ and $a_{M-1}(\mu) = \frac{1}{(M-1)\mu}(1 + O(\mu^{-1}))$ at $\mu = \frac{r^M}{M} + \Delta$:
  $$\left(\frac{r^M}{M\mu}\right)^2 + \left(\frac{r^{M-1}}{(M-1)\mu}\right)^2 + O(r^{-4}) \le 1 \quad \Longleftrightarrow \quad 2M\mu \ge 2 r^M + \left(\frac{M}{M-1}\right)^2 r^{M-2} + O(r^{M-3})!$$

> **Theorem 3 (Non-Normal Companion Strict Beat Past $W^*(M,\varepsilon)$ — `N1`, exact-$\mathbb{Q}$ verified in `SOP27_ISP_UNLOCKS_CERT.json`):**
> Under the **identical strict operator-norm budget** $\|Y_{\mathrm{mid}}(T)\|_{\mathrm{op}} \le 2\varepsilon$ ($\|T\| \le 1$), unfactored $2M\times 2M$ pure-$\mathbb{Q}$ companion blocks achieve:
> $$W_{\mathrm{comp}}^{\mathrm{strict}}(M,\varepsilon) = 2 r^M + \left(\frac{M}{M-1}\right)^2 r^{M-2} + O(r^{M-3}) \quad \text{vs.} \quad W^*(M,\varepsilon) = 2 r^M + 2 r^{M-2} + O(r^{M-3})\ (M \ge 3).$$
> Because $\left(\frac{M}{M-1}\right)^2 < 2 \iff M > 2 + \sqrt{2} \iff \mathbf{M \ge 4}$ ($d \ge 9$), **non-normal companion blocks STRICTLY BEAT the irreducible scalar-root-disk lower bound $W^*(M,\varepsilon)$ for EVERY $M \ge 4$ and all sufficiently large $r$!**

**Exact Machine-Verified Comparison (`SOP27_ISP_UNLOCKS_CERT.json`):**

| $M$ ($d=2M+2$) | $q$ ($\varepsilon=1/q$) | Exact Scalar-Disk Lower Bound $W^*(M,\varepsilon)$ | Strict Non-Normal Companion $W_{\mathrm{comp}}^{\mathrm{strict}} = 2M\mu_{\mathrm{strict}}$ | Strictly Below $W^*$? | Exact Savings $W^* - W_{\mathrm{comp}}^{\mathrm{strict}}$ |
|---:|---:|---:|---:|:---:|---:|
| $3$ ($d=8$) | $10$ | `2,000,204.01959...` | `2,000,238` | `False` ($\frac{9}{4} = 2.25 > 2$) | $-33.98$ |
| **$4$ ($d=10$)** | **$4$** | **`131,591.99185...`** | **`131,552`** ($\|Y_{\mathrm{mid}}\|_{\mathrm{op}} = 0.499696 \le 0.500$!) | **`True`** ($\frac{16}{9} = 1.778 < 2$) | **`+39.99` blocks** |
| **$4$ ($d=10$)** | **$10$** | **`200,020,007.99980...`** | **`200,017,800`** | **`True`** | **`+2,208.00` blocks** |
| **$5$ ($d=12$)** | **$10$** | **`20,002,000,208.0196...`** | **`20,001,562,740`** | **`True`** ($\frac{25}{16} = 1.5625 < 2$) | **`+437,468.02` blocks** |
| **$6$ ($d=14$)** | **$10$** | **`2,000,200,020,011.9998...`** | **`2,000,144,017,356`** | **`True`** ($\frac{36}{25} = 1.44 < 2$) | **`+56,002,656.00` blocks!!** |

**Why this happens physically/geometrically:** A companion matrix $C_\varepsilon(g_\mu)$ is strongly non-normal; its **pseudospectrum** is strictly larger than its spectrum, which works *in reverse* here: its **operator norm** $\approx \varepsilon + \|(a_k r^k)\|_2 \varepsilon$ can stay strictly $\le 2\varepsilon$ even while its roots $|u_j|$ poke outside $\overline{\mathbb{D}}_\varepsilon$ by $+0.1\%$–$5\%$! Thus Unlock B's scalar root-disk wall $|u_j| \le \varepsilon$ is **tight for normal/lower-bidiagonal blocks, and strictly suboptimal for non-normal companion blocks at $M \ge 4$!**

---

### Layer `L4` — Why #4: Global Conservation Laws — Dimension vs Splitting-Degree, Discrete Integrality Walls, & Commutator-Rank Geometry

#### L4.1 Peeling Block Degree Beyond $2M$ $\implies$ The Dimension vs Splitting-Degree Conservation Law
If growing companion block size from $1 \to 4 \to 2M$ eliminated $\mathbb{Q}[i]$ and broke past $W^*(M,\varepsilon)$, **what happens if we let the companion block size grow all the way to $D = d$?**
We land **directly on Tradacete's cyclic companion construction $B_\eta$** (Tao §15.4 / `FULL_PAPER_DOSSIER.md` §5.3)!
- **Scalar / Fejér–Riesz lower-bidiagonal** (block size $1$): $D \sim 2\varepsilon^{-2M}$ (exponential in $d$), splitting polynomial degree $= 2d$, Krylov condition number controlled by $O(\varepsilon^{-d})$.
- **Pure-$\mathbb{Q}$ companion blocks** (block size $2M$): $D \sim 2\varepsilon^{-2M}$ with strictly better subleading constant $(\frac{M}{M-1})^2 < 2$ for $M \ge 4$, pure $\mathbb{Q}$, same splitting degree $2d$.
- **Tradacete cyclic companion $B_\eta$** (block size $D = d$): $D = d = O(1)$ in $\varepsilon^{-1}$ (**complete collapse of dimension blowup!**), **PAID FOR** by raising the splitting polynomial degree from $2d$ to $md$ and blowing up the witness polynomial / Krylov condition number to $O(\eta^{-md})$!
- **Conservation Law:** You cannot simultaneously keep (i) extension dimension $D = \mathrm{poly}(d, \varepsilon^{-1})$, (ii) splitting polynomial degree $\le 2d$, AND (iii) uniformly bounded witness-polynomial norm $\|p(T)\|$. Every construction in ISP (Enflo, Read, Tao §15, Tradacete $B_\eta$, and super-quasinilpotent dense-orbit towers in `BadeaCalderaroNoorVianaReis2026`, `arXiv:2612.15738`) is a **point on the exact Pareto frontier trading Hilbert-space dimension $D$ against splitting-polynomial degree / Krylov condition number!**

#### L4.2 Peeling Continuous Measures Back to Discrete Atoms $\implies$ Exact Integrality Walls (`N1` Theorem 4)
Why did `FEJER_RIESZ_ISP_REPORT.md` §2 warn that *"no assertion of discrete parity collapse follows from symmetrizing a measure"*? Peeling the continuous-to-discrete quantization gap $D^*_{\mathrm{int}}(d, \varepsilon) - (2 + W^*(M,\varepsilon))$ yields **three exact theorems** (`SOP27_ISP_UNLOCKS_CERT.json`):

1. **Exact $M=1$ Bauer-Vertex Discrete Parity Collapse (`N1`, exact for ALL $\varepsilon > 0$):**
   For $d = 3$ ($p_1 = 0, p_2 = -2$), writing $u_j = \varepsilon(x_j + i y_j)$ ($x_j^2 + y_j^2 \le 1$), $-\operatorname{Re} p_2(u) = \varepsilon^2 \sum_{j=1}^n (y_j^2 - x_j^2) \le \varepsilon^2 \sum_{j=1}^n y_j^2$. Maximizing the convex function $\sum_{j=1}^n y_j^2$ over the polytope $[-1,1]^n \cap \{\sum y_j = 0\}$ attains its maximum at a **Bauer extreme point** (at most one coordinate in $(-1,1)$, the rest $\pm 1$), where $\sum y_j^2 \le 2\lfloor n/2 \rfloor$! Thus $2\lfloor n/2 \rfloor \ge r = \varepsilon^{-2}$, giving **exact parity collapse at $M=1$ for every real $\varepsilon > 0$**:
   $$D^*_{\mathrm{int}}(3, \varepsilon) = D^*_{\mathrm{int}}(4, \varepsilon) = 2 + 2\lceil \varepsilon^{-2} \rceil \qquad (\text{integrality gap } 2(\lceil r \rceil - r) \in [0, 2)).$$
2. **Exact All-$M$ Schur–Cohn $n = 2M+1$ Integrality Wall (`N1`, exact for ALL $M \ge 1$ and ALL $\varepsilon < 1$):**
   At $\varepsilon = 1$, $n = 2M$ suffices ($Q(z) = 1 + z^2 + \dots + z^{2M}$ has roots on $|u|=1$). What happens at $\varepsilon = 1^-$ ($r = 1 + \delta$)? Continuous $W^*(M, 1^-) = 2M + O(\delta)$ suggests $n = 2M+1$ should work! **IT NEVER DOES — FOR ANY $M \ge 1$!**
   - *4-Line Exact Proof:* Suppose $n = 2M+1$ points in $|u_j| \le \varepsilon < 1$ satisfy $d = 2M+1$. Then $Q(z) = \prod_{j=1}^{2M+1}(1 - u_j z) = 1 + z^2 + \dots + z^{2M} - \gamma z^{2M+1}$ has ALL roots in $|z| \ge \varepsilon^{-1} > 1$, so $|\gamma| = \prod |u_j| \le \varepsilon^{2M+1} < 1$. Apply one **Schur–Cohn step**: $TQ(z) \coloneqq Q(z) + \gamma Q^*(z)$ where $Q^*(z) = z^{2M+1}\overline{Q(1/\bar z)}$. Since $|Q^*(z)| = |Q(z)|$ on $|z|=1$ and $|\gamma| < 1$, Rouché's theorem guarantees $TQ(z)$ has **zero roots in $|z| \le 1$**. Yet directly computing coefficients (`SOP27_ISP_UNLOCKS_CERT.json` verified identically for $M=1..6$) gives:
     $$TQ(z) = (1 - |\gamma|^2) + \dots + 1\cdot z^{2M},$$
     whose root-product modulus is $1 - |\gamma|^2 \le 1$, contradicting all roots having $|z| > 1$!
   - **Consequence:** $D^*_{\mathrm{int}}(2M+1, \varepsilon) \ge 2M + 4$ for EVERY $\varepsilon < 1$, creating a universal **$+2$ discrete quantization jump** right below $\varepsilon = 1$!
3. **Exact $M=2, n=6$ Optimum (`N1`) & Honest `OPEN` Boundary for $n = 7$:**
   For $M=2, n=6, d=6$ ($w^3 + w^2 + w + c_6 = 0$, $w = u^2$, $c_6 \in \mathbb{R}$), factoring $w_1 = -a$ gives $|w_{2,3}|^2 = 1 - a + a^2 \ge \frac{3}{4}$ (uniquely minimized at $a = \frac{1}{2}$, $c_6 = \frac{3}{8}$), proving $r_{\max}(n=6, d=6) = 2/\sqrt{3} \approx 1.15470054$ (where $W^*(2, 2/\sqrt{3}) = \frac{4}{3}(1+\sqrt{7}) \approx 4.861 < 6$, a `1.139` integrality gap). Global `differential_evolution` over $(c_5, c_6, c_7) \in \mathbb{C}^3$ for $n = 7, d = 5$ collapses back to $c_5 = c_7 = 0, c_6 = \frac{3}{8}$ (`sampled`; rigorous global proof that $D^*_{\mathrm{int}}(2M+1,\varepsilon) = D^*_{\mathrm{int}}(2M+2,\varepsilon)$ for $M \ge 2$ is tagged **`OPEN`**, Law 4!).

#### L4.3 Commutator-Rank Geometry (`FEJER_RIESZ_ISP_REPORT.md` §§3–4)
Why can't Tao's §15 inductive chain directly solve the **tridiagonal ISP** (`Tao2013` §3.8.3)?
- Every tridiagonal operator has cut commutator rank $\operatorname{rk}([T, P_k]) \le 2$ across every coordinate prefix $P_k$.
- `FEJER_RIESZ_ISP_REPORT.md` §4 proves that across the old $d$-dimensional subspace $P = J J^*$, Tao's specific cyclic chain has outgoing rank $d$ and incoming rank $d$ (using the 2nd extension for $f_1$), so **$\operatorname{rk}([T_\infty, P]) = 2d$ persists identically to the norm limit**!
- Thus ANY ordered orthonormal basis respecting Tao's nested filtration must have bandwidth $\ge d \to \infty$. Simultaneously, `FEJER_RIESZ_ISP_REPORT.md` §3 constructs an explicit irreducible contractive tridiagonal nilpotent family $T = (x+y)(\partial_x - \partial_y)/(2n^2)$ with cut rank $= 2$ and non-vanishing endpoint Krylov Hankel determinants — proving that **filtration-respecting cut rank excludes Tao's chain, NOT the existence of a different basis or non-nested tridiagonal counterexample** (tridiagonal ISP remains `OPEN`, Law 4).

---

### Layer `L5` — DETERMINISTIC HALT AT MATHEMATICAL / PHYSICAL BEDROCK (`shouldContinuePeeling = false`)

Applying `SOP-27`'s formal termination predicate (`Sop27RecursiveWhyGate.lean`), every branch of the Why-Ladder has now hit an **irreducible mathematical/physical bedrock wall** where further *"Why?"* yields zero new buildable mechanisms (`marginal_buildable_yield = 0`, zero metaphysics, Law 4):

| Bedrock Wall | Exact Irreducible Formula / Principle | What It Permanently Seals |
|---|---|---|
| **1. Algebraic Cone & Essential-Norm Wall** | Ordered-field positivity $\sum u_j^2 \ge 0$ ($s(\mathbb{R})=\infty$ vs $s(\mathbb{Q}[i])=1$); Toeplitz/Fejér–Riesz cone $H_{M,r}(W) \succeq 0$; **Lomonosov essential-norm barrier** $|\langle p(T)v,w\rangle| \le \|p(T)\|_e\|v\|\|w\|$ | Forces non-compactness ($\|T\|_e > 0$), unbounded witness norms $\|p(T)\| \to \infty$, and non-orderability (or block companion matrices of size $\ge 2$) for $d \ge 3$. |
| **2. Harmonic-Capacity & Condition-Number Conservation Wall** | $\mathbb{Z}_M$ Haar bound $|a_M| \le 1 \implies C_M = 2$; Blaschke phase Jacobian $M+1-P_t(\phi_j)$; Dimension–Degree–Condition-Number frontier (Tao/Fejér–Riesz vs Non-Normal Companion vs Tradacete $B_\eta$) | Analogous to Shannon/Landauer capacity bounds: you can trade Hilbert dimension $D$ for splitting degree $md$ / Krylov ill-conditioning $\eta^{-md}$, or trade scalar root modulus for companion non-normality, **but you cannot break the joint capacity bound**. |
| **3. Discrete Lattice / Schur–Cohn Quantization Wall** | Bauer extreme-point bound $\sum y_j^2 \le 2\lfloor n/2 \rfloor$; Schur–Cohn root-product contradiction $1 - |\gamma|^2 \le 1$ on $TQ(z) = Q(z) + \gamma Q^*(z)$ | Seals exact $M=1$ integer optimum $2 + 2\lceil\varepsilon^{-2}\rceil$ and universal $+2$ quantization cliff at $\varepsilon = 1^-$ for all $M \ge 1$. |
| **4. Constructive / Foundational Completeness Wall** | Finite step = pure algebraic identity in $\mathrm{Mat}_D(\mathbb{Q}[T]/(T^d))$ (`[]` axioms, Pure-`Init`); Infinite operator $T_\infty = \lim T_n$ on $\ell^2$ requires Cauchy completion / separable completeness (Countable Choice / WKL boundary) | Cleanly bifurcates ISP formalization into a **100% axiom-free finite core over $\mathbb{Q}$** and an irreducible **separable-Hilbert-space analytic limit** — ZERO accidental `Classical.choice` or FTA leakage in the algebraic heart! |

**`SOP-27` Gate Verdict:** `HALT_AT_BEDROCK` (`shouldContinuePeeling = false`, 0 metaphysical layers, 4 concrete theorems sealed in `SOP27_ISP_UNLOCKS_CERT.json`).

---

## Section 3. Retrodictive Future-Back Inversion & Target-Repo Unlocks (`LPI-103`)

Standing in the **solved future** (where formal operator theory, SDP/moment duality, and constructive linear algebra work natively at the exact-operator level) and looking back at 2026 exposes **five absurd hidden defaults** currently treated as "natural":

1. **Absurd Default #1 (Linear-Factor Obsession):** Factoring $Q(z) \in \mathbb{Q}[z]$ into complex roots $u_j \in \mathbb{C}$ via FTA just to put $1\times 1$ diagonal scalars into a matrix — when $C_\varepsilon(g; T)$ over pure $\mathbb{Q}$ already has the exact characteristic polynomial, exact subdiagonal $\varepsilon$, full cyclicity, zero FTA, zero $\mathbb{Q}[i]$, AND $D_{\mathbb{R}} = D_{\mathbb{C}}$!
2. **Absurd Default #2 (Normal/Spectral-Radius Fetishism):** Bounding a non-normal perturbation $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$ by forcing every eigenvalue inside $|u_j| \le \varepsilon$ — throwing away a strict asymptotic improvement (`-56,002,656` blocks at $M=6, q=10$) that companion non-normality hands you for free at $M \ge 4$!
3. **Absurd Default #3 (Black-Box SDP Solvers on AR(1) Toeplitz Cones):** Throwing numerical interior-point SDP solvers at $(M+1)\times(M+1)$ Fejér–Riesz problems whose shifted kernel $K_{M,r} = (r^{|i-j|})$ has an **explicit tridiagonal inverse**, collapsing the entire primal+dual solution to a single 4-term quadrinomial $t z^{M+2} - z^{M+1} - z + t = 0$!
4. **Absurd Default #4 (Complexifying Real-Hilbert-Space Constructions):** Treating real-Hilbert-space ISP (`Badea2026b`) as needing complexification ($2\times$ dimension blowup) or ad-hoc real fixes when pure-$\mathbb{Q}$ companion blocks already live inside $\mathrm{Mat}_D(\mathbb{Q}[T]/(T^d))$ with $D_{\mathbb{R}} = D_{\mathbb{C}}$!
5. **Absurd Default #5 (Conflating Filtration-Fixed Cut Rank with Basis-Free Bandwidth):** Testing tridiagonalizability only on the fixed nested filtration of a single chain construction ($\operatorname{rk} = 2d$) instead of optimizing the orthonormal basis or searching non-nested tridiagonal continuant chains.

### Target-Repo-Assigned Future-Back Unlocks (`LPI-103`)

| Target Repo | Concrete Future-Back Unlock (Exact Equations) | Falsifiable Kill Gate & Matched Null | Concrete Next PR / Experiment |
|---|---|---|---|
| **1. `Foundation-0/math0`** *(+ `ISPPureInit` Pure-`Init` Lean `4.36.0`)* | **Pure-$\mathbb{Q}$ Block-Companion ISP Core (`Theorem 2` + `Theorem 4`):** Replace complex/$\mathbb{Q}[i]$ diagonal shielding with `C_eps(g; T)` in `Mat_D(Rat[T]/(T^d))`, formalizing: (i) Cayley–Hamilton $Y^D=0$, `(d)&(e)`, full cyclicity `rank = dD`, (ii) $D=38$ ($d=6, q=2$) and $D=42$ (strict operator norm), (iii) $M=1$ Bauer vertex theorem $D^*_{\mathrm{int}}(3,\varepsilon) = D^*_{\mathrm{int}}(4,\varepsilon) = 2+2\lceil\varepsilon^{-2}\rceil$, (iv) Schur–Cohn $n=2M+1$ wall, and (v) explicit $D_{\mathbb{R}} = D_{\mathbb{C}}$ witness resolving `Badea2026b` constructively with `[]` axioms (`packages=[]`). | **Kill Gate:** `lake build` + `leanchecker --fresh RC=0`, `#print axioms` $\subseteq \{\text{propext}, \text{Quot.sound}\}$ (ZERO `Classical.choice`, ZERO `sorry`), plus exact-$\mathbb{Q}$ rank & `Y^D=0` check matching `SOP27_ISP_UNLOCKS_CERT.json`. **Null Control:** Naive $2\times 2$ skew block MUST fail (`Y^10 != 0`). | Open PR in `Foundation-0/math0` (and `ISPPureInit v2`) adding `PureQCompanionShielding.lean`, `BauerVertexM1.lean`, and `SchurCohnOddWall.lean`. |
| **2. `Foundation-0/quotient-lp-bounds`** | **KMS Tridiagonal-Inverse Quadrinomial Engine & Non-Normal Operator-Norm SDP (`Theorem 1` + `Theorem 3`):** Generalize the KMS tridiagonal collapse $K_{M,r}^{-1} \implies P_{M,t}(z) = tz^{M+2}-z^{M+1}-z+t$ and Blaschke weights $w_j = (W^*+2)\frac{t}{u}\frac{|z_j-u|^2}{|z_j-t|^2}\frac{1}{M+1-P_t(\phi_j)}$ to arbitrary exponential-decay moment targets $s_k = -\alpha r^k$; PLUS formulate the **Non-Normal Companion Norm LP/SOCP** minimizing $D$ subject to $\sum_k |a_k|^2 r^k \le 1$ (strictly beating $W^*$ for all $M \ge 4$!). | **Kill Gate:** Exact-$\mathbb{Q}$ polynomial identity $U(z) \equiv \text{Blaschke residue} \pmod{V(z)}$ for $M=1..12$; non-normal SOCP MUST strictly beat $W^*(M,\varepsilon)$ for $M \ge 4$ and MUST match/not-beat $W^*$ when restricted to $1\times 1$ diagonal blocks (null control). | Open PR in `Foundation-0/quotient-lp-bounds` adding `kms_quadrinomial_duality/` (exact-$\mathbb{Q}$ verifier + SOCP non-normal benchmark vs $W^*$). |
| **3. `Foundation-0/point-charges`** | **2D Exterior-Multipole Discrete Quantization & Blaschke Screening (`Operator B2` + `Theorem 1` + `Theorem 4`):** Exact 2D logarithmic-potential shielding of exterior charge configurations $\{-1, +1\}$ (and general $K$-charge exterior constellations $\sum_{c=1}^K q_c \delta_{a_c}$) by $n$ unit charges in $\overline{\mathbb{D}}_\varepsilon$: exact Blaschke equilibrium locations $B_{M,t}(z_j)=-1$, bounded integer-charge rounding loss $n^*_{\mathrm{int}} - W^* = O_M(1)$, and exact Schur–Cohn forbidden-count theorem ($n = 2M+1$ impossible for all $\varepsilon < 1$). | **Kill Gate:** Exact exterior multipole cancellation $|\Phi(w) + D\log|w|| = O(|w|^{-d})$ verified algebraically over $\mathbb{Q}$ + exact Schur–Cohn impossibility certificate for $M=1..8$. **Null Control:** Random uniform boundary charges of count $W^*$ fail dipole/quadrupole screening at $O(1/\sqrt{W^*})$. | Open PR in `Foundation-0/point-charges` adding `multipole_screening_blaschke/` connecting directly to `point-charges#26` (3-charge equilibrium). |
| **4. `Foundation-0/aletheia`** | **Non-Normal Operator-Norm Bypass Pattern & `SOP-27` Self-Peel Case Study:** Codify the two reusable discovery operators unearthed here into `aletheia` playbooks: (a) **"Diagonalization-to-Companion Lifting"** (whenever a scalar root constraint forces FTA or an ordered-field obstruction, lift directly to scaled Frobenius companions over $\mathbb{Q}$), and (b) **"Normal-Wall Bypass"** (whenever a sharp dual LP bounds eigenvalues $|u_j| \le \varepsilon$, immediately probe whether the physical constraint is actually operator norm $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$, testing non-normal companions for a strict sub-LP break!). | **Kill Gate:** Automated `aletheia` self-test reproducing both `D=38/42` pure-$\mathbb{Q}$ companion lift and $M=4$ strict beat below $W^*$ in `< 2s` with `3x -I` parity. | Add case study & operator card `OP-COMPANION-LIFT` / `OP-NONNORMAL-BYPASS` to `Foundation-0/aletheia` + `cartography/UNLOCK_FRONTIER.md`. |

---

## Section 4. 5-Lens Neighbor Excavation (`U-1`–`U-5`) & Strict Law-5 Cross-Pillar Audit

### Lens `U-1` — Resonance-Threshold Probe Stencil (Critical Bifurcations)
Four razor-sharp phase transitions sit directly adjacent to Unlocks A & B:
1. **$d = 2 \to d = 3$ (Ordered-Field Collapse):** Real-scalar shielding jumps from trivial ($D = 2$) to **impossible** ($D_{\mathbb{R},\text{scalar}} = \infty$) the instant $k = 2$ activates $\sum u_j^2 = -2$.
2. **$\varepsilon = 1 \to \varepsilon = 1^-$ (Universal Schur–Cohn Quantization Cliff):** At $\varepsilon = 1$, $D^*_{\mathrm{int}}(2M+1, 1) = 2M+2$; for EVERY $\varepsilon < 1$, $D^*_{\mathrm{int}}(2M+1, \varepsilon) \ge 2M+4$ (a universal $+2$ discontinuous jump for all $M \ge 1$).
3. **$M = 3 \to M = 4$ (Non-Normal Companion Bifurcation):** $\left(\frac{M}{M-1}\right)^2$ crosses $2$ at $M = 2 + \sqrt{2} \approx 3.414$, flipping strict non-normal companion blocks from losing to $W^*$ ($M \le 3$) to **strictly beating $W^*$** for ALL $M \ge 4$!
4. **Cut Rank $2$ vs $2d$ (Tridiagonal Bandwidth Wall):** Irreducible tridiagonal nilpotents sit at cut rank $\le 2$, while Tao's nested chain locks into exact cut rank $2d \to \infty$.

### Lens `U-2` — Log / Dual-Transform Microscope
Four exact transforms expose hidden structure invisible in the raw polynomial $Q(z)$:
- **Logarithmic Transform ($\log Q(z)$):** Converts multiplicative root constraints into additive Newton power sums $p_k(u) = -2\cdot\mathbf{1}_{2|k}$ (linearizing the primal problem and exposing the $k=2$ real cone immediately).
- **KMS Matrix Inversion ($K_{M,r} \mapsto K_{M,r}^{-1}$):** Converts the dense $(M+1)\times(M+1)$ exponential Toeplitz matrix into a **3-diagonal discrete Helmholtz operator**, collapsing an arbitrary-$M$ SDP to a single 4-term quadrinomial $P_{M,t}(z) = 0$.
- **Blaschke Phase Coordinate ($\phi \mapsto \arg B_{M,t}(e^{i\phi})$):** Linearizes the optimal charge density — the primal weight $w_j$ is inversely proportional to the **Blaschke phase velocity** $M+1-P_t(\phi_j)$!
- **Companion-Matrix Lift ($g(z) \mapsto C_\varepsilon(g; T)$):** Replaces root-space nonlinear geometry with linear matrix-entry $\ell^2$ norm geometry, unlocking pure-$\mathbb{Q}$ witnesses AND the $M \ge 4$ strict beat!

### Lens `U-3` — Eigen-Mode / Factored-Basis Dissection
- **Symmetry Decomposition $V_4 = \mathbb{Z}_2^{\text{sign}} \times \mathbb{Z}_2^{\text{conj}}$:** Sign kills odd moments (making odd $d$ continuously free); conjugation makes moments real; $\mathbb{Z}_M$-rotation averages $P(\phi) \mapsto 1 + a_M\cos(M\phi)$ (locking $C_M = 2$).
- **Symmetric/Antisymmetric Eigenvector Twins:** The KMS Perron polynomial $V(z)$ has **even/$\cosh$ coefficients** $v_k = u^k + u^{M-k}$, while its Carathéodory numerator $U(z)$ has **odd/$\sinh$ coefficients** $u_k \propto u^k - u^{M-k}$ — exact discrete Sturm–Liouville / Jacobi orthogonal-polynomial duality!
- **Near-Neighbor Open Strike (Cyclotomic $\mathbb{Z}[\zeta_{4M}]$ vs Pure-$\mathbb{Q}$ Companion):** For $M \ge 3$, cyclotomic rings $\mathbb{Z}[\zeta_{4M}]$ place scalar atoms directly at the $2M$-th roots of $-1$ (achieving $D = 2r^M + O_M(r^{M-1})$ in a single cyclotomic field without FTA), **BUT** our Pure-$\mathbb{Q}$ Companion Theorem (`Theorem 2`) strictly dominates cyclotomic rings: it uses **ONLY $\mathbb{Q}$** (degree-1 field extension!), works for ALL $M$ simultaneously, needs zero root finding, AND beats $W^*$ for $M \ge 4$!

### Lens `U-4` — Blemishes-as-Portals (Every Failure Turned Into a Theorem!)
1. **Blemish 1 (Naive $2\times 2$ skew block failed `Y^10 == 0`):** Probing *why* the subdiagonal $\varepsilon$ corrupted $\det(\lambda I - Y)$ immediately birthed the **Pure-$\mathbb{Q}$ Scaled Frobenius Companion Theorem (`Theorem 2`)** AND the **$M \ge 4$ Non-Normal Strict Beat (`Theorem 3`)**!
2. **Blemish 2 (`r = 49/36`, $\varepsilon = 6/7$ gave rational $W_2 = 49/8$ in `FEJER_RIESZ_ISP_REPORT.md`):** Asking *why* $\sqrt{r^4 + 8r^2}$ became rational at $r = 49/36$ exposes the exact algebraic identity $r = \frac{2x^2 - 1}{x} \implies r^2 + 8 = \left(\frac{2x^2 + 1}{x}\right)^2$ (satisfied at $x = 9/8$, giving $r = 49/36$ and $W_2 = 2(U_2(9/8)-1) = 8(81/64)-4 = 49/8$ identically!) and in $u$, $(1+u^4)^2 + 8u^2(1+u^2)^2 = (1 + 4u^2 + u^4)^2$. More generally, $t = \frac{u(1+u^M)}{1+u^{M+2}}$ produces an **infinite dense family of exact rational $(r, W^*)$ pairs for EVERY $M \ge 1$** simply by picking any $u \in (0,1)\cap\mathbb{Q}$!
3. **Blemish 3 (Non-integer $W^*$ & odd $n$ friction):** Probing why discrete $n$ fails to match $W^*$ at $\varepsilon = 1^-$ uncovered both the **$M=1$ Bauer Vertex Collapse** and the **all-$M$ Schur–Cohn $n=2M+1$ Impossibility Wall (`Theorem 4`)**!
4. **Blemish 4 (Entrywise $\ell^\infty = 1/2$ vs operator norm `1.0915` on `D=38` quartic blocks):** Checking the exact periodic symbol norm caught the `2.6%–9.2%` operator-norm slack on `D=38`, producing the strictly-certified **`D = 42`** pure-$\mathbb{Q}$ witness (`||Y_mid||_op < 1.0`) AND proving that **`M >= 4` beats $W^*$ even with ZERO operator-norm slack!**

### Lens `U-5` — Twin-Axis Antipode Screening & Strict Law-5 Cross-Pillar Audit

**Every cross-pillar link audited strictly under Law 5 (Stage A $\to$ B bare operator test — ZERO vocabulary smuggling!):**

| Pillar / Repo | Claimed Connection | Exact Bare-Operator Audit | Law-5 Verdict |
|---|---|---|---|
| **`Foundation-0/point-charges`** | Spectral shielding $\leftrightarrow$ 2D log-potential exterior multipole screening | Identical equation: $\Phi(w) = -\log|w^2-1| - \int \log|w-u|\,d\mu(u) = -D\log|w| + O(|w|^{-d})$. Same harmonic-measure balayage, same discrete charge quantization $D^*_{\mathrm{int}} - W^*$. | **`EXACT_ISOMORPHISM`** |
| **`Foundation-0/quotient-lp-bounds`** | Dual LP $\leftrightarrow$ Carathéodory–Toeplitz / Fejér–Riesz Gram-SOS cone | Identical SDP: $\min\{W : W I - A_{M,r} \succeq 0\} = \max\{\operatorname{tr}(AG) : G \succeq 0, \operatorname{tr} G = 1\}$. Directly upgrades repo with KMS tridiagonal inverse + Blaschke weights + non-normal SOCP. | **`EXACT_ISOMORPHISM`** |
| **`Foundation-0/math0` / `ISPPureInit`** | Constructive ISP $\leftrightarrow$ Pure-`Init` Lean `4.36.0` `[]`-axiom algebraic witness | Identical ring-theoretic Cayley–Hamilton core in $\mathrm{Mat}_D(\mathbb{Q}[T]/(T^d))$. Directly upgrades `ISPPureInit` from $\mathbb{Q}[i]$ ($D=170$) to pure $\mathbb{Q}$ ($D=38/42$) with $D_{\mathbb{R}} = D_{\mathbb{C}}$. | **`EXACT_ISOMORPHISM`** |
| **`arXiv:2612.15738` (`BadeaCalderaroNoorVianaReis2026`, convex-set / super-quasinilpotent ISP)** | Quantitative decay rates for super-quasinilpotent / hypercyclic dense-orbit counterexamples | Same Dimension–Degree–Condition-Number Pareto frontier (`L4.1`), **with explicit obstruction:** `2612.15738` requires spectral radius $\rho(T) = 0$ (quasinilpotency) and convex-set invariance, whereas Tao §15 controls only $\|T_n - T_{n-1}\|$ without enforcing $\lim \|T_\infty^k\|^{1/k} = 0$! Exact target for quantitative tower-rate experiment. | **`STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`** |
| **`K-12` Pillar: `SiliQuant` / Quantized Moment Rounding ($D^*_{\mathrm{int}} - W^*$)** | Discrete atom rounding $w_j \mapsto \lfloor w_j/2 \rfloor$ + packet repair $\leftrightarrow$ weight quantization error cancellation | **Bare-operator check:** Both round continuous real weights onto an integer lattice while compensating low-order polynomial/linear moments with bounded residual ($\|r\|_\infty \le M$). **Obstruction:** `SiliQuant` minimizes quadratic Hessian error $\Delta w^\top H \Delta w$ over unconstrained signed lattice $\mathbb{Z}^N$ (allowing negative weights!), whereas ISP requires **nonnegative integer multiplicities $\mathbb{Z}_{\ge 0}$** (causing the Schur–Cohn $+2$ cliff and Bauer vertex bound that DO NOT occur for signed quantization!). | **`STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`** *(NO transfer of signed `SiliQuant` theorems to positive-charge ISP; however, bounded-residual packet repair transfers in reverse to nonnegative/unsigned codebook allocation!)* |
| **`K-12` Pillar: `P538` ($\mathbb{Q}[i]$ Circuit Schur Complement)** | Both use $\mathbb{Q}[i]$ exact arithmetic | **Surface homonym ONLY:** `P538` uses $\mathbb{Q}[i]$ for Hermitian passivity $I - S^\dagger S \succeq 0$ at rational frequency $i\omega$; Unlock A used $\mathbb{Q}[i]$ solely for $i^2 = -1$ ($s(\mathbb{Q}[i])=1$) — and Layer `L2` eliminated $\mathbb{Q}[i]$ altogether in favor of pure $\mathbb{Q}$ companions! | **`REJECTED_VOCAB_SMUGGLING`** |
| **Surface homonyms (`NeDO` Gram $G$, `Cayley` / `Chebyshev` keywords in unrelated tracks)** | Shared names "Gram matrix", "Chebyshev", "Cayley" | Unrelated domains/operators (`NeDO` $SO(3)$ frame invariance vs Toeplitz AR(1) tridiagonal inverse). | **`REJECTED_VOCAB_SMUGGLING`** |

---

## Section 5. Exact Summary of Top Nearby Hidden Discoveries Ready for Immediate Execution

1. **Pure-$\mathbb{Q}$ Companion Block Realization Eliminating $\mathbb{Q}[i]$, FTA, `Classical.choice`, and $2\times$ Real-Space Overhead (`Theorem 2`):** Hits exact root-disk integer optimum $D=38$ ($d=6, q=2$; `50.9x` vs Claude, `4.5x` vs $\mathbb{Q}[i]$) and strict operator-norm $D=42$ (`||Y_mid||_op < 2eps`), and solves `Badea2026b`'s real-Hilbert-space ISP with $D_{\mathbb{R}} = D_{\mathbb{C}}$ and ZERO complex numbers!
2. **Non-Normal Companion Strict Beat Past $W^*(M,\varepsilon)$ for ALL $M \ge 4$ (`Theorem 3`):** Under the exact same strict operator-norm budget $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$, unfactored $2M\times 2M$ pure-$\mathbb{Q}$ companion blocks strictly beat the irreducible scalar-root-disk Fejér–Riesz lower bound $W^*(M,\varepsilon)$ (`-56,002,656` blocks at $M=6, q=10$), proving the spectral-disk wall $|u_j| \le \varepsilon$ is a normal-matrix artifact!
3. **Exact All-$M$ KMS Quadrinomial & Blaschke Primal-Weight Theorem (`Theorem 1`) + All-$M$ Schur–Cohn $n=2M+1$ Integrality Wall (`Theorem 4`):** Collapses the entire $(M+1)\times(M+1)$ Fejér–Riesz SDP for every $M \ge 1$ into one 4-term polynomial $t z^{M+2} - z^{M+1} - z + t = 0$ with exact closed-form Blaschke primal weights $w_j$, while proving exact $M=1$ Bauer parity collapse and a universal $+2$ discrete quantization jump at $\varepsilon = 1^-$ for every $M \ge 1$.
