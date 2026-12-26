You are an autonomous frontier-physics & exact-verification research engineer building a brand-new standalone public repository for `aska-physical`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5l-metamaterial-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `aska-physical/metamaterial-certs`
- **License:** MIT (`LICENSE` file with copyright `aska-physical Contributors`, 2026)

### Mission — Exact Metamaterial Bloch–Floquet Bandgaps, Topological SSH / Kane–Lubensky Polarization, Maxwell–Calladine Isostaticity & Auxetic Poisson-Ratio Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier & SIMD/C11 Bloch transfer-matrix sweep engine) certificate engine covering the exact algebraic invariants of mechanical, acoustic, and photonic metamaterials:

1. **Exact 1D Diatomic / Periodic Layered Bloch–Floquet Transfer-Matrix Bandgap Certificates:**
   - Discrete mass-spring diatomic chain ($m_1, m_2 \in \mathbb{Q}_{>0}$, alternating spring constants $k_1, k_2 \in \mathbb{Q}_{>0}$) and 1D discrete Schrödinger / photonic transfer matrices $T(\lambda) \in \mathrm{SL}(2, \mathbb{Q}[\lambda])$ ($\det T(\lambda) \equiv 1$ identically!):
     - Certify exact **unimodularity** $\det T(\lambda) = 1$ via exact integer/rational arithmetic.
     - Certify the exact **dispersion polynomial** $\Delta(\lambda) = \operatorname{tr} T(\lambda) \in \mathbb{Q}[\lambda]$:
       - **Exact Passband witnesses:** $|\Delta(\lambda)| < 2$ (strictly propagating Bloch wave with $2 \cos(k a) = \Delta(\lambda)$).
       - **Exact Stopband / Bandgap witnesses:** $|\Delta(\lambda)| > 2$ (evanescent decay strictly certified with exact rational Floquet discriminant $\Delta(\lambda)^2 - 4 > 0$ — proving **zero** propagating states at frequency $\omega^2 = \lambda$!).
       - **Exact Band-Edge Bifurcation witnesses:** $|\Delta(\lambda)| = 2$ (e.g., exact acoustic upper edge $\omega_-^2 = 2 k / m_{\max}$ and optical lower edge $\omega_+^2 = 2 k / m_{\min}$ for equal springs $k_1=k_2=k$, plus exact staggered-spring SSH gap $\omega^2 \in (2 k_{\min}/m, 2 k_{\max}/m)$ for $m_1 = m_2 = m$, certifying the **exact gap width** $\Delta\omega^2 = 2|k_1 - k_2|/m$!).
     - Certify **N-cell supercell exponential transmission attenuation** $T(\lambda)^N$ via exact integer/rational matrix powering: certify exact growth of $\|T(\lambda)^N\|_F^2$ inside a bandgap vs exact boundedness (exact Chebyshev $U_{N-1}(\Delta/2)$ identity) inside a passband!

2. **Exact Topological SSH / Kane–Lubensky Winding Number & Localized Edge-Mode Certificates:**
   - 1D Su–Schrieffer–Heeger (SSH) mechanical/tight-binding chain with intra-cell coupling $v \in \mathbb{Q}_{>0}$ and inter-cell coupling $w \in \mathbb{Q}_{>0}$:
     - Certify the exact **topological Zak/winding invariant** via exact algebraic parity at the two time-reversal-invariant momenta $k = 0$ ($h(0) = v + w > 0$) and $k = \pi$ ($h(\pi) = v - w$):
       - **Trivial phase ($v > w$):** $\operatorname{sgn}(h(0) \cdot h(\pi)) = +1$ ($\nu = 0$), finite open chain of $2N$ sites has exact $\det H_{\text{open}} \ne 0$ and zero exact edge modes.
       - **Topological phase ($w > v$):** $\operatorname{sgn}(h(0) \cdot h(\pi)) = -1$ ($\nu = 1$), certifying the **exact analytical left/right exponentially localized zero-mode eigenvector** $\psi_j = (-v/w)^j$ ($H_{\text{semi-inf}} \psi = 0$ identically, exact rational decay factor $|v/w| < 1$, plus exact finite-size hybridization splitting $\pm v (-v/w)^{N-1}$ on an open chain of $N$ dimers verified via exact rational $H \psi - \lambda \psi$ residual!).
     - Certify the **exact topological phase transition / gap closing** at $v = w$ ($h(\pi) = 0$, Dirac point) and exact **domain-wall Jackiw–Rebbi zero mode** pinned at the interface between a $(v > w)$ trivial region and a $(w > v)$ topological region — exact zero-eigenvalue vector $H_{\text{wall}} \psi = 0$ with **ZERO residual** in $\mathbb{Q}$!

3. **Exact Maxwell–Calladine Index Theorem & Topological Mechanical Lattice (Kagome / Frame) Certificates:**
   - Exact equilibrium/compatibility matrix $C \in \mathbb{Q}^{E \times d V}$ for pinned and periodic 2D/3D pin-jointed metamaterial unit cells (square grid, triangulated truss, regular Kagome, distorted/twisted Kane–Lubensky Kagome, re-entrant auxetic cell, 3D octet truss):
     - Certify the exact **Maxwell–Calladine Rank-Nullity Index Theorem** over $\mathbb{Q}$ via exact rational Gauss–Jordan RREF (zero floats!):
       $$N_0 - N_s = d V - E - n_{\text{pin}}$$
       verifying explicit exact rational bases for BOTH the **infinitesimal zero-mode space** $\ker(C)$ ($C u = 0$, dimension $N_0$) AND the **self-stress state space** $\ker(C^\top)$ ($C^\top t = 0$, dimension $N_s$), plus exact rank $r = \operatorname{rank}(C)$ certifying $r + N_0 = d V - n_{\text{pin}}$ and $r + N_s = E$!
     - Certify the **exact Guest–Hutchinson / twisted-Kagome rigidity transition**: undeformed regular Kagome possesses exact rational straight-line self-stresses ($N_s > 0$) and Guest zero modes ($N_0 > 0$), whereas a rational twisted-Kagome distortion eliminates the straight-line self-stress (`N_s` drops by exact integer jump while $N_0 - N_s$ stays strictly invariant!).

4. **Exact Auxetic (Negative Poisson's Ratio $\nu < 0$) & Hashin–Shtrikman / Voigt–Reuss Elasticity Bound Certificates:**
   - Exact **re-entrant hexagonal honeycomb** & **rotating-squares chiral** kinematic models with exact rational cell geometry (Pythagorean angles $\cos\theta = 3/5, \sin\theta = 4/5$ and $\cos\theta = 5/13, \sin\theta = 12/13$):
     - Certify exact rational **effective Poisson's ratio** $\nu_{12} = -\frac{\epsilon_2}{\epsilon_1} < 0$ (e.g., exact rational $\nu = -1$ for rotating rigid squares and exact rational $\nu_{12} \in (-2, 0)$ for re-entrant honeycombs via exact hinge-flexure compliance matrix), contrasting directly with convex honeycomb ($\nu_{12} > 0$).
   - Exact **2D/3D Voigt–Reuss–Hill & Hashin–Shtrikman** composite effective-modulus bracket certificates for two-phase isotropic composites ($K_1, G_1, K_2, G_2, f_1, f_2 \in \mathbb{Q}_{>0}$):
     - Certify exact rational ordering $K_{\text{Reuss}} \le K_{\text{HS}}^- \le K_{\text{HS}}^+ \le K_{\text{Voigt}}$ and $G_{\text{Reuss}} \le G_{\text{HS}}^- \le G_{\text{HS}}^+ \le G_{\text{Voigt}}$ with exact rational positivity of every stiffness tensor eigenvalue ($3K > 0, 2G > 0$ — thermodynamic stability $-1 < \nu < 1/2$ in 3D, $-1 < \nu < 1$ in 2D!) plus sharp negative controls violating the thermodynamic stability bound ($\nu = 1/2 + 10^{-7}$ or $\nu = -1 - 10^{-7}$) or HS bounds.

5. **Exact `binary64` Transfer-Matrix Catastrophic Overflow/Loss-of-Unimodularity Contrast + High-Speed C11 Engine:**
   - Demonstrate an explicit 40-cell bandgap supercell where naive `binary64` matrix multiplication loses $\det(T^{40}) = 1$ (catastrophic numerical drift in $\det T^N$ as eigenvalues grow exponentially!) whereas exact integer/rational arithmetic preserves $\det(T^N) = 1$ identically!
   - Implement a **standalone C11** checked `__int128` verifier (and fast frequency-grid Bloch transfer-matrix sweep benchmark comparing C11 `-O3` vs Python on `>= 10,000` rational frequency points with exact parity!).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the clearly isolated `binary64` unimodularity-loss contrast demo).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics/mechanics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5l-metamaterial-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5L_METAMATERIAL_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified mathematical & mechanical highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
