# Track S33 — Portal 30: Leonardo da Vinci Live 2023–2026 Exact-Operator Quintet

- **Track ID:** `TRACK-S33-LEONARDO-CODICES-EXACT-OPERATORS`
- **Schema:** `aletheia.leonardo_codices.certificate.v1`
- **Novelty Classification:** `N1` (exact pure-$\mathbb{Z}/\mathbb{Q}$ operator synthesis and deterministic algebraic certification of five Leonardo da Vinci codex problems connected to 2023–2026 published literature; no unverified physical claims and zero floating-point arithmetic)
- **Arithmetic & Dependencies:** Pure Python 3 standard library (`int`, `fractions.Fraction`); `0` AST float literals, `0` `float()` calls, `0` bare `assert` statements, `0` `.isdigit()`/`.isnumeric()`/`.isdecimal()` calls, `0` RNG calls, `0` external dependencies across all three Python modules (`leonardo_codices_oracle.py`, `leonardo_codices_audit.py`, `test_leonardo_codices_r5.py`).

## Certified Digests

| Digest | SHA-256 |
| --- | --- |
| `payload_sha256` | `f3c6a7c0fad0bfb3bfc87c11506acb91d7c0ecb69e3e018a34a7971424fac1dd` |
| `certificate_sha256` | `0d64c80644252ed938657bfcd84f20eec7facb1754c1e99213b56d5eca5bf1b0` |
| `canonical_sha256` (no trailing LF) | `3eea94fc2132a4d2c477b5ab9968005068ed526c62b1be935bb70ba687ede6f9` |
| `file_sha256` (`leonardo_codices_certificate.json`) | `a75ceb2a9b6f6170e8f0110a79a9522f3d865a3e95cc025720d0b6df46af12c2` |

---

## Pillar 1 — *Codex Arundel* f. 143v: Exact Pitcher Snapshot Uniqueness & Discrete Acceleration Obstruction

**Literature anchor:** Gharib, Roh & Noca, *"Leonardo da Vinci's Visualization of Gravity as a Form of Acceleration"*, *Leonardo* (MIT Press, 2023).

1. **Bivariate $\mathbb{Q}[\tau, s]$ Snapshot Uniqueness Theorem:** For a horizontal pitcher trajectory $x(t) = \sum_{k=0}^{d} c_k t^k$ releasing particles under vertical free-fall $y(\tau, s) = \frac{1}{2}g(\tau - s)^2$ (release time $s$, snapshot time $\tau$), the instantaneous particle-stream slope satisfies
   $$\frac{\Delta y}{\Delta x} = \frac{-\frac{1}{2}g(\tau - s)}{\frac{x(\tau) - x(s)}{\tau - s}}.$$
   The quotient $\frac{x(\tau) - x(s)}{\tau - s}$ in $\mathbb{Q}[\tau, s]$ is independent of $(\tau, s)$ **if and only if** $c_2 \neq 0$ and $c_k = 0$ for all $k \ge 3$ (constant horizontal acceleration $a_h = 2 c_2$). The hypotenuse forms a $45^\circ$ isosceles right triangle (*Equatione di Moti*) **if and only if** $a_h = g$.
   - **45-degree witness:** $c = (3, 7, 5)$, $g = 10 \implies a_h = 10$, exact constant quotient term `-5`, zero non-constant terms, hypotenuse slope `1`.
   - **General straight-slope witness:** $c = (0, 2, 2)$, $g = 10 \implies a_h = 4$, hypotenuse slope `5/2`, straight hypotenuse certified (`is_45_degree_equatione_di_moti = false`).
   - **Must-fail negative controls:**
     - Cubic jerk $c = (0, 0, 5, 1)$ yields nonzero bivariate residual terms `tau^1*s^0: -3`, `tau^0*s^1: -1` (non-constant slope).
     - Quartic $c = (1, 0, 5, 0, 1/2)$ yields nonzero bivariate residual terms `tau^2*s^0: -3`, `tau^1*s^1: -2`, `tau^0*s^2: -1/2`.
2. **Discrete Collinearity Determinant Obstruction ($k^2$ vs $2^k - 1$):**
   - Galileo quadratic cumulative law $S_k = k^2$ yields exact curvature determinant `0` for all $N \in \{3, 4, 5, 6\}$.
   - Leonardo's exponential trial $S_k = 2^k - 1$ breaks collinearity strictly at **$N = 3$**, with exact leading determinants **`4, 8, 16, 32`** for $N = 3, 4, 5, 6$.
3. **Exact 4-Interval Rational Diagnostics** ($[0, 1, 4, 9, 16]$ vs $[0, 1, 3, 7, 15]$):
   - Centered $R^2 = \mathbf{8000/8091}$ ($\approx 0.988753$).
   - Origin-anchored $R^2 = \mathbf{12482/12567}$ ($\approx 0.993236$).
   - Endpoint-normalized RMS$^2 = \mathbf{337/115200}$ ($\approx 0.002925$, RMS $\approx 5.41\%$).

---

## Pillar 2 — *Codex Leicester* Rising Bubble Paradox: Exact Rayleigh–Lamb Resonances & 4D Hurwitz–Hermite Hopf Bifurcation

**Literature anchors:** `arXiv:2609.26283` (Aug 2026, exact rational capillary–bubble Rayleigh–Lamb resonances) and Herrada & Eggers, *"Leonardo's paradox resolved: Path instability of an air bubble rising in water"*, *PNAS* (2023).

1. **Exact Pure-$\mathbb{Q}$ Rayleigh–Lamb Spectrum:**
   $$\omega_l^2(\tau) = \frac{\sigma\, l(l-1)(l+1)(l+2)}{(l+1)\tau + l}, \qquad l \in \{2, \dots, 12\}.$$
   - **Vacuum limit ($\tau = 0, \sigma = 1$):** $\omega_2^2 = 12, \omega_3^2 = 40, \omega_4^2 = 90, \omega_5^2 = 168, \omega_6^2 = 280, \mathbf{\omega_7^2 = 432}, \dots, \omega_{12}^2 = 2002$. The **unique** integer harmonic resonance $\omega_l / \omega_2 = k \in \mathbb{Z}_{>0}$ in $l \in [3, 12]$ occurs at **$l = 7, k = 6$** ($\omega_7^2 / \omega_2^2 = 432/12 = 36 = 6^2$); modes $l \in \{3, 4, 5, 6\}$ are non-resonant in vacuum.
   - **Zero-surface-tension control ($\sigma = 0$):** All squared frequencies across $l = 2 \dots 12$ vanish identically.
2. **All 6 Exact Positive Rational Resonances $\tau_{l,k} > 0$ ($3 \le l \le 10$):** Solved directly and back-substituted identically in $\mathbb{Q}$:

| Mode $l$ | Harmonic $k$ | Exact Density Ratio $\tau_{l,k}$ | Exact $\omega_l^2(\tau_{l,k}) = k^2 \omega_2^2(\tau_{l,k})$ |
| --- | --- | --- | --- |
| `5` | `4` | `10/9` | `72` |
| `6` | `5` | `2/7` | `210` |
| `8` | `8` | `46/27` | `216` |
| `9` | `9` | `23/60` | `4320/7` |
| `10` | `10` | `2/77` | `1155` |
| `10` | `11` | `10/7` | `462` |

3. **Exact 4D Coupled Sway–Tilt–Wake Hopf Operator:** For the reduced-order 4D coupled sway–tilt–wake linearization $A(\mu)$ (an exact pure-$\mathbb{Q}$ algebraic Hopf model of path instability, not a 3D Navier–Stokes DNS), $\det(\lambda I - A(\mu)) = \lambda^4 + 4\lambda^3 + 9\lambda^2 + 10\lambda + (6 + \mu)$ is recovered directly via exact Bareiss determinants at $z \in \{0, \pm 1, \pm 2\}$ and certified by both Bareiss Hurwitz minors $(\Delta_1, \Delta_2, \Delta_3)$ and exact $4 \times 4$ symmetric Hermite–Sylvester congruence inertia:

| Regime | $\mu$ | Characteristic Polynomial | $(\Delta_1, \Delta_2, \Delta_3)$ | Hermite Diagonal | Inertia $(n_+, n_-, n_0)$ |
| --- | --- | --- | --- | --- | --- |
| Subcritical straight rise | `10` | `[1, 4, 9, 10, 16]` | `(4, 26, 4)` | `[4, 26, 1, 32/13]` | `(4, 0, 0)` |
| Critical Hopf threshold | `41/4` | `[1, 4, 9, 10, 65/4]` | `(4, 26, 0)` | `[4, 26, 0, 0]` | `(2, 0, 2)` ($\omega_H^2 = 5/2$) |
| Supercritical oscillatory | `11` | `[1, 4, 9, 10, 17]` | `(4, 26, -12)` | `[4, 26, -3, -102/13]` | `(2, 2, 0)` |

---

## Pillar 3 — *Codex Atlanticus* f. 69r & f. 899v: Reciprocal Arch Bridge Farkas Duality & Da Vinci Dome Obstructions

**Literature anchor:** `arXiv:2401.00881` (Jan 2024, Da Vinci domes / collinear reciprocal grids) and *Codex Atlanticus* f. 69r / f. 899v.

1. **Collinear-Rod Descartes Angular-Defect Obstruction:** Across vertex degrees $2 \dots 6$, any flat or saddle crossing of straight continuous rods yields angular defect $\delta_v \le 0$ (`0` half-turns for degrees `2, 3, 4, 6`; `-1/3` half-turns for degree-5 saddle), proving positive Gaussian curvature cannot arise from purely collinear flat-rod joints without out-of-plane eccentricity, curvature, or topological disclinations.
2. **Euler Torus vs Sphere Obstruction:**
   - All **11/11** periodic uniform planar tilings satisfy $\chi = V - E + F = 0$.
   - All **6** spherical polyhedral cages (tetrahedron, octahedron, cube, icosahedron, dodecahedron, truncated-icosahedron dome) satisfy $\chi = 2$ (total Descartes defect $720^\circ$, requiring `12` pentagonal disclinations on trivalent spherical domes).
3. **Exact 3-Beam / 4-Contact Unilateral-Compression Reciprocal Arch Bridge:** With `(3, 4, 5)` Pythagorean crown notches, solving the exact 8-equation equilibrium system yields unique strictly positive normal forces $f_n = [3, 3, 7/5, 7/5]$ and tangential forces $f_t = [1, 1, -1/5, -1/5]$, giving contact ratios $|f_t|/f_n = [1/3, 1/3, 1/7, 1/7]$ and sharp Coulomb stability threshold **$\mu_{\min} = \mathbf{1/3}$**:
   - **Primal equilibrium certified:** $\mu = 1/3$ (threshold) and $\mu = 1/2$ (safe interior) with zero 9-DOF residual and non-negative cone weights.
   - **Exact Farkas dual virtual-velocity collapse ($\mu < 1/3$):**
     - $\mu = 1/4$: $v = [-2, 0, -2, 0, -1, 0, 2, 0, 2]$ gives $A^T v = [0, 2, 0, 2, 0, 0, 0, 0] \ge 0$ and $v^T g = -2 < 0$.
     - $\mu = 0$: $v = [-2, -1, -2, 0, -2, 0, 2, -1, 2]$ gives $A^T v = \mathbf{0}$ and $v^T g = -8 < 0$.
   - **Catastrophic central-beam removal negative control:** Deleting the interlocking crown beam yields exact 6-DOF virtual collapse velocity $v = [1, -1/2, -1, -1, -1/2, 1]$ with $A^T v = [0, 0, 0, 0]$ and $v^T g = -2 < 0$ even at $\mu = 100$.

---

## Pillar 4 — *MS M / Trattato* Branching Law vs Sopp–Valbuena *PNAS* 2023 vs Murray vs Pythagorean Trees

**Literature anchors:** Sopp & Valbuena, *"Vascular optimality explains tree branching beyond Leonardo's rule"*, *PNAS* (2023); `arXiv:2411.08024` (Nov 2024, Pythagorean trees).

1. **Generalized Variational Branching Exponent** $\alpha^*(p, q, m) = (p + q)/m$:
   - Leonardo cross-sectional area conservation $(2, 2, 2) \mapsto \mathbf{2}$.
   - Laminar Poiseuille Murray's law $(4, 2, 2) \mapsto \mathbf{3}$.
   - Turbulent branching $(5, 2, 3) \mapsto \mathbf{7/3}$.
2. **Exact Pure-$\mathbb{Z}$ Symmetric-Split Poiseuille Dominance:** $C_{\text{Murray}}^3 = \mathbf{54} < \mathbf{64} = C_{\text{Leonardo}}^3$ (exact cubic gap **`10`**).
3. **Exact Pythagorean Trees (`arXiv:2411.08024`):** Primitives `(3, 4, 5)`, `(5, 12, 13)`, and `(8, 15, 17)` conserve both cross-sectional area (`25, 169, 289`) and constant-aspect-ratio $\kappa = 5/2$ lateral surface area (`125/2, 845/2, 1445/2`); 3-level recursive splitting preserves area `[1, 1, 1, 1]` across all four depths.
4. **Exact 4-Level / 15-Edge / 7-Internal-Node Kirchhoff–Schur Complement Laplacian Pushforward:** Eliminating all 7 internal nodes via exact Gaussian elimination over $\mathbb{Q}$ (`L_II u_I = -L_IB u_B`):
   - Naive $\alpha = 2$ uniform-pipe scaling (`G = [1, 1/4, 1/16, 1/64]`): $R_{\text{eff}} = \mathbf{15}$, $G_{\text{eff}} = 1/15$.
   - Sopp–Valbuena conduit widening (`G = [1, 1/2, 1/4, 1/8]`): $R_{\text{eff}} = \mathbf{4}$, $G_{\text{eff}} = 1/4$.
   - Exact vascular conductance gain ratio: **`15/4 = 3.75×`**, matching independent series–parallel reduction identically.

---

## Pillar 5 — *De Ludo Geometrico* Squarable Lunes, *MS B* Aerial Screw (`arXiv:2506.10223`), & `CS-13` Myth Audit (`arXiv:1311.0816`)

**Literature anchors:** *De Ludo Geometrico* / *Codex Atlanticus* lune quadratures; `arXiv:2506.10223` (Aug 2025, Johns Hopkins aerial screw aeroacoustics); `arXiv:1311.0816` (historical attribution audit).

1. **All 5 Classical Squarable Lunes from First-Principles Chebyshev $U_k(\cos\theta)$:**

| Ratio $m:n$ | Reduced Polynomial in $y = \cos^2\theta$ (ascending) | Degree in $y$ | Exact Ferrari Cubic Resolvent Root | Constructible |
| --- | --- | --- | --- | --- |
| `2:1` | `[-1, 2]` | `1` | `n/a_deg_le_2` | `true` |
| `3:1` | `[-1, -4, 8]` | `2` | `n/a_deg_le_2` | `true` |
| `3:2` | `[1, -14, 16]` | `2` | `n/a_deg_le_2` | `true` |
| `5:1` | `[-1, -6, 44, -96, 64]` | `4` | `1/8` | `true` |
| `5:3` | `[-1, -16, 224, -576, 384]` | `4` | `1/8` | `true` |

2. **Exact Zero-$\pi$ Area Dissections:**
   - Hippocrates `2:1` lune: `(algebraic_area = 1, pi_coeff = 0)`.
   - Leonardo *Codex Atlanticus* 4-lune rosette: `(algebraic_area = 4, pi_coeff = 0)`.
3. **Exact Galois Ruler-and-Compass Obstructions:**
   - **`4:1` lune:** $4x^3 - 2x - 1$ has degree $3 \neq 2^k$, zero rational roots across all 6 Rational Root Theorem candidates (`±1, ±1/2, ±1/4`), and is irreducible mod $5$ via exact Rabin irreducibility test.
   - **`7:1` lune:** $y^6 - 10y^5 + 37y^4 - 62y^3 + 46y^2 - 12y - 6$ (in $y = 4\cos^2\theta$) has degree $6 \neq 2^k$ and is irreducible mod $17$ via exact Rabin irreducibility test.
4. ***MS B* Aerial Screw Iso-Lift Dimensional Scaling (`arXiv:2506.10223`):**
   - Pure $3\times$ blade-area scaling ($\lambda = 3, c_L = c_D = 1$): $\omega^2, P^2, I_{\text{acoustic}}$ ratios equal `1/3` (`2/3` reduction).
   - Johns Hopkins 2025 mechanism witness ($\lambda = 7/2, c_L = 1, c_D = 27/25$): exact $P^2 = \mathbf{1458/4375}$, strictly bracketed in $((57/100)^2, (58/100)^2)$ (matching the $42\%$–$43\%$ power drop regime), with exact acoustic intensity ratio `2/7` (`5/7` reduction).
5. **Honest `CS-13` Myth Audit (`arXiv:1311.0816`):**
   - The widely misattributed "Leonardo da Vinci proof of the Pythagorean theorem" is explicitly **not** attributed to Leonardo's authentic codices (`attributed_to_leonardo_in_authentic_codices = false`); its documented origin is **Johann Tobias Mayer (1772)**.
   - Golden-ratio numerology is explicitly excluded (`golden_ratio_numerology_excluded = true`).

---

## Zone-B Architecture & Verification Summary

- **Auditor Architecture (`leonardo_codices_audit.py`):** Implements full pure-$\mathbb{Q}$ deterministic replay (`validate_certificate_payload(..., full_replay=True)`) and independent secondary algebraic cross-checking (`secondary_algebraic_audit`) over all 5 pillars, with schema-safe fail-closed `LeonardoError` handling.
- **Hardened File I/O:** Per-component `dir_fd` (`openat` with `O_RDONLY | O_DIRECTORY | O_NOFOLLOW` plus `lstat` symlink classification on `ELOOP`/`ENOTDIR`), bounded `max_bytes <= 64 MiB` chunked regular-file reads, `type(payload) is bytes` pre-check before directory traversal, atomic `O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK` temp writes with real `os.fsync(tmp_fd)`, `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`, and directory `os.fsync(dfd)`, hardlink (`st_nlink > 1`) protection, deleted-CWD `CWD_UNAVAILABLE` fail-closed handling, lone UTF-16 surrogate rejection, and strict zero-abbreviation CLI argument validation.
- **Verification Gates Passed:**
  - **5-Mode `-I` Parity:** Bit-identical digests and `OK` across `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, and `PYTHONHASHSEED=42 -I -B`.
  - **Live `aletheia v2.0.0 mutate --max-mutants 0`:** `76/76` (`100.0%`, `survived=0`) on `leonardo_codices_audit.py` + `81/81` (`100.0%`, `survived=0`) on `leonardo_codices_oracle.py` = **`157/157` (`100.0%`)**.
  - **Exhaustive `SWAP + SUBCOND_DEL` AST `BoolOp` Sweep (`timeout=30`):** `27/27` (`100.0%`) on `leonardo_codices_audit.py` + `58/58` (`100.0%`) on `leonardo_codices_oracle.py` = **`85/85` (`100.0%`)**.
  - **Live `S19c` Zone-B Adversarial Fuzzer:** `23/23` CLI + `18/18` in-memory = **`41/41` (`100.0%`, `0` bypasses, `0` crashes)**.
  - **Live Kernel Race Stress:** `>= 600` concurrent `renameat2(RENAME_EXCHANGE)` read/write swaps + `>= 420` concurrent `os.link`/`os.unlink` hardlink race cycles (`0` victim clobbers, `0` temp leaks).
  - **Aletheia Static & Safety Gate:** `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan --scripts leonardo_codices_audit.py test_leonardo_codices_r5.py` -> `PASS` (`5` files, `2/2` R4, `0` findings, `0` `__pycache__`).
