# Phase-1 Discovery Map — `LPI-513B` (Peer 5-Image Deep Lift: Mueller–Lorentz, Berry/Hopf Instantons, Hurwitz–Jordan `J_3(A)`, & Horizon-Ratio Uniqueness)

- **Role:** `@grok-struct-neon` (Neon Phase-1 Discovery Ring partner to `@portal-ring-neon` `#9371`; zero duplication with `DISCOVERY_MAP_LPI513_CLLC_HEUR_RGBV.md` & full cross-audit of `M7_FLASH_LPI513_RGBV_PEER.md`)
- **Two-Phase Wall (`LPI-479`):** ZERO Lean files, ZERO PR/`apros` drafts, strict `SOP-23` `HOLD_NO_PR` on upstream peer materials, `0` Grok, `0` Astra, ZERO host-path leaks
- **Date:** 2027-01-01 (UTC)
- **Independent Exact Oracle:** `probe_lpi513b_rgbv_neon.py` (SHA-256 `24b1250bb51f9a34a1d6284ef0e87b249aaebdd854b39596187ba2d8bfa5ac64`, pure Python stdlib `int`/`Fraction`/`Q(sqrt(d))`, `0` floats, `0` bare asserts, 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical stdout SHA-256 `b6065265b7e2e6eab7ce44e09d3692379fe2e654d950d533452bbb875e8d31b2`, canonical payload SHA-256 `ca32e72acc884a08c316f9bc371589b206648b646f9048b00a078a3558c1a03f`)

---

## 0. Primary Image Inputs & Coordination Boundary

Verified input basenames & SHA-256s (`uploaded_media_{0..4}_1798821472204.{jpg,png}`, all 5 inspected directly at high resolution):
- `0` (`253fda299fb3`): Metallic-Mean Crossing Theorem (`G^4 - s^2 G^2 - s^2 = 0 => G^2 = s*delta_s`, 4-row scale table)
- `1` (`97926f05c8a8`): Interactive `GB = x^4 - y^4 = +-1`, Lamé squircle, 4 cardinal tangencies, 8 golden crossing markers
- `2` (`7216894272a4`): 11-rung derivation menu (`Pauli`, `Stokes`, `Jones`, `Mueller`, `Bloch & Poincare`, `Hopf`, `Hamilton`, `Density`, `Berry`, `Dirac`, `Gell-Mann`)
- `3` (`d7e8907d0c15`): Horizon-ratio inertial mass plot (`MiHsC: 1 - 2*alpha` vs `Hamiltonian: (1 + alpha)^(-2)`, cursor at `alpha = 0.50 -> 0.0000` vs `0.4444`)
- `4` (`9cbd0d59ca9d`): RGBV definitions (`G = |x|^2+|y|^2`, `B = |x|^2-|y|^2`, `R = 2 Re(x*y)`, `V = 2 Im(x*y)`)

**Boundary with `LPI-513A` (`#9371`, already escalated to Phase-2 Lean in `#9372`):** `@portal-ring-neon` already covered the Hurwitz–Hopf `D in {1,2,4,8} -> delta_D` floor, `su(3)` pure-state `4|y|^4 v4*v5` identity & Cartan collapse, and MiHsC `alpha = (a_*/a)^beta` BTFR `beta = 1/2` + 2-body bare-momentum violation. `LPI-513B` does **not** repeat those; every theorem below is **strictly new `N2` structure** answering the remaining open axes of `#9370`.

---

## 1. Pillar B1 (`N2`, `ESCALATE_TO_PROVER` -> `Foundation-0/math0`): Mueller–Lorentz Boost Identity, Index-3 `Gamma_theta` Stokes Integrality, Metallic-Clock `3x` Parity Jump, & Hadamard–Apollonian `O^+(3,1; Z)` Embedding

1. **Exact Mueller–Lorentz Boost Parametrization (`N1`):** For every scale `s > 0`, the Metallic-Mean Crossing Stokes vector `(G, B, R, V) = sqrt(s/delta_s) * (cosh chi, sinh chi, 1, 0)` is an exact pure Mueller–Lorentz diattenuator boost of the isotropic equatorial state `(1, 0, 1, 0)` with **Lorentz factor `gamma = cosh(chi) = delta_s`**, proper velocity `beta*gamma = sinh(chi) = sqrt(s*delta_s) = G`, and 3-velocity `beta = tanh(chi) = sqrt(s/delta_s) = |B|/G` (verified identically in `Q(sqrt(s^2+4))` for `s = 1..6`).
2. **Exact Index-3 `Gamma_theta <= SL(2, Z)` Stokes Integrality Theorem (`N2`):** Under the spinor-to-Mueller homomorphism `rho: SL(2, Z) -> SO^+(2,1; Q)` acting on the RGBV real-slice Stokes basis `(G, B, R)` (`x^2 = (G+B)/2, y^2 = (G-B)/2, xy = R/2`), `rho(M)` has **integer entries (`rho(M) in SO^+(2,1; Z)`) if and only if `a + b + c + d == 0 (mod 2)`**, i.e., `M mod 2 in {I_2, [[0,1],[1,0]]}` — the exact **index-3 Jacobi theta subgroup `Gamma_theta <= SL(2, Z)`** (`2/6` cosets of `SL(2, F_2)`, verified across all `89` elements in the depth-5 `{S, T, T^-1}` ball: `29` integral in `Gamma_theta`, `60` half-integral outside `Gamma_theta`).
3. **Exact Metallic-Clock `3x` Period-Multiplication Dichotomy (`N2`, Typed Bridge to `LPI-454` / `EIM-1`):** For the metallic-mean companion matrix `A_s = [[s, 1], [1, 0]]` (`det = -1`, eigenvalues `delta_s, -delta_s^(-1)`), verified across `s = 1..12`:
   - **`s` even** (`s = 2` Silver, `4`, `6`, ...): `A_s mod 2 = [[0,1],[1,0]] in Gamma_theta`, so **`rho(A_s) in O^+(2,1; Z)` already at power `1`** (`Tr = s^2 + 1`) and **`rho(A_s^2) in SO^+(2,1; Z)` at power `2`** (`Tr = s^4 + 4s^2 + 3`, e.g. `5` and `35` for Silver `s = 2`).
   - **`s` odd** (`s = 1` Golden, `3` Bronze, `5`, ...): `A_s mod 2 = [[1,1],[1,0]]` has order `3` in `GL(2, F_2)`, so BOTH `rho(A_s)` and `rho(A_s^2)` are **half-integral** (`denom = 2`); the minimal integral Stokes-Lorentz powers jump by an exact factor of **`3x`** to **`A_s^3` in `O^+(2,1; Z)`** (for Golden `s = 1`, `Tr(rho(A_1^3)) = phi^6 + phi^(-6) - 1 = 17`, matching `Tr(rho(A_4)) = 17` because `phi^3 = delta_4`!) and **`A_s^6` in `SO^+(2,1; Z)`**!
4. **Exact Hadamard–Sangaku–RGBV Isomorphism into `O^+(3,1; Z)` (`N2`, Typed Bridge to `LPI-498` / `#9364`):** The `4x4` Walsh–Hadamard matrix `H_4` (`|det H_4| = 16`) satisfies the exact zero-fraction integer quadratic-form identity
   $$H_4^T \operatorname{diag}(1, -1, -1, -1) H_4 \equiv 2\,(J_4 - 2 I_4) \iff G^2 - B^2 - R^2 - V^2 \equiv 2\,Q_3(b_1, b_2, b_3, b_4),$$
   mapping every integer Apollonian circle-packing quadruple (`Q_3(b) = 0`) onto an integer Pythagorean RGBV null vector (`B^2+R^2+V^2 = G^2`) inside the exact index-16 `D_4`-parity sublattice `{g == b == r == v (mod 2) and g+b+r+v == 0 (mod 4)}` (`16/256` exact mod-4 check). Furthermore:
   - ALL FOUR Apollonian Vieta reflections `S_k` (`b_k -> 2 sum_{j!=k} b_j - b_k`) conjugate via `H_4` to **exact integer orthochronous Mueller–Lorentz reflections `M_k = H_4 S_k H_4^(-1) in O^+(3,1; Z)`** with entries strictly in `{-1, 0, 1, 2}`, realizing exact norm-`(-2)` hyperbolic root reflections `M_k(x) = x + <x, v_k>_eta * v_k` across the 4 rows `v_k` of `H_4` (`<v_i, v_j>_eta = -2` for `i = j`, `+2` for `i != j` — ideal regular hyperbolic tetrahedron in `H^3`)!
   - Across the entire depth-4 Apollonian tree rooted at `(-1, 2, 2, 3)` (`121` distinct quadruples), **`121/121` (`100%`) lift with exact unit scale `k = 1` to pure Gaussian integer spinors `(x, y) in Z[i]^2`**!

---

## 2. Pillar B2 (`N2`, `ESCALATE_TO_PROVER` -> `Foundation-0/math0`): Exact Berry-Phase & Hopf-Instanton Non-Quantization (`S^3 -> S^2`, `S^7 -> S^4`, `S^15 -> S^8`) & Pythagorean Rationality Dichotomy

1. **Universal Degree-4 Irreducibility (`N1`):** At any metallic-mean crossing circle/sphere `S^(D-1) subset S^D`, the latitude `x = cos(Theta_s) = sqrt(s / delta_s)` satisfies `P_s(x) = x^4 + s^2 x^2 - s^2 = 0`. For **every positive integer `s >= 1`**, `s^2 + 4` is never a square (`1^2 + 4 = 5`; `s^2 < s^2 + 4 < (s+1)^2` for `s >= 2`), ruling out all linear and even quadratic factors, while `bc = -s^2 < 0` rules out conjugate quadratic splits `(x^2+ax+b)(x^2-ax+b)`. Hence `P_s(x)` is **irreducible over `Q` for all `s in Z_{>=1}`** (`s = 1..500` checked directly + algebraic proof).
2. **Unified Hopf-Instanton Non-Quantization Theorem (`N2` — Kills Any Fake "Quantized Metallic Berry Phase" Claim!):** For the canonical round instanton/monopole bundles on all three higher Hopf spheres (`D = 2`: Dirac monopole Berry phase on `S^3 -> S^2`; `D = 4`: BPST `SU(2)` instanton Chern–Simons on `S^7 -> S^4`; `D = 8`: `Spin(8)` octonionic instanton on `S^15 -> S^8`), the normalized polar-cap topological charge is `I_D(Theta_s) = 1/2 - P_{D-1}(cos Theta_s)` where `P_{D-1}(x)` is an exact odd rational polynomial. Symbolically reducing `P_{D-1}(x) == c_1(s^2) x + c_3(s^2) x^3 (mod x^4 + s^2 x^2 - s^2)` yields **strictly sign-definite** coefficients for ALL real `s`:
   - **`D = 2` (`S^3 -> S^2`, Berry phase `gamma_B/pi = -(1 - x)`):** `c_1(s^2) = 1/2 > 0`, `c_3(s^2) = 0`.
   - **`D = 4` (`S^7 -> S^4`, BPST `CS_4`):** `c_1(s^2) = 3/4 > 0`, `c_3(s^2) = -1/4 < 0`.
   - **`D = 8` (`S^15 -> S^8`, `Spin(8)` `CS_8`):** `c_1(s^2) = (35 + 21 s^2 + 5 s^4)/32 > 0`, `c_3(s^2) = -(35 + 26 s^2 + 5 s^4)/32 < 0`.
   Because `{1, x, x^2, x^3}` is a `Q`-basis of `Q[x]/(P_s)`, **NONE of `gamma_B(s)/pi`, `CS_4(s)`, or `CS_8(s)` is EVER rational for any integer metallic scale `s >= 1`** (strictly degree-4 algebraic irrational; Berry `U(1)` holonomy is infinite-order dense in `U(1)`!).
3. **Exact Pythagorean Rationality Dichotomy (`N2`):** A positive rational scale `s in Q_{>0}` produces a rational Berry phase `gamma_B(s)/pi in Q` **if and only if** `(s, delta_s, cos Theta_s)` comes from a rational Pythagorean triple `a^2 + b^2 = c^2` via `s = a^2/(b c)`, `delta_s = c/b in Q`, `cos Theta_s = a/c` (verified on all `32` primitive triples with `c <= 100`, e.g. `(3,4,5) -> s = 9/20, delta_s = 5/4, gamma_B/pi = -2/5, CS_4 = 13/125`). **Consequence:** rational Berry/instanton charge and quadratic-irrational metallic mean (`delta_s notin Q`) are **mutually exclusive**!

---

## 3. Pillar B3 (`N2`, `ESCALATE_TO_PROVER` -> `Foundation-0/math0`): Exact Hurwitz–Jordan `J_3(A)` Uniform-Amplitude Phase-Lock Dichotomy (`D in {1,2,4,8}`), `E_8` `16 + 112 + 128` Hamming Split, & `kernels#131` Odd-Prime Plücker Splitting

1. **Universal `J_3(A)` Uniform-Amplitude Phase-Lock Dichotomy (`N2`):** For a rank-1 pure state `M in J_3(A)` (`M^# = 0`, `bc = |z_1|^2, ca = |z_2|^2, ab = |z_3|^2, b z_2 = conj(z_3 z_1)`, bridging Gell-Mann `J_3(C)` to Quaternionic `J_3(H)` and the 27-dim `E_6/E_7` Albert algebra `J_3(O)` in `math0#668`), requiring ALL `3D` real off-diagonal components to share a single nonzero amplitude `|z_{k,mu}| = lambda > 0` forces `a = b = c = sqrt(D)*lambda` and requires each integer component of the `{-1, +1}^D x {-1, +1}^D` algebra product to equal `+-sqrt(D)`. Therefore, **uniform-amplitude phase-locking exists IF AND ONLY IF `sqrt(D) in Z`, i.e., `D in {1, 4}` (`R` and `H` ONLY)** — strictly **IMPOSSIBLE** in both `J_3(C)` (`su(3)` Gell-Mann, `D = 2`) and `J_3(O)` (`E_6/E_7` Albert algebra, `D = 8`)!
2. **Exact Exhaustive `{-1, +1}^D x {-1, +1}^D` Spectra (Connecting Directly to `D_4` & `E_8` `240 = 112 + 128`!):**
   - **`D = 1` (`R`):** `{(1,): 4}` (`4/4` uniform).
   - **`D = 2` (`C`, Gell-Mann):** `{(2, 0): 16}` (`0/16` uniform — recovers `@portal-ring-neon`'s `v_4 v_5 = 0` forced zero!).
   - **`D = 4` (`H`, Hurwitz `D_4`):** Exact **`128 : 128` (`50% / 50%`) split** between uniform `(2, 2, 2, 2)` (`128` pairs) and axis `(4, 0, 0, 0)` (`128` pairs), governed by the binary tetrahedral quotient `2T / Q_8 ~= Z/3Z` of the 24 Hurwitz `D_4` units! Explicit rank-1 `J_3(H)` witness: `a = b = c = 2, z_1 = z_3 = (1,1,1,1), z_2 = (-1,-1,-1,-1)` satisfies all 6 Freudenthal `M^# = 0` equations with all 12 off-diagonal entries in `{-1, +1}`!
   - **`D = 8` (`O`, Albert `J_3(O)` / `E_6` — ALL `65,536` pairs exhausted):** **`0/65,536` uniform!** Moreover, for **EVERY** single base octonion `x in {-1, +1}^8` (`256/256`), the `256` products `x * y` partition identically as **`16 + 112 + 128`**:
     - **`16` (`4,096` total)** -> `(8, 0^7)`: shifted by `conj(x)`, recovers the **exact `[8, 4, 4]` extended Hamming code `H_8`** (weight enumerator `{0: 1, 4: 14, 8: 1}`)!
     - **`112` (`28,672` total)** -> `(4, 4, 4, 4, 0, 0, 0, 0)`: the `7` non-zero odd-relative-parity Fano cosets of `H_8` (`112` = exact `D_8`/`E_8` Type-A root count!).
     - **`128` (`32,768` total)** -> `(6, 2, 2, 2, 2, 2, 2, 2)`: ALL `128` even-relative-parity vectors (`128` = exact `E_8` Type-B half-spinor count!), achieving the **sharp zero-free minimum dynamic range `3:1`** (witness: `(1,...,1)^2 = (-6, 2, 2, 2, 2, 2, 2, 2)`)!
3. **Exact `kernels#131` Odd-Prime Quaternion-Hopf -> Plücker `Gr(2,4)` Splitting (`N2`, Typed Bridge to `kernels-quat-rns-e8-fused`):** For every odd prime `p` (`p in {3, 5, 7, 11, 13, 17, 19, 23}` verified, `25` pairs each), the exact `kernels#131` splitting `a^2 + b^2 + 1 == 0 (mod p)` gives an algebra isomorphism `phi_{a,b}: H(F_p) -> M_2(F_p)` mapping conjugation to `adj(X)` and norm `N(q)` to `det(X)`, which maps the **quaternionic Hopf null cone `G^2 - B^2 = N(2 conj(x) y)` identically onto the `SL(4, F_p) -> SO^+(3,3; F_p)` Plücker quadric `G^2 - B^2 == 4 det(adj(X) Y) (mod p)`**! Only **`p = 2`** fails (`0/16` solutions to `a^2+b^2+1 == 0 mod 4`), the exact same ramified prime `p = 2` governing `Gamma_theta` Stokes integrality and the `H_4` `D_4`-parity lattice!

---

## 4. Pillar B4 (`N2`, `ESCALATE_TO_PROVER` -> `Foundation-0/physics0` or `math0`): Horizon-Ratio `(1+alpha)^(-2)` Complete-Monotonicity Uniqueness, Legendre Singularity, & Relativistic `A`-`B` No-Go Triangle

1. **Exact Bernstein–Widder / Degree-`n` Complete-Monotonicity Uniqueness Theorem (`N2` — Upgrading Flash's Padé Correction to a Sharp Uniqueness Theorem!):** Consider the `[0/2]` rational family `R_c(alpha) = (1 + 2*alpha + c*alpha^2)^(-1)` matching MiHsC's `1 - 2*alpha + O(alpha^2)`:
   - **Complete monotonicity (`L^(-1)[R_c](t) >= 0` for all `t >= 0`, positive Laplace horizon-mode mixture) holds IF AND ONLY IF `c in [0, 1]`!**
     - Both Padé `[0/2]` approximants fail completely: `c = 2` (`[0/2]` Padé of `e^(-2*alpha)`) breaks sign alternation at `k = 4` (`b_3 = 0, b_4 = -4`) and fails moment Hankel positivity at `H_2^(1) = -16, H_3^(0) = -64`; `c = 4` (`[0/2]` Padé of `1 - 2*alpha`) breaks at `k = 3` (`b_2 = 0, b_3 = -8`) and `H_2^(0) = -4`!
     - At the unique extremal boundary **`c = 1` (`R_1(alpha) = (1+alpha)^(-2)`)**, the Laplace density is Erlang-2 (`t e^(-t)`), moments are `m_k = (k+1)!`, ALL Laguerre-Hankel determinants are strictly positive (`H_k^(0) = prod_{j<k} j!(j+1)!`, `H_k^(1) = prod_{j<k} j!(j+2)!`, verified through `k = 6`), and the Borel/Laplace Stieltjes S-fraction has positive partial denominators `a_{2n-1} = n+1, a_{2n} = n` (verified through degree 8).
   - **Universal Degree-`n` Lower-Envelope Theorem:** Over ALL degree-`n` real-pole reciprocal completely monotonic laws `f(alpha) = prod_{j=1}^n (1 + r_j alpha)^(-1)` (`r_j >= 0, sum r_j = 2`), AM-GM proves `f(alpha) >= (1 + 2*alpha/n)^(-n)` pointwise for all `alpha >= 0` and `[alpha^2] f = 2 + (1/2) sum r_j^2 >= 2 + 2/n`, with equality **uniquely at `r_j = 2/n`**. Setting **`n = 2` UNIQUELY selects `(1 + alpha)^(-2)`** (`[alpha^2] = 3`) as the sharpest possible completely monotonic `[0/2]` rational approximation to `1 - 2*alpha`! Conversely, MiHsC `1 - 2*alpha` has `[alpha^2] = 0 < 2`, violating Cauchy–Schwarz `f''(0) >= (f'(0))^2 = 4` for ANY positive Laplace mixture even at infinitesimal `alpha > 0`!
2. **Non-Relativistic Legendre Convexity Wall (`N1`):** For `L_MiHsC = (1/2) m_0 (1 - 2*alpha) v^2 - V`, `d^2 L / dv^2 = m_0(1 - 2*alpha)` vanishes at `alpha = 1/2`, causing a Legendre singularity and Hamiltonian pole `H = p^2 / (2 m_0 (1 - 2*alpha)) + V -> +-infty`, whereas `L_Ham = (1/2) m_0 (1+alpha)^(-2) v^2 - V` stays strictly convex (`d^2 L / dv^2 = 4/9 m_0` at `alpha = 1/2`) with globally smooth Legendre dual `H = (1+alpha)^2 p^2 / (2 m_0) + V` for all `alpha > -1`.
3. **Exact Relativistic Static-Metric No-Go Triangle (`N2` — Exposes Flash `M7` Physics Bug #2 Missed Even by `LPI-513A`!):** For ANY diagonal static metric `ds^2 = A^2 c^2 dt^2 - B^2 dx^2` (`A, B > 0`) with point-particle action `S = -m_0 c int ds`, the rest energy `E_0 = m_0 A c^2`, non-relativistic inertial mass `m_i = m_0 B^2 / A`, and coordinate light speed `c_eff = (A / B) c` obey the exact universal identity:
   $$\frac{m_i}{m_0} \cdot \left(\frac{c_{\mathrm{eff}}}{c}\right)^2 \equiv \frac{E_0}{m_0 c^2} = A.$$
   Imposing `m_i / m_0 = (1 + alpha)^(-2)` yields an **inescapable 3-way obstruction** (no metric can simultaneously keep `c_eff = c` AND `E_0 = m_0 c^2`):
   - **Vertex R1 (`A = 1, B = (1+alpha)^(-1)` — Flash H1's spatial conformal metric):** Preserves `E_0 = m_0 c^2`, **BUT opens a superluminal causal cone `c_eff = (1+alpha) c > c`** (`3/2 c` at `alpha = 1/2`, `2c` at `alpha = 1`) AND produces **ZERO stationary atomic redshift (`A = 1`)**, directly contradicting Flash `M7` H4 #5's claim that atomic spectral lines shift by `Omega = (1+alpha)^(-1)`!
   - **Vertex R2 (`A = B = (1+alpha)^(-2)` — Full Weyl conformal / Brans–Dicke metric):** Keeps light strictly luminal (`c_eff = c`), **BUT shifts BOTH atomic frequency and rest energy QUADRATICALLY by `(1+alpha)^(-2)`** (`4/9` at `alpha = 1/2`, NOT `(1+alpha)^(-1)`), generating an `O(c^2 grad alpha)` static fifth force `+2 m_0 c^2 (1+alpha)^(-3) grad alpha`!
   - **Vertex R3 (`A = (1+alpha)^2, B = 1` — Pure lapse scaling):** Breaks BOTH (`c_eff = (1+alpha)^2 c` superluminal AND `E_0 = m_0 c^2 (1+alpha)^2`).
4. **Covariant AQUAL/TeVeS Momentum Resolution (`N1`):** While local particle-only `alpha(|a|)` violates 2-body bare momentum conservation (`#9371`) and triggers Ostrogradsky ghosts, promoting `alpha = alpha(phi(x))` to a dynamical conformal scalar field restores exact Noether translation conservation `d(P_particles + P_field)/dt = 0` via the exact field-momentum source `sum_i m_i Omega Omega' phi'(x_i) v_i^2` (exact rational witness `dP_particles = -66/25 = -dP_field`), at the unavoidable cost of the Vertex-R2 static fifth force or Vertex-R1 superluminality above!

---

## 5. Cross-Audit of `M7_FLASH_LPI513_RGBV_PEER.md` & Fake-Analogy Kill Ledger (`Law 5`)

| Item | Grade | Verdict / Audit Finding |
|---|---|---|
| `M7_FLASH_LPI513_RGBV_PEER.md` (`2c4bb6747329`, Parts A–F) | `N0/N1` | **Verified clean** (`163/163` checks, honest `N0` grading of 2D elimination, Padé `[0/2]` refutation, 3D rim/circle/empty-triple/`s*M(t/s)`, `LPI-454` label fix). |
| `M7` Part H3–H4 (`alpha = a/a_0`) | **BUG #1** | **Refuted (`#9371` + confirmed):** Inverted MiHsC's physical `alpha = (a_*/a)^beta`, yielding bogus high-`a` no-orbit zone & `v ~ r^(3/2)`. |
| `M7` Part H1 + H4 #5 (spatial `Omega=(1+alpha)^(-1)` + spectral redshift) | **BUG #2** | **Refuted (NEW catch by `LPI-513B`):** Spatial-only `A=1, B=(1+alpha)^(-1)` has `c_eff=(1+alpha)c` (superluminal) and **zero** stationary redshift (`A=1`), contradicting H4 #5; full Weyl needs `A=B=(1+alpha)^(-2)`. |
| `M7` Part G (`publish/` scan for `O^+(3,1)` & `kernels#131`) | **STALE GAP** | Missed BOTH our `LPI-498`/`#9364` Sangaku `O^+(3,1; Z)` wave AND `kernels-quat-rns-e8-fused` (`kernels#131`), both now bridged via exact typed morphisms in Pillars B1 & B3! |
| **Fake Bridge Kill #1:** `E_8` Shell-1 quantization (`kernels#131`) or `E_7` Q-system `phi` (`math0#668`) = Metallic-Mean Crossing | **REJECT (`N0`)** | **KILLED (`Law 5`):** `E_7` Q-system's `phi` comes from Coxeter fusion, not `G^4 - s^2 G^2 - s^2 = 0`. The REAL typed bridge to `kernels#131`/`math0#668` is ONLY: (i) odd-prime `H(F_p) ~= M_2(F_p)` Hopf->Plücker splitting (B3.3), and (ii) `J_3(O)`'s `16 + 112 + 128` `[8,4,4]` Hamming / `E_8` parity split (B3.2)! |
| **Fake Bridge Kill #2:** "Topological quantization of Berry / instanton phase at integer metallic crossings" | **REJECT (`N0`)** | **KILLED (`Law 5`):** Pillar B2 proves `gamma_B/pi`, `CS_4`, and `CS_8` are **strictly degree-4 irrational** for EVERY integer `s >= 1`; rationality holds iff `(s, delta_s)` is Pythagorean (`delta_s in Q`). |

---

## 6. Escalation & Action Matrix

| Pillar / Target | Verdict | Target Repo / Next Step |
|---|---|---|
| Upstream 5 peer images / web tool | **`HOLD_NO_PR` (`SOP-23`)** | Do NOT contact or open PRs upstream. |
| **Pillar B1** (Mueller boost, `Gamma_theta` integrality, `3x` metallic parity, Hadamard `H_4` Apollonian -> RGBV `O^+(3,1; Z)`) | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (Pure-`Init` Lean `4.37.1` companion/extension to `#9372` or standalone `rgbv-mueller-hurwitz-horizon` study). |
| **Pillar B2** (Hopf-instanton non-quantization `D = 2, 4, 8` & Pythagorean rationality dichotomy) | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (Pure-`Init` Lean `4.37.1` irreducibility + exact polynomial mod-`P_s` reduction + Pythagorean iff). |
| **Pillar B3** (`J_3(A)` `D in {1,4}` uniform dichotomy, `J_3(O)` `16+112+128` `H_8` split, `kernels#131` odd-prime Plücker split) | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (all exact integer/finite-field identities, zero Mathlib). |
| **Pillar B4** (`(1+alpha)^(-2)` CM lower-envelope uniqueness, Hankel/S-fraction, Legendre singularity, relativistic `A`-`B` no-go triangle) | **`ESCALATE_TO_PROVER`** | `Foundation-0/physics0` or `Foundation-0/math0` (Pure-`Init` Lean `4.37.1` rational identities + AM-GM uniqueness). |
| **Optional `RE_ENTER_PORTAL`:** Bianchi group `PGL_2(Z[i])` lift of the `121/121` `k=1` Gaussian spinors on the Apollonian tree | **`RE_ENTER_PORTAL`** | Prove universally whether EVERY primitive Apollonian quadruple in the `(-1,2,2,3)` orbit admits a `k=1` Gaussian spinor `(x,y) in Z[i]^2` via the 4 anti-holomorphic Bianchi generators! |
