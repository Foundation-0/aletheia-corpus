# Direction 5 Round 1: PSD & Unit-Diagonal Correlation Matrix Completion Frontier (`HallGrassmannian #28` Upgrade & SciBoard APSIDAL Bridge)

**Oracle & R4 Receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/verify_psd_corr_completion.py` (stdlib exact `fractions.Fraction`, `0` bare `assert`s, `0` float literals/calls) passes **`46/46` checks**, **`7/7` planted faults caught**, 3-mode R4 (`python3`, `python3 -O`, `python3 -I`) bit-identical stdout SHA-256 `38a4ae51fc3fc884fd87bdac864edf09912b416c1d3f61dabaded1d46e33a233`.

---

## 1. Law-4 Prior-Art Honesty Audit (`N0` vs. `N1` / `N2`)

| Item | Classification | Exact Attribution & Boundary |
| :--- | :--- | :--- |
| Chordal PSD completion (`G` chordal iff clique PSDness suffices) | **`N0`** | Grone, Johnson, Sa, Wolkowicz (1984); co-bipartite chordal = chain/Ferrers graph (`Golumbic 1980`). |
| Elliptope cycle inequalities in `arccos(x_e)` (`sum_F arccos - sum_{C\F} arccos <= (|F|-1) pi`) | **`N0`** | Barrett-Johnson-Loewy (1996); Laurent (1997, 2001); Deza-Laurent (`C_4` / `C_n` cut-elliptope geometry). |
| Block Schur-complement contraction equivalence (`[[R_AA, X], [X^T, R_BB]] >= 0 <=> ||R_AA^{-1/2} X R_BB^{-1/2}||_{op} <= 1`) | **`N0`** | Classical Schur complement; Parrott (1978); Davis-Kahan-Weinberger (1982); Bakonyi-Woerdeman (2011). |
| Compact-elliptope SDP strong separation (`pi_E(E_n)` closed => exact dual `Z >= 0, supp(Z) subset E, <Z, M> < 0`) | **`N0`** | Standard finite-dimensional convex separation + compactness of `E_n = {X >= 0, diag(X) = 1}`. |
| **`PCC-1` Pure-`Q` Polynomial `C_4` IFF (`Phi_4 >= 0 or Delta_4 >= 0`) + Closed-Form Rank-2 Rational SOS Witness & Exact `-2(I_2^- - I_1^+)` Gap** | **`N1`** | Eliminates `arccos` and `sqrt` completely; constructive conditional-independence `LDL^T` + explicit 2-vector rational dual certificate ready for Zero-Mathlib Lean 4. |
| **`PCC-2` Universal `C_5` Chebyshev Triangulated SOS Identity (`<Z, M> = -4r(r+1)(4r^2-2r-1)`) & `K_{2,m}` Helly-`C_4` Sufficiency** | **`N1`** | Exact rank-3 fan-triangulated chord-cancelling SOS certificate refuting `C_5(5/6)` while all five `4 x 4` submatrices are PD-completable; Pythagorean rank-3 Gram completion at `r = 4/5` (`s = 3/13`). |
| **`PCC-3` / `PCC-4` Zero-Sqrt Cross-LD Spectral Wall (`<U V^T, M_Omega>^2 <= tr(U^T R_AA U) tr(V^T R_BB V)`) & Exact Ferrers Census** | **`N1`** | Upgrades `#28` (`HallGrassmannian`) from whitened nuclear-norm tables to unwhitened LD correlation blocks with zero square roots (`512/512` `3 x 3` census: `230` chordal vs `282` non-chordal). |
| **`PCC-5` Twin `6 x 6` Cross-LD Obstructions on `K_{3,3} \ M`: Symmetric Zero-Gap Family & Skew-Curl `5 x 5`-Local vs `6 x 6`-Global Wall + Heterogeneous AR(1) Bracket** | **`N2` candidate** | (i) Symmetric equicorrelated exact open gap `(1-rho)(1+2rho)/18 > 0` with zero-duality-gap shrinkage `s^*=(2+rho)/(3r)` & Frobenius defect `6(r-(2+rho)/3)^2`; (ii) **Skew-curl `r=3/5` (`rho=0`) and `r=9/20` (`rho=1/4`) where ALL `6/6` `5 x 5` principal submatrices are strictly PD-completable yet `6 x 6` is globally refuted by a rank-2 pure-`Q` SOS witness**; (iii) Heterogeneous Toeplitz AR(1) non-uniform per-locus sensitivities (`19/20` vs `11/10`) pinning `r^* in (7/25, 29/100)`. |
| **`PCC-6` Mandatory Negative Unobserved Correlation (Sharp `n=3` vs `n=4` Golden-Ratio Phase Transition `r_c = (sqrt(5)-1)/2`)** | **`N1`/`N2` candidate** | Correlation analogue of `#28` `MandatoryNegativity`: impossible at `n=3` (`x=ab >= 0`), turns on sharply at `n=4` (`(r-eps)^2 > 1-r`), verified even when ALL 5 observed entries are strictly positive (`2/3, 1/24` -> `X_{03} <= -11/64` via `v=(8,-15,15,-8)`). |
| **`PCC-7` Per-Locus Violating-Vector Descent & Exact Minimax Repair Certificates (APSIDAL Bridge)** | **`N1`** | Direct exact-`Q` linear repair law `<Z, R(M + t Z_{AB})> = <Z, R(M)> + 2t ||Z_{AB}||_F^2`, Frobenius lower bound, Ledoit-Wolf shrinkage bound, and non-uniform Toeplitz repair beating the uniform `0`-diagonal ceiling (`|M_{01}| = 0.2835 > 0.28006`). |

---

## 2. Target A: Exact Pure-`Q` Elliptope & Cycle Obstructions (`PCC-1`, `PCC-2`)

### 2.1 `PCC-1`: Exact Polynomial Characterization of `C_4` Correlation Completion
Let `C_4` have vertices `(0, 1, 2, 3)`, unit diagonal, and observed edge correlations `(X_{01}, X_{12}, X_{23}, X_{30}) = (a, b, c, d) in [-1, 1]^4`, with chords `x = X_{02}` and `y = X_{13}` unobserved. Define the two totally gauge- and permutation-invariant polynomials:
$$\Phi_4(a, b, c, d) := 2 + 2abcd - (a^2 + b^2 + c^2 + d^2), \qquad \Delta_4(a, b, c, d) := 4(1 - a^2)(1 - b^2)(1 - c^2)(1 - d^2) - \Phi_4(a, b, c, d)^2.$$

**Theorem (`PCC-1`, Pure-`Q` `C_4` Elliptope Equivalence & Explicit Primal/Dual Certificates):**
1. **Exact Polynomial Cancellation:** Setting `P = (1 - a^2)(1 - b^2)`, `Q = (1 - c^2)(1 - d^2)`, and `D = ab - cd`, the degree-4 products `a^2 b^2` and `c^2 d^2` cancel identically:
   $$D^2 - P - Q \;=\; -\Phi_4(a, b, c, d).$$
2. **Exact Zero-Transcendental IFF Criterion:** The partial correlation matrix on `C_4` admits a PSD completion `X in E_4` **if and only if**
   $$\Phi_4(a, b, c, d) \ge 0 \quad \lor \quad \Delta_4(a, b, c, d) \ge 0.$$
   *Proof:* By Schur complement along `{0, 2}`, triangles `(0, 1, 2)` and `(0, 3, 2)` are simultaneously PSD iff `[ab - sqrt(P), ab + sqrt(P)] cap [cd - sqrt(Q), cd + sqrt(Q)] != empty`, i.e., `|D| <= sqrt(P) + sqrt(Q)` iff `D^2 - P - Q <= 2 sqrt(P Q)` iff `-\Phi_4 <= 2 sqrt(P Q)`, which holds iff either `\Phi_4 >= 0` or `(\Phi_4 < 0 and \Phi_4^2 <= 4 P Q)`.
3. **Constructive Conditional-Independence Completion:** For any `x in (-1, 1)` making both triangles PSD, setting the exact rational chord
   $$y^*(x) = \frac{ad + bc - (ac + bd)x}{1 - x^2}$$
   annihilates the off-diagonal of the Schur complement `S` of `{0, 2}` (`S = diag(det(X_{012})/(1-x^2), det(X_{032})/(1-x^2)) >= 0`), yielding an explicit rational `4 x 4` PSD completion.
4. **Closed-Form Rank-2 Pure-`Q` SOS Dual Refutation:** Whenever `Phi_4 < 0` and `Delta_4 < 0` (disjoint intervals, WLOG `I_1^+ = ab + sqrt(P) < cd - sqrt(Q) = I_2^-`), choose rational upper bounds `r_1 > sqrt(P)`, `r_2 > sqrt(Q)` with `t_1 = ab + r_1 < cd - r_2 = t_2` (`|t_1|, |t_2| < 1`), and form
   $$v_1 = (a - b t_1,\; -(1 - t_1^2),\; b - a t_1,\; 0)^\top, \qquad v_2 = (d - c t_2,\; 0,\; c - d t_2,\; -(1 - t_2^2))^\top.$$
   Because `(a - b t_1)(b - a t_1) < 0` and `(d - c t_2)(c - d t_2) > 0`, positive rational weights `w_1 = 1/(-v_{1,0} v_{1,2})`, `w_2 = 1/(v_{2,0} v_{2,2})` yield `Z = w_1 v_1 v_1^T + w_2 v_2 v_2^T >= 0` satisfying `Z_{02} = Z_{13} = 0` identically and `<Z, M> < 0` (at the limit `t_1 -> I_1^+, t_2 -> I_2^-`, `<Z, M> = -2(I_2^- - I_1^+)` identically!).
5. **Symmetric Frustrated `C_4` Family `(r, r, r, -r)`:** `Delta_4(r, r, r, -r) = 16 r^4 (1 - 2 r^2)` (infeasible iff `r > 1/sqrt(2)`), whereas even-sign `Phi_4(r, r, r, r) = 2(1 - r^2)^2 >= 0` always. The 1-parameter integer/rational rank-2 dual `Z(q) = v_1 v_1^T + v_2 v_2^T` (`v_1 = (q, -1, q, 0)`, `v_2 = (-q, 0, q, -1)`) yields `<Z(q), M> = 2(1 + 2 q^2 - 4 q r)` and shrinkage ceiling `s^* <= (1 + 2 q^2)/(4 q r)` (at `r = 3/4`: `q = 3/4 -> 17/18`, `q = 7/10 -> 33/35` vs exact `2 sqrt(2)/3`).

*Verified in `verify_psd_corr_completion.py` (`PCC1_*`): `625/625` grid identities & iff checks, `4/4` constructive primals (including exact boundary `(1/2, 1/2, 1/2, -1)` hitting `Phi_4 = Delta_4 = 0`), `4/4` rank-2 rational duals (symmetric `3/4`, near-threshold `71/100`, asymmetric `(9/10, 9/10, 9/10, 1/10)`, mixed `(4/5, 4/5, 3/5, -4/5)`).*

### 2.2 `PCC-2`: Higher Cycle `C_5` Chebyshev Wall & `K_{2,m}` Helly-`C_4` Sufficiency
- **`C_5` Frustrated Cycle `(r, r, r, r, -r)`:** Exact Chebyshev identity `T_4(r) + r = 8r^4 - 8r^2 + r + 1 = (r + 1)(2r - 1)(4r^2 - 2r - 1)` sets the threshold at `r^* = (1 + sqrt(5))/4 = cos(pi/5) ~ 0.8090`.
  - **Below threshold (`r = 4/5`):** Because `(4/5, 3/5)` is a 3-4-5 Pythagorean triple, vertices `0..3` sit at rational unit vectors `(1,0,0), (4/5, 3/5, 0), (7/25, 24/25, 0), (-44/125, 117/125, 0)`, and vertex `4` solves cleanly to `(-4/5, 36/65, 3/13)` (exact rational rank-3 Gram completion!).
  - **Above threshold (`r = 5/6 > cos(pi/5)`):** All five `4 x 4` principal submatrices are paths `P_4` (strictly PD-completable via Markov products `prod e_k`), yet `C_5` is globally refuted by the **universal 3-vector fan-triangulated pure-`Q` SOS identity** (valid for ALL `r > 1/2`):
    $$v_1 = (1, -2r, 1, 0, 0)^\top,\; v_2 = (1, 0, -(4r^2-1), 2r, 0)^\top,\; v_3 = (1, 0, 0, -1, 2r)^\top, \quad (w_1, w_2, w_3) = (4r^2 - 1,\; 1,\; 2r).$$
    All five chords of `C_5` cancel identically (`Z_{02} = Z_{03} = Z_{13} = Z_{14} = Z_{24} = 0`), `Z >= 0` (rank 3), and
    $$\langle Z, M \rangle \;=\; -4 r (r + 1) (4 r^2 - 2 r - 1) \;<\; 0 \quad \text{(at } r = 5/6:\; -55/81 < 0\text{)}!!$$
- **`K_{2, m}` Helly-`C_4` Sufficiency:** Adding the single hub-hub edge `{u, v}` makes `K_{2, m}` chordal (`m` triangles glued on `{u, v}`). By 1D Helly's theorem, `K_{2, m}` is correlation-completable **iff every pair of leaves `(j, k)` satisfies the `C_4` criterion (`Phi_4 >= 0 or Delta_4 >= 0`)**; infeasibility always reduces to one rank-2 `C_4` witness. Verified on `K_{2, 4}` (`6/6` feasible PD completion; `5/6` feasible + `1/6` failing pair `(0, 3)` refuted by rank-2 `<Z, M> = -14327/12800`).

---

## 3. Target B: Zero-Sqrt Cross-LD Spectral Wall & Twin `6 x 6` Obstructions (`PCC-3`, `PCC-4`, `PCC-5`)

### 3.1 `PCC-3`: Exact Bridge from `HallGrassmannian` (`#28`) to APSIDAL Cross-LD Matrices
Given observed intrablock LD correlation matrices `R_{AA} in S_{++}^m`, `R_{BB} in S_{++}^n` (`diag = 1`) and partially observed cross-LD block `M_Omega` (`Omega subset [m] x [n]`), completing
$$R(X_{AB}) = \begin{pmatrix} R_{AA} & X_{AB} \\ X_{AB}^\top & R_{BB} \end{pmatrix} \succeq 0 \quad \text{with } P_\Omega(X_{AB}) = M_\Omega$$
is equivalent by Schur complement to completing `C = R_{AA}^{-1/2} X_{AB} R_{BB}^{-1/2}` to a contraction (`||C||_{op} <= 1`) subject to oblique observations `e_i^T R_{AA}^{1/2} C R_{BB}^{1/2} e_j = M_{ij}` (`(i,j) in Omega`).

**Theorem (`PCC-3`, Zero-Sqrt Congruent Cross-LD Spectral Wall):**
For any rational `U in Q^{m x k}, V in Q^{n x k}` with `supp(U V^T) subset Omega`, define `Z = [U; V][U; V]^T >= 0` (`Z_{AA} = U U^T`, `Z_{BB} = V V^T`, `Z_{AB} = U V^T`). Every PSD completion `R(X_{AB}) >= 0` satisfies:
$$\mathrm{tr}(U^\top R_{AA} U) + \mathrm{tr}(V^\top R_{BB} V) + 2 \langle U V^\top, M_\Omega \rangle \;\ge\; 0,$$
and optimizing scaling `(U, V) -> (t U, t^{-1} V)` (`t > 0`) yields the **Zero-Sqrt Cross-LD Operator Wall**:
$$\langle U V^\top, M_\Omega \rangle^2 \;\le\; \mathrm{tr}(U^\top R_{AA} U) \cdot \mathrm{tr}(V^\top R_{BB} V).$$
- When `k = 1` (`supp(u) subset S, supp(v) subset T`, `S x T subset Omega`), this recovers the exact local rectangular Schur-complement condition `(u^T M_{ST} v)^2 <= (u^T R_{SS} u)(v^T R_{TT} v)`.
- When `k >= 2`, `U V^T = sum_{a=1}^k u_a v_a^T` cancels across masked loci `Omega^c`, certifying global infeasibility even when every local observed rectangle is strictly PD!

### 3.2 `PCC-4`: Chordal Cross-LD Ferrers Dichotomy
Because `G(Omega) = K_A + K_B + Omega` partitions into two cliques, every induced cycle has length `<= 4` (2 vertices in `A`, 2 in `B`). Hence **`G(Omega)` is chordal iff `Omega` avoids induced `2 x 2` matchings `[[1,0],[0,1]]` and `[[0,1],[1,0]]` (i.e., `Omega` is a Ferrers / nested staircase chain graph)**. Exhaustive census over all `512` `3 x 3` cross-LD masks confirms `512/512` exact equivalence: **`230` chordal vs. `282` non-chordal**.

### 3.3 `PCC-5`: Twin `6 x 6` Cross-LD Spectral Obstructions on `Omega = K_{3,3} \ M`
On the minimal non-Ferrers `3 x 3` cross-LD mask missing only the 3 matched pairs `{(0,0), (1,1), (2,2)}` (`6/9` observed):

1. **Family 1: Symmetric Equicorrelated Cross-LD (`R_{AA} = R_{BB} = (1 - rho) I_3 + rho J_3`, `M_{ij} = r` for `i != j`, `rho in (-1/2, 1)`):**
   - Local `3 x 3` maximal cliques are strictly PD iff `r < sqrt((1 + rho)/2)`.
   - Global `6 x 6` completion exists iff `r <= r^* := (2 + rho)/3`, leaving a strictly positive local-to-global gap for **every** non-degenerate intrablock LD `rho in (-1/2, 1)`:
     $$\frac{1 + \rho}{2} - \left(\frac{2 + \rho}{3}\right)^2 \;=\; \frac{(1 - \rho)(1 + 2\rho)}{18} \;>\; 0.$$
   - **Exact Zero-Gap Rank-3 Pure-`Q` SOS Dual Witness:**
     $$Z_{\mathrm{sym}} = \frac{2}{3} v_0 v_0^\top + \frac{1}{2} v_1 v_1^\top + \frac{1}{6} v_2 v_2^\top,$$
     with `v_0 = (1,1,1,-1,-1,-1)^T`, `v_1 = (1,-1,0,1,-1,0)^T`, `v_2 = (1,1,-2,1,1,-2)^T` gives `Z_{AB} = -(J_3 - I_3)` (`diag = 0`), `||Z_{AB}||_F^2 = 6`, and `<Z_sym, R> = 4(2 + rho - 3r) < 0` for all `r > (2 + rho)/3`.
   - **Zero Duality Gap:** Both cross-LD shrinkage `s_{AB}^* = (2 + rho)/(3r)` (achieved by explicit PSD completion `x^* = (4 rho - 1)/3`!) and minimax Frobenius defect `delta^* = 6(r - (2 + rho)/3)^2` match primal and dual with **ZERO gap** (verified across `rho in {-1/4, 0, 1/4, 1/2}`: e.g., `rho = 0, r = 7/10`: `8/8` cliques PD, all `C_4` pass, `<Z, R> = -2/5`, `s_{AB}^* = 20/21`, `delta^* = 1/150`).

2. **Family 2: Skew-Curl `5 x 5`-Local vs. `6 x 6`-Global Obstruction (`M = r K_3`, `K_3 = [[0,1,-1],[-1,0,1],[1,-1,0]]`):**
   - **Stronger Separation:** Every single `3 x 3` maximal clique, every `C_4` subgraph, AND **ALL SIX `5 x 5` PRINCIPAL SUBMATRICES** admit explicit strictly PD completions up to `r < 2(1 - rho)/3` (setting the two remaining diagonal entries to `+-sgn * r/2`, where `sgn = K_3[i_0][i_1]` when deleting a column and `-K_3[i_0][i_1]` when deleting a row, cancelling the cross-term exactly!).
   - Yet global `6 x 6` completion fails for all `r > (1 - rho)/sqrt(3) < 2(1 - rho)/3`, certified by the **exact rank-2 pure-`Q` SOS dual family** (`t > 0`, `u_1 = (3t, -3t, 0, -1, -1, 2)^T`, `u_2 = (t, t, -2t, 1, -1, 0)^T`):
     $$Z_{\mathrm{curl}}(t) = \frac{1}{6 t} u_1 u_1^\top + \frac{1}{2 t} u_2 u_2^\top \succeq 0, \qquad Z_{AB} = -K_3,\qquad \langle Z_{\mathrm{curl}}(t), R \rangle = \left(6 t + \frac{2}{t}\right)(1 - \rho) - 12 r.$$
   - Verified at `(rho = 0, r = 3/5)` (`t = 3/5 -> <Z, R> = -4/15 < 0`, `s_{AB}^* <= 26/27`; `t = 4/7 -> s_{AB}^* <= 485/504`, squared gap `25/254016` from `25/27`) AND correlated `(rho = 1/4, r = 9/20)` (`<Z, R> = -1/5 < 0`, `6/6` `5 x 5` submatrices strictly PD!).

3. **Family 3: Heterogeneous AR(1) / Toeplitz Genomic LD Blocks (`R_{AA} = Toeplitz(1, 1/2, 1/4)`, `R_{BB} = Toeplitz(1, 3/5, 9/25)`):**
   - Using the shifted Toeplitz basis `e_1 = (1, 0, -1)^T`, `f_c = (1 + c, -2 + c, 1 + c)^T` (`c = 1/10`, `t_1 = 11/10`, `t_2 = 7/10`), `Z_{het,c} = (1/(2 t_1)) [t_1 e_1; f_c][t_1 e_1; f_c]^T + (1/(2 t_2)) [t_2 f_c; -e_1][t_2 f_c; -e_1]^T` produces **non-uniform zero-diagonal per-locus sensitivities** `|Z_{01}| = |Z_{12}| = 19/20` vs endpoint `|Z_{02}| = 11/10`, refuting `r = 29/100` (`<Z, R> = -7563/308000 < 0`, `s_{AB}^* <= 354759/357280`, all `8/8` cliques PD) while `r = 7/25` is strictly PD (`0`-diagonal), pinning the exact heterogeneous threshold inside `(7/25, 29/100)`!

---

## 4. Target C: Quantitative Defect Duality, Mandatory Correlation Negativity & APSIDAL Descent (`PCC-6`, `PCC-7`)

### 4.1 Exact Rational Duality for Frobenius Defect, Ledoit-Wolf Shrinkage & Ridge Shift
For any infeasible partial correlation matrix `M` on `E = diag cup Omega_off` and any PSD dual `Z >= 0` with `supp(Z) subset E` and `<Z, M> < 0`:
1. **Minimax Frobenius Defect:** Every `X in E_n` satisfies `0 <= <Z, X> = <Z, M> + <Z_{Omega_off}, X - M>`, hence
   $$\min_{X \in \mathcal{E}_n} \|P_{\Omega_{\mathrm{off}}}(X - M)\|_F^2 \;\ge\; \frac{\big(-\langle Z, M \rangle\big)^2}{\|Z_{\Omega_{\mathrm{off}}}\|_F^2}.$$
   For fixed intrablock `R_{AA}, R_{BB}`, `min ||P_Omega(X_{AB} - M_{AB})||_F^2 >= (-<Z, R(M)>)^2 / (4 ||Z_{AB}||_F^2)`.
2. **Ledoit-Wolf Shrinkage & Minimum Eigenvalue Ridge Shift:** Every feasible `I + s M_{off}` satisfies `s^* <= tr(Z) / (tr(Z) - <Z, M>) < 1`, equivalently minimum ridge shift `lambda^* = (1/s^*) - 1 >= -<Z, M> / tr(Z) > 0`; cross-LD shrinkage satisfies `s_{AB}^* <= (tr(Z_{AA} R_{AA}) + tr(Z_{BB} R_{BB})) / (-2 <Z_{AB}, M_Omega>)`.

### 4.2 `PCC-6`: Mandatory Negative Unobserved Correlation (Sharp `n = 3` vs `n = 4` Golden-Ratio Phase Transition)
- **`n = 3` (`K_3 - e`, impossible):** For all `a, b in [0, 1]`, `X_{02} = a b >= 0` gives `det = (1 - a^2)(1 - b^2) >= 0`, so a nonnegative partial `3 x 3` correlation matrix NEVER forces a negative unobserved entry (`25/25` verified).
- **`n = 4` (`K_4 - e`, sharp minimal dimension & Golden-Ratio threshold):** Let `X_{01} = X_{12} = X_{23} = r`, `X_{02} = X_{13} = eps >= 0`, and `X_{03}` unobserved. Testing the rank-1 vector `v = (1, -a, a, -1)^T` gives `0 <= v^T X v = 2[1 - 2(r - eps)a + (1 - r)a^2 - X_{03}]`. Minimizing at `a^* = (r - eps)/(1 - r)` yields the **exact zero-gap upper bound**:
  $$X_{03} \;\le\; y_{\max}(r, \varepsilon) \;=\; 1 - \frac{(r - \varepsilon)^2}{1 - r} \;<\; 0 \quad \Longleftrightarrow \quad (r - \varepsilon)^2 > 1 - r.$$
  - At `eps = 0`, mandatory negativity turns on at the **exact Golden Ratio `r_c = (sqrt(5) - 1)/2 ~ 0.6180`** (strictly below the clique feasibility ceiling `1/sqrt(2) ~ 0.7071`): `r = 3/5` admits `X_{03} = 0` (PD), whereas `r = 2/3` is PD at `X_{03} = -8/15`, tight at `-1/3`, and the integer vector `v = (1, -2, 2, -1)^T` proves `X_{03} <= -1/3 < 0` for EVERY PSD completion!
  - **Strictly Positive Observed Witness (`eps = 1/24, r = 2/3`):** ALL FIVE observed entries are strictly positive (`2/3, 2/3, 2/3, 1/24, 1/24 > 0`), strictly PD at `X_{03} = -1/3`, yet integer `v = (8, -15, 15, -8)^T` proves the exact tight maximum `X_{03} <= -11/64 < 0` (and `v = (1, -2, 2, -1)^T` proves `X_{03} <= -1/6 < 0`)!
- **`n = 6` Cross-LD (`R_{AA} = R_{BB} = I_3`, `M_{ij} = r` on `K_{3,3} \ M`):** Vector `v_0 = (1,1,1,-1,-1,-1)^T` forces `(x_0 + x_1 + x_2)/3 <= 1 - 2r` (at `r = 3/5`: feasible at `-1/5`, forces mean `<= -1/5 < 0`).

### 4.3 `PCC-7`: Per-Locus Violating-Vector Descent Certificate (Direct APSIDAL SciBoard Upgrade)
Given any dual witness `Z = [[Z_{AA}, Z_{AB}], [Z_{AB}^T, Z_{BB}]] >= 0` (`supp(Z_{AB}) subset Omega`) refuting `M_Omega` (`<Z, R(M_Omega)> < 0`), moving observed cross-LD entries along the exact per-locus step `M_Omega(t) = M_Omega + t Z_{AB}` restores the dual margin linearly:
$$\langle Z, R(M_\Omega(t)) \rangle = \langle Z, R(M_\Omega) \rangle + 2 t \|Z_{AB}\|_F^2, \qquad t^* = \frac{-\langle Z, R(M_\Omega) \rangle}{2 \|Z_{AB}\|_F^2}.$$
- On symmetric correlated LD (`rho = 1/4, r = 39/50`), 1 step `t^* = 3/100` clears `<Z, R> = -9/25 -> 0` and achieves an exact PSD completion at `x^* = 0` with `||dM||_F^2 = 27/5000 == dual_lb` (zero gap!).
- On heterogeneous Toeplitz AR(1) LD (`r = 7/20`), `Z_{het,c}` assigns stronger repair magnitude to high-sensitivity endpoint pairs `(0, 2)/(2, 0)` (`11/10`) than adjacent pairs (`19/20`): `t^* = 76441/1238160` clears `<Z, R> = -229323/308000 -> 0`, and `t = 7/100` lands strictly inside `S_{++}^6` (`|M_{01}| = 567/2000 = 0.2835 > 0.28006` uniform ceiling!).

---

## 5. Target D: 12-Theorem Zero-Mathlib Lean 4 Blueprint (`PsdCorrCompletion/`) for `Opus 5.6`

**Target Location:** `Foundation-0/quotient-lp-bounds`, folder `certificates/psd_corr_completion/`, Lean `4.37.1`, **zero Mathlib**, `warningAsError = true`, all arithmetic over `Rat` / `Int` (zero `Real`, zero `arccos`, zero `sqrt`, zero `sorry`, zero `native_decide`). Mirrors `certificates/hall_operator_grassmannian_wall/` (`#28`).

**Core Definition Layer (`Core.lean`):**
- `Mat n := Fin n -> Fin n -> Rat`, `Vec n := Fin n -> Rat`.
- `IsSym (A : Mat n) : Prop`, `IsUnitDiag (A : Mat n) : Prop`, `quadForm (A : Mat n) (v : Vec n) : Rat`, `IsPsd (A : Mat n) : Prop := IsSym A /\ forall v : Vec n, 0 <= quadForm A v`, `frobInner (A B : Mat n) : Rat`.
- `sosMat (terms : List (Rat x Vec n)) : Mat n` with lemma `sosMat_isPsd` (if every weight `w >= 0`, then `IsPsd (sosMat terms)`) and `frobInner_sosMat_nonneg` (if `IsPsd X` and all `w >= 0`, then `0 <= frobInner (sosMat terms) X`).

**The 12 Target Theorems Across 5 Modules (+ `Audit.lean`):**

| # | Module | Theorem Name | Pure-`Q` Statement & Proof Strategy |
| :--- | :--- | :--- | :--- |
| 1 | `Core.lean` | `sos_dual_infeasibility` | If `Z = sosMat terms` (`w_k >= 0`), `Z` vanishes outside mask `E`, `X` agrees with `M` on `E`, and `frobInner Z M < 0`, then `~ IsPsd X`. (3-line proof via `frobInner_sosMat_nonneg` + mask agreement!) |
| 2 | `Core.lean` | `dual_frob_and_shrinkage_bounds` | Under `Z = sosMat terms`, `IsPsd X`, `IsUnitDiag X`, `frobInner Z M < 0`: (a) `(-frobInner Z M)^2 <= frobNormSq (offDiag Z) * frobNormSq (offDiag (X - M))` (Cauchy-Schwarz over `Rat`!); (b) for `I + s * M_off` PSD, `s * (tr Z - frobInner Z M) <= tr Z`. |
| 3 | `CycleElliptope.lean` | `c4_poly_identity` | Universal `Rat` ring identity: `(a*b - c*d)^2 - (1 - a^2)*(1 - b^2) - (1 - c^2)*(1 - d^2) = -(2 + 2*a*b*c*d - a^2 - b^2 - c^2 - d^2)`. (Pure `ring`/algebraic expansion!) |
| 4 | `CycleElliptope.lean` | `c4_primal_cond_indep_psd` | Given `|x| < 1` and both `3 x 3` triangle determinants `>= 0`, `buildC4Completion a b c d x` (with `y = (a*d + b*c - (a*c + b*d)*x)/(1 - x^2)`) satisfies `IsPsd` and `IsUnitDiag` (explicit rational `4 x 4` congruence/Schur identity!). |
| 5 | `CycleElliptope.lean` | `c4_frustrated_dual_family` | For ALL `r, q : Rat`, `Z_C4 q` (`v_1=(q,-1,q,0), v_2=(-q,0,q,-1)`) is PSD, vanishes on chords `(0,2), (1,3)`, and has `frobInner (Z_C4 q) (M_C4 r) = 2*(1 + 2*q^2 - 4*q*r)`; concrete instantiations `r = 3/4` (`q = 3/4 -> -1/4 < 0`, `s* <= 17/18`; `q = 7/10 -> s* <= 33/35`). |
| 6 | `CycleElliptope.lean` | `c5_chebyshev_sos_refutation` | Universal `Rat` theorem for all `r >= 1/2`: `Z_C5 r` (`w_1=4r^2-1, w_2=1, w_3=2r`) is PSD, vanishes on all 5 chords of `C_5`, and `frobInner (Z_C5 r) (M_C5 r) = -4*r*(r+1)*(4*r^2 - 2*r - 1)`; refutes `r = 5/6` (`-55/81 < 0`), paired with explicit rank-3 rational Gram completion `c5_feasible_four_fifths` (`s = 3/13`) AND `5/5` `4 x 4` submatrix completions at `r = 5/6`. |
| 7 | `CrossLdDuality.lean` | `cross_ld_zero_sqrt_wall` | For block `R(X_AB)` PSD and `U : Fin k -> Vec m`, `V : Fin k -> Vec n` with `supp(sum u_a v_a^T) subset Omega`: `(sum_a u_a^T M_Omega v_a)^2 <= (sum_a u_a^T R_AA u_a) * (sum_a v_a^T R_BB v_a)`. (Exact discriminant of quadratic in `t : Rat`!) |
| 8 | `CrossLdDuality.lean` | `cross_ld_per_locus_descent` | For `M(t) = M + t * Z_AB`, `frobInner Z (R (M t)) = frobInner Z (R M) + 2 * t * frobNormSq Z_AB`; at `t^* = -frobInner Z (R M) / (2 * frobNormSq Z_AB)`, the cut vanishes identically and achieves the Frobenius lower bound. |
| 9 | `LocalGlobalObstructions.lean` | `sym6_cross_ld_exact_gap` | For ALL `rho, r : Rat` with `-1/2 < rho < 1`: (a) `Z_sym6` is rank-3 PSD with `diag(Z_AB) = 0` and `frobInner Z_sym6 R = 4*(2 + rho - 3*r)` (refuting `r > (2+rho)/3`); (b) at `r = (2+rho)/3, x = (4*rho-1)/3`, `R` IS PSD (zero duality gap for shrinkage & Frobenius!); (c) concrete `rho = 0, r = 7/10` and `rho = 1/4, r = 39/50` have all `8/8` `3 x 3` cliques PD yet no global completion. |
| 10 | `LocalGlobalObstructions.lean` | `skew6_all_5x5_local_vs_6x6_global` | Concrete `rho = 0, r = 3/5` (and `rho = 1/4, r = 9/20`): (a) **all six `5 x 5` principal submatrices** admit explicit rational `LDL^T` PD completions (`x = +-sgn * r/2`); (b) universal `Z_curl t` (`t > 0`) is rank-2 PSD with `diag(Z_AB) = 0` and `<Z_curl (3/5), R> = -4/15 < 0`, refuting global `6 x 6` completion (`s_AB^* <= 485/504` at `t = 4/7`). |
| 11 | `LocalGlobalObstructions.lean` | `toeplitz_ar1_hetero_bracket` | On `R_AA = Toeplitz(1, 1/2, 1/4), R_BB = Toeplitz(1, 3/5, 9/25)`: (a) `r = 7/25` is strictly PD (`0`-diag `LDL^T`); (b) `r = 29/100` has `8/8` `3 x 3` cliques PD yet is refuted by non-uniform `Z_het_c` (`|Z_{01}|=19/20, |Z_{02}|=11/10`, `<Z, R> = -7563/308000 < 0`); (c) `r = 7/20` repaired along `t = 7/100` is strictly PD. |
| 12 | `MandatoryNegativity.lean` | `mandatory_negativity_sharp_dim4` | (a) `n = 3`: for all `a, b in [0, 1]`, `x = a*b >= 0` completes `K_3 - e` to PSD (`n3_nonneg_always_completable`); (b) `n = 4` universal bound: for `r < 1`, `v = (1-r, -(r-eps), r-eps, -(1-r))` forces `(1-r)*X_{03} <= 1 - r - (r - eps)^2`; (c) concrete `r = 2/3, eps = 0` (`X_{03} <= -1/3`, PD at `-8/15`) AND strictly positive `r = 2/3, eps = 1/24` (all 5 observed `> 0`, tight max `-11/64` via `v=(8,-15,15,-8)`, PD at `-1/3`); (d) `6 x 6` cross-LD `M_{ij} = 3/5` forces `(x_0+x_1+x_2)/3 <= -1/5 < 0`. |

**Round-2 Handoff Checklist for `Opus 5.6`:**
- Add `Audit.lean` printing axioms for all public theorems (verify standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`), `leanchecker --fresh PsdCorrCompletion`, `SHA256SUMS`, `apros --strict --dupes` `0F/0W` on `README.md` + PR description, and `>= 10` planted-fault tests (including all 7 oracle faults from `verify_psd_corr_completion.py`).
- Once merged in `Foundation-0/quotient-lp-bounds`, revisit SciBoard thread `p_T3HL54r9zrlLUaO0` (APSIDAL) to upgrade the offered certificate layer from nuclear-norm tables (`#28`) directly to true PSD / unit-diagonal LD correlation matrices (`PsdCorrCompletion`).
