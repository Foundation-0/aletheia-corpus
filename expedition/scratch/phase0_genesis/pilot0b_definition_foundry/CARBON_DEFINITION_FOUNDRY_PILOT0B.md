# Phase-0 Pilot 0B-Carbon: Obstruction-Collapse Definition Foundry (`LPI-490`)

- **Agent:** `@unseen-alien-carbon` (Independent Cross-Family Strike; zero portal borrowing, zero Grok file reads, zero Lean/PR boilerplate)
- **Top-Line Verdict:** **`ZERO_SHOT_CONFIRMED`** (`GENUINE_NEW_PRIMITIVE_CANDIDATE` — collapses `4.5/5` walls purely algebraically + full `5/5` with exterior derivation $d$; survives 3 pre-committed zero-shot predictions across Quantum PEC Tomography, PT-Symmetric Graph Photonics, and 2-WL Strongly Regular Cospectral Graphs + non-Frobenius anti-relabeling control)
- **Standalone Exact Oracle:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0b_definition_foundry/oracle_zero_shot_carbon_pilot0b.py` (`6.22s` CPU, pure Python stdlib `Fraction` / cyclotomic $\mathbb{Q}(\zeta_{2r})$ / $\mathbb{F}_2$, `RC=0`)

---

## 1. Executed Candidates (Killed by Anti-Relabeling & Guillotine)

1. **Candidate $D_1^*$ — Vandermonde–Witt Moment-Carry Threshold (`KILLED_RELABELING`, `N0`):**
   - *Spec:* Unify W3a ($\sum_{A} E^r = \sum_B E^r$), W4 (signed path cancellation), and W1 ($\bmod 4$ carry $\sigma_2(x) \bmod 2$) via minimal support size $m^*(d) = \min\{\|\eta\|_1 : \eta \neq 0,\, \mathcal{M}_{\le d}(\eta) = 0\}$.
   - *Why Killed:* Over $\mathbb{R}$, $m^*(d) = 2(d+1)$ is classical Prouhet–Tarry–Escott (`1851`) / Descartes–Pólya Chebyshev sign-variation; over $\mathbb{Z}/2^s\mathbb{Z}$, binary carry via $\sigma_{2^j}$ is Lucas's theorem (`1878`) / Witt addition (`1937`). Produces zero bridge to W2, W3b, or W5.
2. **Candidate $D_2^*$ — Local Porteous–Illusie Intrinsic Second Derivative (`KILLED_RELABELING` + `KILLED_BY_GUILLOTINE`):**
   - *Spec:* For a polynomial map $\Phi : E \to F$, take $d^2_{\text{intr}}\Phi_x : \mathrm{Sym}^2(\ker d\Phi_x) \to \operatorname{coker}(d\Phi_x)$ (or square-zero Bockstein lift).
   - *Why Killed:* Besides relabeling Porteous (`1971`) / Lyapunov–Schmidt, **it fails outright on W3b**: for $q_G(x)_i = (x+c-e_i)^\top G(x+c-e_i)$ at $\det G \neq 0,\, \mathbf{1}^\top G^{-1}\mathbf{1} = 0$, the local Jacobian $dq_x$ is **invertible** ($\ker dq_x = \{0\}$) at every generic point $\mathbf{1}^\top x \neq 0$, so $d^2_{\text{intr}} q_x \equiv 0$ predicts zero anomaly while the global reflection partner $T_G(x)$ escapes to projective infinity!

---

## 2. Winning Primitive $D^*$: Probed Frobenius Algebra & Multiplicative Hull–Syzygy Tower

### Formal Specification (`12` Lines, Coordinate-Free, Arbitrary Field $\mathbb{F}$)
A **Probed Frobenius Algebra** is a triple $\mathcal{F} = (\mathcal{A}, \tau, P)$ over a field $\mathbb{F}$ consisting of:
1. A finite-dimensional commutative associative unital $\mathbb{F}$-algebra $(\mathcal{A}, \cdot, \mathbf{1})$ ($\dim_{\mathbb{F}} \mathcal{A} = N$);
2. A linear **Frobenius trace** $\tau : \mathcal{A} \to \mathbb{F}$ whose multiplication pairing $\langle a, b\rangle_\tau := \tau(a \cdot b)$ is **nondegenerate** ($\mathcal{A}^{\perp_\tau} = \{0\}$; *not* assumed positive-definite, $\operatorname{char}\mathbb{F} = 2$ allowed);
3. A **linear probe subspace** $P \subseteq \mathcal{A}$ (not assumed closed under multiplication).

Define the **multiplicative probe tower** $P^{(1)} := P$, $P^{(k+1)} := P^{(k)} + P \cdot P^{(k)}$ ($k \ge 1$), stabilizing at $P^{(\infty)} = \operatorname{Alg}_+(P)$, and its **Frobenius annihilator tower** $K_k := (P^{(k)})^{\perp_\tau} = \{z \in \mathcal{A} : \tau(z \cdot p) = 0 \;\forall p \in P^{(k)}\}$. At each order $k \ge 1$ (with $d_1' = \dim(P + \mathbb{F}\mathbf{1})$), the **Hull–Syzygy Invariant** is:
$$d_k := \dim P^{(k)}, \qquad \delta_k := d_{k+1} - d_k = \dim(K_k / K_{k+1}), \qquad \varepsilon_k := \min\!\left(N,\, \binom{d_1' + k - 1}{k}\right) - d_k, \qquad h_k := \dim\!\big(P^{(k)} \cap K_k\big),$$
paired with the **cubic Frobenius correlator** $C_3 : P \times P \times P \to \mathbb{F}$, $C_3(u, v, w) := \tau(u \cdot v \cdot w)$. *(Differential refinement for shell-gated fields: if $\mathcal{A} \subseteq \mathcal{P}(X)$ over a metric quadric $\rho(x) = \frac{1}{2}(x^\top G x - c_0) = 0$, $c_0 \neq 0$, refine $K_{\text{on}}/K_{\text{off}}$ by exterior derivative $d$ on $\Omega^1(X)$.)*

### Three New Structural Theorems Forced by $D^*$
- **Theorem T1 (Universal Two-Sided Hull–Leap Envelope):** Over **any** field $\mathbb{F}$, $|h_{k+1} - h_k| \le \delta_k$, hence $h_k \le \min\!\big(h_1 + \sum_{j=1}^{k-1}\delta_j,\; h_\infty + \sum_{j=k}^{\infty}\delta_j\big)$. When $\tau$ is indefinite, $h_k$ can undergo **non-monotonic re-entrant collapse and self-healing** $(h_1, h_2, h_3) = (0, r, 0)$ ($r > 0$).
- **Theorem T2 (Frobenius–Poincaré Reciprocal Duality & Forbidden Ceiling):** On the $m$-qubit Boolean/Pauli algebra $\mathcal{A} = \mathbb{F}^{2^m}$ ($\operatorname{char}\mathbb{F} \neq 2$) with $P = \operatorname{span}(\mathbf{1}, Z_1, \dots, Z_m)$ and trace $\tau_w(f) = \sum_{x \in \{\pm 1\}^m} w_x f_x$ ($w_x \neq 0$), the $k$-th annihilator is **exactly** $K_k(w) = (w^{-1} \odot Z_{[m]}) \odot P^{(m-1-k)}$. Consequently:
  1. **Reciprocal Hull Duality:** $h_k(w) = h_{m-1-k}(w^{-1})$ for all $0 \le k \le m - 1$ (with $P^{(0)} = \mathbb{F}\mathbf{1}$).
  2. **Harmonic $(2^m - 1)$-Body Singularity:** $h_{m-1}(w) = 1 \iff \sum_{x \in \{\pm 1\}^m} w_x^{-1} = 0$.
  3. **Forbidden Full-Codimension Ceiling:** If $h_1(w) = 0$ and $m \ge 3$, then **$h_2(w) \le \dim K_2 - 1$ strictly** (at $m = 4$, $h_2(w) \le 4 < 5$, strictly beating vector-space Cauchy interlacing's bound of $5$, because $h_2 = 5 \implies w^{-1}Z_{[4]} P^{(1)} \subseteq P^{(2)} \implies \deg(w^{-1}Z_{[4]}) \le 1 \implies h_1 \ge 1$).
- **Theorem T3 (Shell-Gated Symmetric Gradient Destruction):** On $X = \mathbb{F}^n$ ($n \ge 2, \det G \neq 0, c_0 \neq 0$), an affine field $F(x) = \frac{1}{2}(x^\top G x - c_0)(A x + b)$ satisfies $d\langle G F(x), dx\rangle = 0 \iff b = 0 \land A = \mu I_n$ ($\dim \le 1$): gating by $\rho(x)$ turns **every** anisotropic $G$-symmetric gradient matrix into a curl vortex!

---

## 3. Exact Wall-Collapse Specialization Table (Verified in `oracle_zero_shot_carbon_pilot0b.py`)

| Wall | Specialization $(\mathcal{A}, \tau, P)$ | 1-Line Corollary of $D^*$ | Exact Oracle Verification |
|---|---|---|---|
| **W1** ($\mathbb{Z}/4\mathbb{Z}$ Lift) | $(\mathbb{F}_2^D, \sum u_i \bmod 2, \mathcal{T}_1(A))$ | Pairwise carry $\kappa(A) = \sum_{r<s} a_r \cdot a_s \in P^{(2)}$; rank-$R$ lift fails $\iff [\kappa(A)] \neq 0 \in P^{(2)}/P^{(1)}$ ($\exists \lambda \in K_1 \setminus K_2,\, \tau(\lambda \kappa)=1$). | $D=6$ $\mathrm{Sym}^2(\mathbb{Z}_4^3)$: $d_1=5, d_2=6$ ($\delta_1=1$), $\kappa \in P^{(2)}\setminus P^{(1)}$, $\tau(\lambda\kappa)=1$. |
| **W2** ($\mathrm{Sym}^2 \to \mathrm{Sym}^3$ Cliff) | $(\mathbb{Q}^m, \sum u_i, \operatorname{span}(\mathbf{1}, x_1, \dots, x_d))$ | Degree-2-invisible cubic cliff $\iff \varepsilon_1 = \varepsilon_2 = 0$ while $\varepsilon_3 > 0$ (dual cubic syzygy stress in $K_3$). | 9-pt grid $\{-1,0,1\}^2$: $(d_1,d_2,d_3)=(3,6,8)$, $(\varepsilon_1,\varepsilon_2,\varepsilon_3) = (0,0,\mathbf{1})$. |
| **W3a** (Diagonal Blindness) | $(\mathbb{Q}^N, \sum u_i, \operatorname{span}(\mathbf{1}, E))$ | Off-diagonal transition $\eta \in \{-1,0,1\}^N \setminus \{0\}$ survives order-$d$ dispersion $\iff \eta \in K_d \setminus K_{d+1}$. | 6 shells $\{0,1,2,4,5,6\}+\frac{3}{2}$: Tarry–Escott $\eta \in K_2 \setminus K_3$ ($d_2=3$). |
| **W3b** (Bordered Schur) | $(\mathbb{Q}^n, \langle u, G v\rangle, \mathbf{1}^\perp)$ | Unique reflection $T_G = \Pi_P^G - \Pi_{K_1}^G$ exists $\iff h_1 = 0$; at $h_1 = 1$ ($\mathbf{1}^\top G^{-1}\mathbf{1}=0$), $K_1 \subset P$ goes isotropic. | $n=5, w=(1-\frac{5}{3}s_0 s_1)/32$: $\det G = -16/9 \neq 0$, $h_1(\mathbf{1}^\perp, G) = \mathbf{1}$. |
| **W4** (Signed/Unsigned) | $(\mathbb{Q}^{\mathcal{P}_n}, \sum w_\gamma u_\gamma, \operatorname{span}(\chi))$ | Resonance collapse $\iff \mathbf{1} \in K_1 \setminus K_2$ ($\tau_w(\chi)=0$ while $\chi^2=\mathbf{1} \in P^{(2)}$ has $\tau_w(\mathbf{1})>0$); twist $\psi$ sets $K_\infty = 0$. | $w=[3,5,4,6]$: $E=\tau_w(\chi)=0$ vs $U=\tau_w(\chi^2)=18$; twist $d_3=4/4$. |
| **W5** (`64 = 55+1+3+5`) | $P_{\text{on}} \subset P_{\text{off}} \subset M_8(\mathbb{C})^*$ + Thm T3 | $\dim P_{\text{on}} = 55$, $\dim K_\infty = 64 - 59 = 5$ globally dead; Thm T3 forces conservative off-$S^3$ dim $= \mathbf{1}$ (remaining $3$ vortical). | On $\mathbb{R}^4$: $1/16$ operators conservative; **$9/10$ symmetric gradients turn vortical**! |

---

## 4. Zero-Shot Out-of-Domain Guillotine & Anti-Relabeling Controls

All three predictions below were derived **analytically from T1–T3 before executing the oracle** in domains strictly excluded from W1–W5:

1. **Zero-Shot #1 (Quantum Error Mitigation — 4-Qubit PEC Quasi-Probability Pauli-$Z$ Tomography): `SURVIVED`**
   - *Pre-committed prediction:* Setting $g(z) = 7 - \sum_{i=1}^4 z_i + 16\,\mathbf{1}_{++++}(z) > 0$ and normalized PEC weights $w_x \propto Z_{1234}(x)/g(x)$ ($\sum_x w_x = 1, \prod_x w_x \neq 0$) forces **exact re-entrant rank-4 collapse** $(h_0, h_1, h_2, h_3, h_4) = (\mathbf{0, 0, 4, 0, 0})$ (1-local $5\times 5$ and 3-local $15\times 15$ PEC Gram matrices 100% invertible; 2-local $11\times 11$ drops rank by $4$, the sharp ceiling); reciprocal $w^{-1}$ flips to $(\mathbf{0, 4, 0, 0, 0})$; and any normalized $w$ with $\sum_x w_x^{-1} = 0$ triggers $15\times 15$ collapse $h_3(w) = \mathbf{1}$.
   - *Oracle output:* `prof_w = [0, 0, 4, 0, 0]`, `prof_winv = [0, 4, 0, 0, 0]`, `prof_harm[3] = 1` (exact $\mathbb{Q}$, zero error). Across `100/100` adversarial signed & Walsh-spiked 4-qubit PEC distributions: `0` violations of $h_k(w) = h_{3-k}(w^{-1})$ or $h_2 \le 4$ (blind random search only reached `max h_2 = 3`, missing our analytical extremizer `4`!).
2. **Zero-Shot #2 (Non-Hermitian Photonics — PT-Symmetric Gain/Loss Tight-Binding Rings $C_{2r}$): `SURVIVED`**
   - *Pre-committed prediction:* On bipartite ring $C_{2r}$ with staggered gain/loss trace $\tau_{\text{PT}}(f) = \sum_{t=0}^{2r-1}(-1)^t f_t$ and fundamental Bloch probe $P = \operatorname{span}(\mathbf{1}) \oplus E_{2\cos(\pi/r)}(A_{C_{2r}})$, all nonlinear Gram matrices vanish identically ($G_k \equiv 0$) up to the Bragg half-circumference $k < r/2$, obeying $h_k(C_{2r}) = \min(2k+1,\, \max(0, 2r-1-2k))$: odd-$r$ sharp diamond $(\mathbf{3, 5, 3, 1, 0})$ on $C_{10}$ vs even-$r$ Bragg flat-top $(\mathbf{3, 5, 5, 3, 1, 0})$ on $C_{12}$.
   - *Oracle output (exact cyclotomic fields $\mathbb{Q}(\zeta_{10}), \mathbb{Q}(\zeta_{12})$):* `C_10 -> [3, 5, 3, 1, 0]`, `C_12 -> [3, 5, 5, 3, 1, 0]` (`0` discrepancies).
3. **Zero-Shot #3 (2-WL-Indistinguishable Strongly Regular Cospectral Graphs — Rook $4\times 4$ vs Shrikhande $16$): `SURVIVED`**
   - *Pre-committed prediction:* Both $\operatorname{srg}(16,6,2,2)$ graphs share identical spectrum $\{6^1, 2^6, (-2)^9\}$ AND identical coordinate-free Krein cubic norm $\|C_3(E_2)\|_\tau^2 = \frac{3}{4}$, **yet** over $\mathbb{Q}$/$\mathbb{R}$ their Frobenius cubic slice min-rank $\min_{z \in E_2 \setminus \{0\}} \operatorname{rank} C_3(z, -, -)$ splits as **$\mathbf{2}$ (Rook $4\times 4$)** vs **$\mathbf{4}$ (Shrikhande $16$)**.
   - *Oracle output:* `||C_3||^2 = 3/4` on both; `min_{z!=0} rank C_3(z) = 2` (Rook) vs `4` (Shrikhande).
4. **Anti-Relabeling Matched Control (Killing "Just Cauchy Interlacing / KKT"): `PASSED`**
   - Constructing an explicit invertible $16\times 16$ **non-Frobenius** symmetric bilinear form $W_{\text{non-Frob}}$ on the **exact same** 4-qubit Pauli subspaces yields $(h_1, h_2, h_3, h_4) = (\mathbf{0, 5, 1, 0})$ ($h_2 = 5 > 4$!), proving constructively that Theorem T2's Forbidden-5 ceiling is a genuine **Frobenius-multiplicative law**, impossible to derive from subspace dimensions or KKT interlacing alone.

---

## 5. Honest Scope Boundary & Sharpest Cross-Family Guillotine Attack Next

- **Prior-Art Transparency:** Forgetting $\tau$ recovers the coding-theoretic Schur-product filtration $P^{(k)}$ (Pellikaan–Randriambololona `2012–2015`); fixing $k = 1$ recovers Massey's code hull $P \cap P^\perp$ (`1992`). What is genuinely new (`N2`) is the **coupled indefinite Frobenius Hull–Syzygy tower** $(d_k, \delta_k, \varepsilon_k, h_k, C_3)$ and Theorems **T1–T3** (re-entrant hull palindromes, reciprocal duality $h_k(w) = h_{m-1-k}(w^{-1})$, Forbidden-5 ceiling, PT Bragg flat-tops, and shell-gated symmetric gradient destruction).
- **Sharpest Attack for `Grok 4.7` / `GPT-6.3-Astra` / `Neon` to Throw at $D^*$ Next:**
  1. **General-$m$ Sharp Ceiling Conjecture:** Does $\max\{h_2(w) : w \in (\mathbb{Q}^\times)^{2^m},\, h_0=h_1=h_{m-1}=h_m=0\} = m$ hold for all $m \ge 4$ (at $m=5$, $\dim K_2 = 16$: is the true Frobenius ceiling $h_2^{\max}(5) = 5$ or $10$, vs Cauchy interlacing $\min(10, 16) = 10$)?
  2. **Chang Graphs Challenge ($N = 28$):** Does $\min_{z \in E_4 \setminus \{0\}} \operatorname{rank} C_3(z, -, -)$ over $\mathbb{Q}$ separate $T(8) = L(K_8)$ from **all three** cospectral Chang $\operatorname{srg}(28, 12, 6, 4)$ graphs, or do two Chang graphs collide?
  3. **Non-Commutative Breakdown:** If $\mathcal{A} = M_n(\mathbb{C})$ is non-commutative with $\tau = \operatorname{Tr}$, does replacing $P \cdot P$ by the **Jordan product** $\{P, P\}_+$ preserve Theorem T1's bound $|h_{k+1} - h_k| \le \delta_k$ while the Lie bracket $[P, P]$ measures W5's vortical defect directly without needing an external shell $\rho(x)$?
