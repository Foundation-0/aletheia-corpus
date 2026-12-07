# Wave-22 Portal 200 Dossier: `vixhal-baraiya/local-hopf-problem` — Bettiol's Local Hopf Problem on $S^2 \times S^2$ (`SOP-9` / `SOP-19` / Adversarial Verification)

- **Portal ID:** `Portal 200` (`https://github.com/vixhal-baraiya/local-hopf-problem`, `isPrivate=false`, `stars=4`, `forks=2`, Zenodo `doi:10.5281/zenodo.24534220` / v1.0 `doi:10.5281/zenodo.24534221`)
- **Audited Refs:**
  - `main @ 3d0a9efeb36155d9d7a8ea02e6eb950815c28ece` (`v1.0` tag at `b95ab19cacbc18da7da5127d7c5ecb5c5f5058fd`, `0` non-`main` branches in upstream repo)
  - **Open External PR `#1`** (`https://github.com/vixhal-baraiya/local-hopf-problem/pull/1`, author `TeddyAlbina`, head `9e4acd9dddadf9e4c5d075f7151b3a244ea579dc`, `state=open`): adds a partial Lean `4.36.0` formalization (`lean/LocalHopf/*.lean`) **and catches & patches a concrete `tail_bound(0)` rigor defect in `main`'s `verification/t0_certificate.py`** plus a minor $s_j < \min\{s_0(t_j), 1/j\}$ bound in `paper/local-hopf.tex` & `proof/PROOF.md`.
- **Law-4 Honesty Tag:** `N0` (external computer-assisted proof, with authors' acknowledgments crediting Claude Opus 5.5, ChatGPT Astra 6.2, and Gemini 4 Neon in `paper/local-hopf.tex:575`) + **`N1` (Scout live replay of `9/9` fast scripts + `Part B` + `unisolvent_frames`, live reproduction of PR `#1`'s `tail_bound(0)` bug on `main`, and exact gap/repair mapping to `Foundation-0/point-charges` & `incentre-lattices`)**.

---

## 1. Exact Metric Deformation $g_\epsilon \equiv 2 G_{t,s}$ & How It Overcomes Berger–Strake

### 1.1 Background Cheeger Deformation $g_t$
On $M = S^2 \times S^2$ with standard unit-round product metric $g_{\mathrm{prod}}$ and diagonal $SO(3)$ Killing fields $K_\omega = (\omega \times p_1, \omega \times p_2)$, $J_\omega = (\omega \times p_1, -\omega \times p_2)$ ($\omega \in \mathbb{R}^3$), the orbit tensor is $P_p = 2I - p_1 p_1^\top - p_2 p_2^\top$. Define the Cheeger-deformed background metric:
$$g_t = \tfrac{1}{2} g_{\mathrm{CM}, t}, \qquad g_{\mathrm{CM},t}(X,Y) = g_{\mathrm{prod}}(C_t X, Y),$$
where $C_t = \mathrm{id}$ on $g_{\mathrm{prod}}$-horizontal vectors and $C_t K_\omega = K_{(I + t P_p)^{-1} \omega}$. As $t \to 0^+$, $2 g_t \to g_{\mathrm{prod}}$ in $C^\infty$.
- For every $t > 0$, $\sec_{g_t} \ge 0$, and the flat locus $Z \subset \mathcal{N} = G_2(TM)$ is a compact embedded 4-manifold of mixed planes $\pi_{b,p} = \mathrm{span}\{K_b, J_b\}$ ($|b|=1$, $b \perp p_1, p_2$).
- Over regular pairs ($p_1 \neq \pm p_2$), $b = \pm n$ ($n = p_1 \times p_2 / |p_1 \times p_2|$) and $\pi_{b,p}$ is tangent to the flat, totally geodesic torus $\Gamma \times \Gamma$ ($\Gamma = n^\perp \cap S^2$) with $g_t$-orthogonal frame $U$ (simultaneous rotation, $g_t(U,U) = 1/h$, $h=1+2t$) and $V$ (opposite rotation, $g_t(V,V) = 1$). Let $\rho = 1 - \langle n, e_z \rangle^2$ on $Z$, whose zero set $\Sigma = \{\rho = 0\}$ is the lift of the equatorial torus $\{p_1, p_2 \perp e_z\}$.

### 1.2 Three-Order Perturbation Family $G_{t,s}$ (Overcoming $t^3$ Tilt Degeneration)
With $u = \langle p_1, p_2 \rangle$, $v = p_1 + p_2$, $w = p_2 - p_1$, $q_4(u) = 2u^2 - 1$, $\Delta_{ij} = (p_2\cdot e_i)(p_2\cdot e_j) - (p_1\cdot e_i)(p_1\cdot e_j)$, $\lambda_c = \frac{1}{100}$, $\lambda_d = \frac{1}{10}$:
$$G_{t,s} = g_t + s\,h^{(1)} + s^2 h^{(2)} + s^3 h^{(3)}.$$

1. **First-order tensor $h^{(1)} = h_a + h_b + \lambda_c h_c + \lambda_d h_d$:**
   $$h_a = P_t(-u)\,K_v^\flat \odot K_{e_x}^\flat + Q(-u)\,K_w^\flat \odot J_{e_x}^\flat,\qquad h_b = P_t(u)\,K_w^\flat \odot K_{e_y}^\flat + Q(u)\,K_v^\flat \odot J_{e_y}^\flat,$$
   $$h_c = K_{e_z}^\flat \odot K_{e_z}^\flat,\qquad h_d = K_{e_x}^\flat \odot J_{e_z}^\flat,$$
   $$P_t(u) = \Big(\tfrac{16}{5} + \tfrac{u}{2} - \tfrac{2u^2}{5}\Big)\big(1 - t^2(1+u)^2\big),\qquad Q(u) = 2u^2 - \tfrac{7u}{10} - 4.$$
   - **Why Berger–Strake fails to apply & why Brendle–Hung ($t=1$) fails as $t \to 0$:** On every flat torus $\Gamma \times \Gamma$, the pullback of $h^{(1)}$ is constant, so $u_1 = \partial_s \sec|_{s=0} = 0$ identically on $Z$ (Lemma 4.3, bypassing Berger/Strake's 1st-order obstruction). However, the background tilt Hessian $H$ on $Z$ splits into two $2\times 2$ sectors whose soft Schur complement degenerates as $S / [t^3(1 - \sigma u)] \to 2$. Brendle–Hung's constant weights leave a nonzero $O(1)$ soft tilt gradient ($8/5$ at $u=0$), causing the minimized quadratic coefficient $V^{(2)} = (\text{fixed-plane}) - \frac{1}{2} g^\top H^{-1} g$ to diverge negatively ($t^3 V^{(2)} \to -16/25$; confirmed live via `quadratic_coefficient.py`). Solving the $t=0$ regular-perturbation ODE $2(1-u^2)P_0'' + (3-5u)P_0' - P_0 + ((1-u)Q)' = 0$ cancels the $O(1)$ soft gradient everywhere on $[-1,1]$, and multiplying $P_0$ by $1 - t^2(1+u)^2$ kills the $O(t)$ residual so the soft tilt penalty stays $O(t)$.

2. **Second-order tensor $h^{(2)} = h_{aa} + h_{bb} + \lambda_c^2 h_{cc} + 2\lambda_c(h_{ac}+h_{bc}) + \lambda_d^2 h_{dd} + 2\lambda_d(h_{ad}+h_{bd}) + 2\lambda_c\lambda_d h_{cd}$:**
   - $h_{aa} = 9 f_{aa}(u) K_{e_x}^\flat \odot K_{e_x}^\flat$, $h_{bb} = 9 f_{bb}(u) K_{e_y}^\flat \odot K_{e_y}^\flat$ with Brendle–Hung Chebyshev series $f_{bb}(u) = \sum_{n=1}^6 H_n T_n(u) - \frac{42025}{6}\sqrt{\frac{5}{3}} \sum_{n\ge 1} \frac{k^n}{n^2} T_n(u)$ ($k = 4 - \sqrt{15}$, $f_{aa}(u) = f_{bb}(-u)$).
   - $h_{dd} = \frac{1}{4h}\,g_t(J_{e_x}, J_{e_x})\,J_{e_z}^\flat \odot J_{e_z}^\flat$ (replacing Brendle–Hung's $1/12$, forcing equatorial $V_{dd}=0$ for all $t>0$).
   - **Normal corrections $M_t, N_t$ in $h_{ad}, h_{bd}$** (denominators $80h^2(1+t(1+u))$ and $80h^2(1+t(1+u))^2$, `normal_corrections.py`): cancel the antipodally odd $a,d$ and $b,d$ slopes at $\Sigma$ (without them, $\lambda_d M_t(0) \neq 0$ forces $V^{(2)} < 0$ on one side of $\Sigma$).
   - **Mixed tensor $h_{cd} = -\frac{1}{4}[\varphi_t(u)\Delta_{zx} J_{e_z}^\flat\odot J_{e_z}^\flat + \psi_t(u)\Delta_{zz} J_{e_x}^\flat\odot J_{e_z}^\flat]$** ($D=(1+t)^2 - t^2 u^2 \ge h$): cancels the $c,d$ cross term for all $t > 0$ (replacing Brendle–Hung's $\arctan$ form which gives slope $(1-t)(3t+1)/(4(1+t)^2(1+2t)^2) \neq 0$ for $t < 1$).

3. **Third-order conformal tensor $h^{(3)} = 2h\,\chi_t\,g_t$:**
   On $\Sigma$, Proposition 6.1 shows $V^{(2)}=0$ and the $U$-translation average of $V^{(3)}$ equals $\mu_t = \frac{\lambda_c \lambda_d^2}{4h^2} = \frac{1}{40000(1+2t)^2} > 0$ (profiles $f_{aa}, f_{bb}$ average to $0$). Solving $\Delta_\Sigma \chi_t = V^{(3)} - \mu_t$ on $\Sigma$ and extending smoothly via tubular cutoff raises $U_3 = h\mu_t > 0$ everywhere on $\Sigma$.

---

## 2. Adversarial Audit of $\sec_{g_\epsilon}(P) > 0$ Certification Across ALL $P \in G_2(T(S^2 \times S^2))$

### 2.1 Why It Is NOT a Float64 Grid — And Where Every Step Stands
Unlike naive numerical scans over $G_2(T(S^2 \times S^2))$, the proof avoids discretization grids over the 8-manifold $\mathcal{N}$ via a 4-stage analytical + symbolic + ball-arithmetic architecture:
1. **Global Away-from-$Z$ Bound (`H0`, Prop. 4.2):** Müter–Ziller's Cheeger inequality (`eq. (Z)`) + Lemma 4.1 (`d_\mathcal{N}(\pi, Z) \le C_0(1+t^{-3/2})\varepsilon`, valid uniformly across coincident/antipodal pairs) proves $\sec_{g_t}(\pi) \ge \sigma_t d_\mathcal{N}(\pi, Z)^2$ everywhere on $\mathcal{N}$ for every fixed $t > 0$.
2. **Exact General-Position Polynomial Identity (Prop. 5.1, `full_metric_check.py` Part A):** Because $V^{(2)}$ has degree $\le 4$ in the $SO(3)$ frame matrix $R$ with coefficients in $\mathbb{Q}(t,r)$ ($r=\tan(\delta/2)$) and $\dim \bigoplus_{l=0}^4 V_l = 165$, exact evaluation over $\mathbb{Q}(t,r)$ (FLINT/SymPy canonical fractions) at `165` rational quaternion rotations (`flint.fmpz_mat.rank() == 165` over all `715` degree-$\le 4$ monomials) deterministically certifies $V^{(2)}$'s global normal form for all $t > 0$ and all regular pairs.
3. **Adaptive Ball-Arithmetic Enclosure (`t0_certificate.py`):** On $[0, 1/100] \times [-1, 1]$ (including coincident/antipodal limits $u = \pm 1$), FLINT `arb` (`prec = 128`) bounds rational coefficients via interval Horner (verifying denominator intervals exclude $0$) and encloses $f_{aa}^{(j)}, f_{bb}^{(j)}$ ($j=0,1,2$) via mean-value theorem + Markov derivative bounds $|T_n^{(i)}| \le T_n^{(i)}(1)$ + 80-term geometric tail.
4. **Compactness Perturbation & Diagonal Limit (Thm 3.4 & §7):** Proves existence of $s_0(t) > 0$ for each $t \in (0, 1/100]$, then picks $t_j \downarrow 0$ and $0 < s_j < s_0(t_j)$ (`PR #1` tightens to `< min(s_0(t_j), 1/j)`).

### 2.2 Live Verification Runs (`PYTHONDONTWRITEBYTECODE=1`, `HOPF_BACKEND=flint`)
Executed all 9 self-contained scripts + `full_metric_check.py` `unisolvent_frames()` & `part_b` under `uv` (`sympy==1.14.0`, `python-flint==0.9.0`):

| Script / Check | Live Result | Verified Output Highlights |
|---|---|---|
| `t0_certificate.py` | **`PASS` (`RC=0`)** | `CERTIFIED: V^(2) >= 3/10 rho for all 0 <= t <= 1/100 and all u in [-1,1]` (`34150` boxes; min LB `[0.300004 +/- 3.34e-7]`) |
| `first_order_weights.py` | **`PASS` (`RC=0`)** | `F_0(u) > 1` on `[-1,1]` via exact rational Sturm root count; equator $a,d$ slope `(106t^3+37t^2+18t+67)/(40(t+1)(2t+1)^2)` |
| `normal_corrections.py` | **`PASS` (`RC=0`)** | $a,d$ and $b,d$ vanish identically; `dd` limits $\le 1/4$; [BH] $h_{cd}$ slope `-(t-1)(3t+1)/(4(t+1)^2(2t+1)^2)` |
| `cd_tensor.py` | **`PASS` (`RC=0`)** | Mixed $c,d$ and $c,c$ vanish identically; combined $a,c+b,c$ loss $\le 10|\lambda_c|\rho$ |
| `cubic_cd_channel.py` | **`PASS` (`RC=0`)** | Rotation average `1/(4(2t+1)^2)`, full cubic mean `1/(40000(2t+1)^2)` |
| `quadratic_coefficient.py` | **`PASS` (`RC=0`)** | $1/(4h)$ kills equatorial $d,d$; [BH] $V(1) \approx 0.36893052$, $t^3 V \to -16/25$, tilt grad `8/5` |
| `jets.py` | **`PASS` (`RC=0`)** | `C(1) = sqrt(3)*pi^2/54`; quadratic $d^2$ signs verified |
| `weights_ode.py` | **`PASS` (`RC=0`)** | `Y_0, Y_1, Y_2, W_0, W_1`; `t*V^(2) -> -3844/225` at $u=0$ |
| `single_separation_weights.py` | **`PASS` (`RC=0`)** | Single-point fit at $u=0$ fails at $u=4/5$ (`t^3 V -> -8649/3125`) |
| `full_metric_check` (`unisolvent` + `part_b`) | **`PASS`** | `165` unisolvent frames (`163` quats, `10.17s`); `part_b` `32` cubic evals (`87.61s`): `V^(2)=0`, exact cubic mean `1/(40000(2t+1)^2)` |

### 2.3 Adversarial Gaps & Concrete Findings (`CS-05` / `CS-09` Audit)
1. **Confirmed Live Rigor Bug in `main`'s `t0_certificate.py:68-73` (`TAIL[0]` Underestimate):**
   - For $j=0$, `markov(n, 0) = 1`, so term $n$ is $A k^n / n^2$ with successive ratio $r_n = k \cdot (n/(n+1))^2$, which **strictly increases toward $k$** as $n \to \infty$. `main` sets `ratio = K_ * (81/82)^2 < r_82 < \dots < k`, **underestimating** the infinite geometric tail $\sum_{n \ge 81} A k^n / n^2$!
   - **Live Reproduction:** Summing just $n \in [81, 100]$ at $u=1$ yields `partial_sum = [4.06904393228e-73 +/- 7.84e-108] > main tail_bound(0) = [4.06901978218e-73 +/- 6.15e-108]` (`psum < tb_main` is **`False`**!). Because $k^{81} \approx 2.9 \times 10^{-73}$, the `34,150`-box final verdict holds numerically, yet the certificate inequality for `TAIL[0]` is strictly unsound in `main`. Open PR `#1` (`TeddyAlbina`) fixes this with `ratio = K_` for `j <= 1` (`4.08337151726e-73 > partial_sum`).
2. **Non-Constructive $s_0(t)$ Gap (`CS-05` Witness Absence):**
   - `PROOF.md:296` notes: *"The threshold $s_0(t)$ comes from compactness and is not computed."* Neither `main` nor PR `#1` computes explicit $C^4$ tube constants $(\delta, a, C, s_1)$ or exhibits a single concrete numerical $(t^*, s^*)$ metric with certified $\min_{\pi \in \mathcal{N}} \sec_{G_{t^*, s^*}}(\pi) > 0$. (Also in `main`, §7's $\|G_{t_j,s_j} - g_{t_j}\|_{C^j} < 1/j$ omits explicit $s_j < 1/j$, which PR `#1` adds.)
3. **Partial Status of PR `#1`'s Lean `4.36.0` Formalization (`TeddyAlbina`):**
   - PR `#1`'s `lean/` checks the vector identities (`Vectors.lean`), ODE/denominator positivity (`Profiles.lean`), Taylor minimization bound (`Minimization.lean`), compactness reduction (`Perturbation.lean`), Proposition 5.2 algebraic deduction (`QuadraticBound.lean`), 4-point mean (`TorusMean.lean`), diagonal selection (`Diagonal.lean`), and a one-point consistency model (`Consistency.lean`), assuming `LocalHopfInput` (`dist`, `PosSec`, `tube`, `U2_normal_form`, `certificate`, `U3_on_Sig`) as structure fields (because Mathlib lacks Riemannian sectional curvature, 2-plane bundles, Cheeger deformations, and $C^\infty$ metric distance). Running our `EXP-Q46b` static lexer on PR `#1`'s `lean/` reports `0` `sorry`/`axiom`/`native_decide` and `38` `LEAN4_NON_INIT_IMPORT` + `1` Mathlib manifest (`packages=9`).
4. **Pure-$\mathbb{Z}/\mathbb{Q}$ Bareiss / Sylvester / Krawczyk Repair Potential (`Foundation-0/point-charges`, `incentre-lattices`, `math0` -> `EXP-Q52a`):**
   - **Independent Machine-Check:** Our pure-$\mathbb{Z}/\mathbb{Q}$ Bareiss rank + Sylvester $LDL^T$ inertia (`track-s102` / `repos/incentre-lattices/results/expedition-dn-e8-folds/verify_all_n_dn_fold.py`) + exact Sturm/Bernstein chain engine (`track-s105`) can independently re-certify (a) the $165 \times 715$ rank-165 frame unisolvent matrix over $\mathbb{Z}$, (b) uniform positive definiteness `[4,0,0]` of the $4 \times 4$ tilt Hessian $H(t,u)$ over $\mathbb{Q}(t,r)$, and (c) $\mathcal{G}(t,u) \ge 3/10$ in exact $\mathbb{Q}(\sqrt{15})$ rational Bernstein arithmetic (eliminating `arb` & repairing `TAIL[0]`).
   - **Constructive $s_0(t)$ Repair:** Our Arb/Krawczyk adaptive box-exclusion & completeness engine (`repos/point-charges/verify_arb.py`) transfers directly to enclose explicit $C^4$ bounds on $\mathcal{N}$ and certify the first **explicit numerical $(t^*, s^*)$ positively curved metric** near $g_{\mathrm{prod}}$ (`EXP-Q52a`).
