# NEON Cross-Pillar Strike: Signed-Clock Mirror-Schur Gate (`SC-MSG`)

**Convergence:** `emad-ii/physics#4` (`Alike.metricMirror`, `ClockProjection.signed_clock`, `SignedLimit.generator`) x `Moissanite-Labs/diffusion` (PR #10 Schur downdate, `oracle_block_unmask_gate.py`) x `kernels#103` (signed-graph polarity / cycle contradiction).
**Target:** Discrete block-diffusion parallel unmasking on coupled signed token graphs. Pure CPU stdlib (`python3 -I -B`, GPU idle).

## 1. The Primitive: Signed-Clock Mirror-Schur Gate (`SC-MSG`)

At block-diffusion step $t$ over $N$ slots $V = U \sqcup S$ (open $U$, committed $S$), given a sparse signed coupling graph $\mathcal{G}=(V,E,w,\sigma)$ ($w_e>0, \sigma_e\in\{\pm 1\}$, Ising joint $p(x)\propto\exp(h^\top x + \sum_e \sigma_e w_e x_i x_j)$) and raw denoiser scores $z_U = A\gamma_U + \eta_U + \xi_U$ with anisotropic gains $\gamma_U > 0$:

1. **Signed-Clock Quadrature (`ClockProjection.signed_clock`):** Map each signed edge $J_e = \sigma_e w_e$ onto $X_e^2 + Y_e^2 = 1$:
   $X_e = \operatorname{sech}(w_e) \in (0,1]$ (even $B>0$ pulse), $Y_e = \tanh(\sigma_e w_e) = \sigma_e \tanh(w_e) \in (-1,1)$ (odd $B<0$ signed kink).
2. **Signed-Dirac Bethe Precision (`SignedLimit.generator` + `Alike.cycle_five`):** Assemble once at step 0 (then $P^{\text{SC}}_{UU}$ is the principal submatrix; $O(N^3)$ single inverse $C^{(0)} = \tilde{P}^{-1}$ amortized across the whole block):
   $$P^{\text{SC}} = I_V + \sum_{e=(i,j)\in E} \frac{1}{X_e^2}\begin{pmatrix} Y_e^2 & -Y_e \\ -Y_e & Y_e^2\end{pmatrix}_{ij} = \operatorname{diag}_i\!\Big(1 - \sum_{e\ni i}\frac{|Y_e|}{1+|Y_e|}\Big) + B_\sigma^\top B_\sigma, \quad (B_\sigma x)_e = \sqrt{\frac{|Y_e|}{X_e^2}}(x_i - \sigma_e x_j).$$
   Here $L_\sigma^{\text{SC}} = B_\sigma^\top B_\sigma$ is the exact vertex block of `SignedLimit.generator`$(B_\sigma)^2 - I_V$, and $\tilde{P} = P^{\text{SC}} + \max(0, \epsilon_{\text{floor}} - \lambda_{\min}(P^{\text{SC}})) I_V$ clamps supercritical $d\ge 3$ graphs.
3. **Dual `Alike.metricMirror` De-biasing + Multi-Information Schur Batch Gate (PR #10 `D4`):**
   Maintain the open-slot mirror normal $s_i = (\tilde{P}_{UU}\mathbf{1}_U)_i$ in $O(\deg k)$ per commit ($s_i \leftarrow s_i - \tilde{P}_{ik}$). On $r_U = z_U / \gamma_U$:
   $$\tilde{r}_U = \Pi_{C_U}^\top(r_U) = r_U - \frac{s_U^\top r_U}{\mathbf{1}_U^\top s_U}\mathbf{1}_U = \tfrac{1}{2}\big(r_U + M_{C_U}^\top(r_U)\big).$$
   Greedily admit $k^* \in U\setminus B$ by $|\tilde{r}_k|$ subject to exact Gaussian multi-information budget $I_{\text{cum}} + \Delta I(k\mid B) \le \tau_{\text{MI}}$ (or min-$\Delta I$ for fixed batch $k$), where $\Delta I(k\mid B) = \frac{1}{2}\log(C^{(0)}_{kk}/C^{(|B|)}_{kk})$, downdating $C \leftarrow C - (Ce_{k^*})(Ce_{k^*})^\top / C_{k^*k^*}$ (persistent across all steps: zero re-inversions when $\tilde{P}=P^{\text{SC}}$).

*(Scope hygiene: `EightCurrent`'s 5D invisible $\operatorname{Sym}^2_0$ sector is NOT bolted into the gate; it serves only as the exact structural analog to Wall F1 below, where 3-XOR is globally invisible to all pairwise Schur operators.)*

## 2. Exact Theorems (Verified to Residual = 0 in `fractions.Fraction`)

At `ClockProjection.rational_quadrature` ($w=\ln 2 \Rightarrow X=4/5, Y=\pm 3/5$, Ising weights $\{2,1/2\}$) and arbitrary rational $Y_e$:
- **T1 (Signed-Cycle Holonomy Law & Local Cycle Sensor):** On any tree $T$ ($h=0$), $(P^{\text{SC}})^{-1} = C^{\text{Ising}}$ identically (`E1`). On any signed cycle $C_n$ ($h=0$) with holonomy $\Phi(C_n)=\prod_{e\in C_n} Y_e \in (-1,1)$, $P^{\text{SC}}\succ 0$ and $(P^{\text{SC}})^{-1} = \frac{1+\Phi}{1-\Phi} C^{\text{Ising}}$ entrywise (`E2`: non-uniform $C_5$, $\Phi=-4/105$, scale $101/109$). Every diagonal senses local cycle sign: $C^{\text{SC}}_{ii}<1$ (frustrated) vs $=1$ (tree) vs $>1$ (balanced) — verified on frustrated-$K_3$--bridge--balanced-$K_3$ cactus. On equal-weight frustrated $C_4$, antipodal paths cancel: $C^{\text{Ising}}_{02} = C^{\text{SC}}_{02} = 0$ ($I=0$, safe parallel commit) vs unsigned $C^{|W|}_{02} = 225/272$.
- **T2 (Conditioning-Invariant Schur & Frustration Release):** On any signed path or cycle ($h=0$), for ANY committed subset $S$ and ANY realization $x_S\in\{\pm 1\}^{|S|}$, $R^{\text{Ising}}(U\mid x_S) = R((P^{\text{SC}}_{UU})^{-1})$ identically (`E3`: non-uniform $C_5, C_6$, independent of $x_S$), and single-inversion rank-1 downdate matches direct $(P^{\text{SC}}_{UU})^{-1}$ with 0 residual. Committing $x_0$ on frustrated $K_3$ ($w=\ln 2$) releases frustration, jumping $|\rho_{12}|$ from $15/49$ to $15/34$ ($+44.1\%$, exact in both Ising and `SC-MSG`).
- **T3 (`SignedLimit` Dirac Obstruction & `Alike.metricMirror_iff` Boundary Breaking):** $B_\sigma^\top (qI) B_\sigma = L_\sigma^{\text{SC}}$ ($q=15/16$); $\det(L_{\text{bal}}(C_5))=0$ vs $\det(L_{\text{frust}}(C_5))=759375/262144>0$ (`E4`). On `Alike.cycle_five` ($w=\ln 2$), step-0 row sums are $[4]^5$ (`metricMirror == theta`, BLUE ratio $=1$); committing $x_0$ breaks symmetry to $[49/16, 4, 4, 49/16]$ (BLUE variance ratio $5989/5764 = 1.0390 > 1$, `E5`), making uniform `Alike` centering strictly suboptimal for $t\ge 1$.

## 3. Controlled Exact-Boltzmann CPU Benchmark (`neon_bench_clock_diffusion.py`)

Matched $O(N^3)$-amortized compute/state budget vs honest baselines (exact $2^N$ Boltzmann posteriors, zero MC noise in KL):

| Benchmark / Regime | `IND` | `PACT` | `Unsigned-Schur` (PR#10) | `SC-MSG` (Ours) | `Oracle-1` |
|---|---|---|---|---|---|
| **B1a** Mixed 2 Frust+1 Bal $C_4$ ($N=12$, 3 steps, $k=4$) | KL `1.5177` / E `+3.97` | `0.6764` / `+5.69` | `0.6504` / `+4.76` | **`0.3520` (-45.9%) / `+6.56`** | `0.0000` / `+7.15` |
| **B1b** 3 Frust $C_4$ ($N=12$, exact $\tau_{\text{MI}}=0.01$) | — | — | `4.00` steps / KL `0.0000` | **`2.00` steps (2.0x) / KL `0.0000`** | `12.00` / `0.0000` |
| **B3a** Permuted Loopy ($N=10,|E|=15,h\ne 0$, 4 steps) | `0.6187` / `+6.34` | `0.4331` / `+6.23` | `0.2485` / `+7.16` | **`0.1380` (-44.5%) / `+8.08`** | `0.0000` / `+7.92` |
| **B3b** Permuted Loopy (adaptive $\tau_{\text{MI}}=0.03$) | — | — | `5.60` steps / KL `0.0501` | **`4.65` (-17.0%) / `0.0409` (-18.4%)** | `10.00` / `0.0000` |

**B2 Anisotropic Radial Bias ($N=16$, $A=6$, $\gamma_i=1+i/16$, 400 trials):**
- **B2a (Correlated $C^{\text{SC}}$ noise, theo BLUE ratio `5.91x`):** Drift MSE drops from `36.0` (`IND`) / `0.12056` (`RMS_split`) / `0.08406` (`Alike_unif` & `Unsigned_mirror`) to **`0.01490` (`SC_MSG_mirror`, 5.64x vs `Alike_unif`, 8.09x vs `RMS_split`)**; $P$-metric error drops `5.805 -> 4.430` (exact optimum); frustrated-slot sign error drops `0.84% -> 0.09%` (**9.3x**). *Honest trade-off:* unweighted all-slot sign error is `4.55%` (`Alike_unif`) vs `6.50%` (`SC_MSG_mirror`), because subtracting the unweighted mean implicitly cancels the ferromagnetic cluster's own high-variance common mode (minimizing Euclidean $\|\tilde{r}-y\|_2^2$ instead of $P$-metric $\|\tilde{r}-y\|_P^2$ or global drift MSE).
- **B2b (`Alike.anisotropic` diagonal precision $4\times 10 + 12\times 1$, theo `2.52x`):** Drift MSE `0.06939` (`RMS_split`) / `0.02522` (`Alike_unif`) -> **`0.01015` (`SC_MSG_mirror`, 2.48x)**.

**B5 Pure-Python Full-Block Gate Latency (matched $O(N^3)$ amortized):**
$N=16$: `1.217` vs `1.215 ms`; $N=24$: `2.707` vs `2.653 ms`; $N=32$: `4.918` vs `5.020 ms`; $N=64$: `26.391` vs `26.709 ms` (**0% overhead vs PR #10 `Unsigned-Schur`**).

## 4. Exact Failure Boundaries (Walls F1–F4)

1. **Wall F1 — Multi-Body ($k\ge 3$) Parity (`E6`):** On three 3-XOR clauses ($N=9$), pairwise $\operatorname{Cov}=I_9$. Every pairwise Schur operator (`SC-MSG` and `Unsigned-Schur`) estimates $\Delta I = 0$ against true $\mathrm{KL}=3\ln 2 = 2.0794$ nats, collapsing to `49.7%` clause satisfaction vs `100.0%` for `Oracle-1`.
2. **Wall F2 — Supercritical $d\ge 3$ Bethe-Peierls Crossing:** On $K_4$ ($d=3$), $\lambda_{\min}(P^{\text{SC}}) = \frac{1-2\tanh w}{1+\tanh w}$ crosses $0$ at exact $w_c = \operatorname{artanh}(1/2) = 0.5493$ (`+0.505` at $w=0.20$, `0.000` at $w_c$, `-0.252` at $w=0.90$). Spectral-floor clamping preserves SPD and safely serializes ($|B|=1$), losing exact $\Delta I$ calibration past $w_c$.
3. **Wall F3 — Sign-Flip Polarity Corruption (`kernels#103` link):** On B3 loopy graphs (`Unsigned-Schur` KL `0.2485`), corrupting edge signs degrades `SC-MSG` monotonically: `0.1380` ($p=0$) $\to$ `0.1648` ($0.05$) $\to$ `0.2248` ($0.10$) $\to$ `0.2606` ($0.30$), crossing past `Unsigned-Schur` at $p_{\text{flip}}^* \approx 0.25\text{–}0.30$. Accurate negation/retraction polarity is strictly required.
4. **Wall F4 — Off-Manifold Correlation Residual ($\|\rho^{\text{SC}}-\rho^{\text{Ising}}\|_\infty$):** `0.0` (tree $h=0$, frustrated $C_5$ $h=0$, conditioned $C_5$) $\to$ `0.0392` (branched tree + 2 pinned leaves) $\to$ `0.0609` (2-cycle theta $h=0$) $\to$ `0.2532` (strong fields $|h|\approx 0.8$ on $C_5$).

## 5. Verification & Replay Receipt

- Code: `neon_bench_clock_diffusion.py` | Artifact: `neon_bench_results.json`
- Replay: `CUDA_VISIBLE_DEVICES="" python3 -I -B neon_bench_clock_diffusion.py` -> `ALL_CHECKS=PASS | RESIDUAL_PART1=0 | TOTAL_TIME=6.758s | rc=0`
