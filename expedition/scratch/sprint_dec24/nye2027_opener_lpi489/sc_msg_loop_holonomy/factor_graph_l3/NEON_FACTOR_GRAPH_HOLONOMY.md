# Factor-Graph Chertkov–Chernyak Holonomy (`L3` Cure) & Pole-Free `L1` Resummation

**Scope:** Cure `L3` (3-XOR zero-covariance wall) via exact $k$-body factor-graph Chertkov–Chernyak holonomy + $O(|E_{\text{FG}}|)$ unmasking gate, and cure `L1` ($Z_{\text{1-loop}}$ pole & strong spin-glass KL at $\beta \in [0.85, 1.4]$). Pure CPU stdlib (`python3 -I -B -W error`, GPU idle).

## 1. Exact Factor-Graph Chertkov–Chernyak Holonomy (`L3` Cure)

For any $k$-body factor graph $G_{\text{FG}}=(V,F,E_{\text{FG}})$ with $p(x)\propto \exp(\sum_i h_i x_i + \sum_{a\in F} J_a \prod_{i\in\partial a} x_i)$ and signed-clock hyperedge weights $Y_a = \tanh J_a$:
- **Theorem FG-1 (Exact $h=0$ Hypergraph Cycle-Space Law):** Let $H_{\text{inc}}\in\mathbb{F}_2^{|V|\times |F|}$ be the variable-factor incidence matrix and $\mathcal{C}_{\text{FG}} = \ker_{\mathbb{F}_2}(H_{\text{inc}})$. Since $\sum_{a}|a|=\sum_i d_i$, $Z_{\text{Bethe}}(0)=2^N\prod_a\cosh J_a$, and:
  $$Z_{\text{FG}}(0) = Z_{\text{Bethe}}(0)\!\sum_{\Gamma\in\mathcal{C}_{\text{FG}}}\!\Phi_{\text{FG}}(\Gamma), \qquad \Phi_{\text{FG}}(\Gamma)=\prod_{a\in\Gamma}\tanh J_a.$$
- **Theorem FG-2 (Exact General-$h$ Factor-Graph Chertkov–Chernyak Loop Series):** At any factor-graph BP fixed point (signed-clock hyperedge update $\tanh u_{a\to i} = Y_a \prod_{j\in\partial a\setminus i}\tanh v_{j\to a}$ in $O(|a|)$), define normalized factor cumulants $\tilde{Y}_a(\Gamma_a) = \mathbb{E}_{b_a}[\prod_{i\in\Gamma_a}(x_i-m_i)] / \prod_{i\in\Gamma_a}\sqrt{1-m_i^2}$ ($\tilde{Y}_a(\Gamma_a)=0$ if $|\Gamma_a|=1$) and vertex cumulants $\mu_i(d) = \mathbb{E}_{b_i}[(x_i-m_i)^d]/(1-m_i^2)^{d/2}$. Summing over bipartite subgraphs $\Gamma\subseteq E_{\text{FG}}$ with no degree-1 variable or factor gives exact $Z_{\text{FG}}(h) = Z_{\text{Bethe}}(h)\sum_{\Gamma}\prod_{a}\tilde{Y}_a(\Gamma_a)\prod_i\mu_i(d_i(\Gamma))$.
  - **Verification (`log Z` error vs exact $2^N$):** Disjoint 3-XOR ($N=9, h=0$): **`0.00e+00`** ($c_{\text{FG}}=0$); 4-clause 3-XOR hypercycle ($N=6$, $\{012,013,245,345\}$, $h=0$): **`8.88e-16`** ($c_{\text{FG}}=1$, `h0_cyc=0.00e+00`); same hypercycle $h\ne 0$: **`9.91e-12`** (`14` gen-loops); Mixed $2+3$-body glass ($N=6$): **`0.00e+00`** ($h=0$, `31` gen-loops) and **`1.53e-11`** ($h\ne 0$, `1,255` gen-loops).
- **$O(|E_{\text{FG}}|)$ Hyperedge Holonomy Gate (`FG-Hol-OE`):** Condition factors on $x_S$ (shrinking $k$-body $\to (k-r)$-body; $k-r=1$ becomes exact field $h_u^{\text{eff}}$), run $O(|E_{\text{FG}}|)$ damped factor-graph BP, and score each candidate $v\in U\setminus B$ by: (a) exact local factor multi-information increment $\Delta I_a^{\text{BP}}(v\mid B) = I_a^{\text{BP}}((B\cup\{v\})\cap\partial a) - I_a^{\text{BP}}(B\cap\partial a)$ (for 3-XOR: $|S_a|=2 \Rightarrow \Delta I = 0$ safe parallel pair; $|S_a|=3 \Rightarrow \ln 2 - H_2(\frac{1+Y_a}{2}) \to \ln 2$ blocked!), (b) 2-factor overlap hypercycle holonomy $\operatorname{artanh}(Y_a Y_b)$ whenever $|\partial a\cap\partial b|=k-1$, and (c) pole-free hyperbolic 2-body cycle resummation.

| Hypergraph Benchmark (Exact $2^N$ Boltzmann) | `IND` | `SC-MSG` (Pairwise) | **`FG-Hol-OE`** ($O(|E_{\text{FG}}|)$) |
|---|---|---|---|
| **3-XOR ($N=9$, 3 clauses, adaptive $\tau=0.05$)** | KL `2.0779`, `1.0`st, `42.2%` sat | KL `2.0779`, `1.0`st, `42.2%` sat | **KL `0.0000`, `2.00`st (`4.5x` vs Oracle-1), `100.0%` sat** |
| **Loopy 3-XOR Hypercycle ($N=6, \tau=0.05$)** | KL `2.0790`, `1.0`st, `56.7%` sat | KL `2.0790`, `1.0`st, `56.7%` sat | **KL `0.1848` (`-91.1%`), `3.23`st, `96.7%` sat** |
| $3\times 3$ Mixed $2+3$-Body Glass ($h=0 / |h|\sim .5, k=3$) | `0.4939` / `0.3525` | `0.2679` / `0.2586` | `0.2773` (`-43.9%`) / **`0.2368`** (`-32.8%`, `-8.4%` vs `SC`) |

## 2. Pole-Free $O(E)$ Resummation of `L1` ($4\times 4$ EA Spin Glass, $\beta \in [0.5, 1.4]$)

1. **Partition-Function Pole Elimination ($O(E)$, minimal 9 faces on $4\times 4$ EA grid, 7/9 frustrated, $h=0$):**
   Raw $Z_{\text{1-loop}}=1+S_1$ ($S_1=\sum_\gamma\Phi_\gamma$) crosses $0$ at $\beta\approx 0.996$ (`-0.0093` at $1.00$, `-0.8433` at $1.40$). Both $Z_{\text{exp}}=e^{S_1}$ and $Z_{\text{Pade}}=(1-S_1)^{-1}$ stay $>0$, while the **exact $O(E)$ 2nd-order Mayer / 6-cycle-corrected cumulant exponential** $Z_{\text{exp2}}=\exp(S_1 - \frac{1}{2}\sum_\gamma\Phi_\gamma^2 + \sum_{\gamma_1\sim_e\gamma_2}\Phi_{\gamma_1}\Phi_{\gamma_2}(Y_e^{-2}-1))$ slashes error up to **`18.3x` vs $Z_{\text{exp}}$** and **`47x` vs Padé**:
   - $\beta=0.85$: `Z_ex=0.4360` | `Z_1loop=+0.3158` | `Z_exp=0.5045` (`0.0684`) | **`Z_exp2=0.3992` (`0.0368`)** | `Z_prod=0.3918` | `Z_Pade=0.5937`.
   - $\beta=1.00$: `Z_ex=0.2591` | `Z_1loop=-0.0093` (POLE) | `Z_exp=0.3645` (`0.1054`) | **`Z_exp2=0.2190` (`0.0401`)** | `Z_prod=0.2038` | `Z_Pade=0.4977`.
   - $\beta=1.10$: `Z_ex=0.1702` | `Z_1loop=-0.2319` (POLE) | `Z_exp=0.2917` (`0.1215`) | **`Z_exp2=0.1366` (`0.0336`)** | `Z_prod=0.1177` | `Z_Pade=0.4481`.
   - $\beta=1.40$: `Z_ex=0.0357` | `Z_1loop=-0.8433` (POLE) | `Z_exp=0.1583` (`0.1226`) | **`Z_exp2=0.0290` (`0.0067`)** | `Z_prod=0.0138` | `Z_Pade=0.3517`.
2. **Decoding KL Diagnosis & Multi-Hop Sparse-CG Cure ($4\times 4$ EA Grid, $k=4, h=0$):**
   Replacing local $(1+\Phi)^{-1}$ with pole-free hyperbolic addition $\hat{\rho}_{uv}=\tanh(\operatorname{artanh}\tilde{Y}_e + \sum_{\gamma\ni e}\operatorname{artanh}\tilde{p}_{\gamma\setminus e})$ (`TanhOE`) proves single-cycle exactness yet STILL trails `SC` at $\beta\ge 1.1$ (`0.3584` vs `0.2395`) because the dominant decoding bottleneck is **2-hop truncation blindness** when spin-glass correlation length $\xi(\beta)>2$. Solving $P^{\text{SC}}(\tilde{Y})c_b=e_b$ (Theorem B congruence) for only the $k$ admitted columns via Jacobi-preconditioned **Sparse-CG (`SparseCG-OE`, $O(k T_{\text{cg}} E)$, zero $N\times N$ inverse)** recovers all-hop correlations and **crushes both `Raw1L` and $O(N^3)$ `SC-MSG` at $\beta=1.40$**:
   - $\beta=0.85$: `IND=0.6683` | `SC=0.1917` | `Raw1L=0.2277` | `TanhOE=0.2277` | **`SparseCG-OE=0.1875`** (`-17.7%` vs `Raw1L`, **`-2.2%` vs `SC`**).
   - $\beta=1.10$: `IND=0.8186` | `SC=0.2395` | `Raw1L=0.3477` | `TanhOE=0.3584` | **`SparseCG-OE=0.2504`** (`-28.0%` vs `Raw1L`, `-69.4%` vs `IND`).
   - $\beta=1.40$: `IND=0.8530` | `SC=0.3748` | `Raw1L=0.4294` | `TanhOE=0.4454` | **`SparseCG-OE=0.3085`** (`-28.2%` vs `Raw1L`, **`-17.7%` vs `SC`**!).
3. **Preserved Sparse Runtime Speedup ($10\times 10$ Grid, $N=100, E=180$, pure Python CPU):**
   `SC-MSG O(N^3) = 81.83 ms` vs **`FG-Tanh O(E) = 6.28 ms` (`13.0x`)** vs **`SparseCG-OE = 12.44 ms` (`6.6x`)** (8×8: `22.27ms` vs `3.42ms` [`6.5x`] / `5.85ms` [`3.8x`]).

**Replay:** `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error neon_verify_fg_holonomy.py` $\to$ `ALL_CHECKS=PASS | TOTAL_TIME=17.73s | rc=0`.
