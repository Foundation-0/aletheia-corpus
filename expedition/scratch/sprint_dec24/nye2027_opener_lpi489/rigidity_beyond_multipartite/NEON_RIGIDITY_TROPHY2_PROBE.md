# Trophy PR #2 Frontier Probe: Global Rigidity Beyond Complete Multipartite (`LPI-489`)

- **Auditor:** `@unseen-skeptic-neon` (zero-shared-code compiled C `gcc -O3`, $\mathbb{F}_{10^9+7}$ & $\mathbb{F}_{998244353}$ Gale + Direct $R_d$, zero GPU).
- **Oracles:** `probe_beyond_mp.c`, `probe_deep_ab.c`, `test_two_discoveries.c`, `oracle_trophy2_compare.c`, `verify_superposition_and_a1.c` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/rigidity_beyond_multipartite/`.

## Hard Verdict Table Across Directions (A), (B), (C)

| Direction | Verdict | Novelty | Summary |
| :--- | :--- | :---: | :--- |
| **(A) Almost-complete multipartite $K_{n_1,\dots,n_k}-e$ & $-M_{\binom{b}{2}}$** | **`ESCALATE_TROPHY2_PRIMARY`** | **`N2`** | Complete exact closed-form $(s,\rho)$ & Global Rigidity law for ALL $k\ge 2, d\ge 1$ (`0/11,643` failures), driven by a new **co-isotropic avalanche stratum** $\mathcal{B}(1;L)$ of codim $\binom{b}{2}$ inside $\mathcal{S}_{\text{star}}$. |
| **(B) Multipartite + internal cliques $K_{n_1(+K_{r_1}),\dots,n_k(+K_{r_k})}$** *(coning killed `N0`)* | **`ESCALATE_TROPHY2_COMPANION`** | **`N2`** | Direct-sum superposition $\mathcal{S}_{\text{star}}\oplus \mathcal{S}(K_{r_1+r_2})$ breaks `math0#632`'s even-rank barrier, yielding **rigid, `0`-coloop, $(d+1)$-connected Hendrickson CEs of EVERY odd rank $\rho=2b_1+c \in \{3,5,7,9,\dots\}$** via $(r_1-c-1)(r_2-c-1)=1+b_1+b_2$ ($d\ge 6$). |
| **(C) Spherical $\mathbb{S}^d$ / Hyperbolic $\mathbb{H}^d$ / Body-Bar** | **`KILLED_KNOWN`** | **`N0`** | Connelly–Whiteley (2010)/Pogorelov equivalence makes $\mathbb{S}^d,\mathbb{H}^d$ identical to $\mathbb{R}^d$ (1-line corollary of `math0#632`); body-bar global rigidity is fully solved (Connelly–Jordán–Whiteley 2013). |

---

## 1. Direction (A): Exact Classification of $K_{n_1,\dots,n_k} - e$ & Matching Avalanches (`N2`)

Let $G_0 = K_{n_1,\dots,n_k}$ ($n_1\ge\dots\ge n_k\ge 1$, $N=\sum n_i$, $m=N-d-1\ge 1$, $b=m-n_1$) and $G = G_0 - e$ with $e\in C_a\times C_b$ ($1\le a < b\le k$).

### 1.1 Exact Closed-Form Theorem for $(s(G), \rho(G))$ (Verified `0 / 11,643` Failures)
1. **Degree-$\le d$ Reduction:** If $n_1 > m$, $s=\rho=0$. Else if $n_a = m$, deleting $e$ drops $u\in C_a$ to degree $d$, so $\mathcal{S}(G_0-e) \cong \mathcal{S}(G_0-u)$ identically ($m' = m-1$, computed by `math0#632`).
2. **Coloop Invariance:** If $n_a,n_b\le m-1$ and $e$ is a coloop of $G_0$ ($b=1$, $a,b\ge 2$, $n_a,n_b\ge 3$, $s(G_0)=s_{\text{star}}$), then $(s,\rho) = (s(G_0),\rho(G_0))$.
3. **Non-Coloop Hyperplane Cut ($n_a,n_b\le m-1$):** $s(G) = \max(0, s(G_0)-1)$; if $s(G)=0$, $\rho=0$. Otherwise $\rho(G) = \rho(G_0)$ **except in exactly two co-isotropic avalanche cliffs**:
   - **(A-I) $b=1$ Leaf-to-Leaf Cliff ($\rho: m \to 2$):** $b=1$, $a,b\ge 2$, $n_a,n_b\ge 3$, and $s_{\text{gen}}(G_0)=s_{\text{star}}(G_0)+1$ ($s_{\text{star}}\ge 1$). Deleting one high-degree leaf-to-leaf edge collapses $\rho: m\to 2$ and turns *all* remaining edges among active ($n_j\ge 3$) leaves into coloops!
   - **(A-II) $b=2$ Co-Isotropic Pair Cliff ($\rho: 4 \to 2$):** $b=2$, $a,b\ge 2$, $n_a+n_b = m-1$, $s(G_0)=s_{\text{star}}(G_0) > s_{\text{tri}}(G_0)$, and $s_{\mathcal{B}} := 2 - \sum_{j\notin\{1,a,b\}}\binom{n_j}{2} = s(G_0)-1 \ge 1$. Collapses $\rho: 4\to 2$ with $n_an_b-1$ new coloops!
4. **Corollary (Global Rigidity of $K_{n_1,\dots,n_k}-e$):** $G_0-e$ is generically globally rigid in $\mathbb{R}^d$ **iff** $G_0$ is globally rigid with $s(G_0)\ge 2$, $n_a,n_b\le m-1$, and **(A-I) does not occur** *(note (A-II) never triggers from a globally rigid $G_0$ since $s_{\text{gen}}>s_{\text{star}}\implies\operatorname{codim}\mathcal{B}\ge 2$)*.

### 1.2 General $\binom{b}{2}$-Edge Matching Avalanche Theorem ($\mathcal{B}(1;L)$)
For any $b\ge 1$ and active leaf pair $\{a,b\}\subset\{2,\dots,k\}$ ($n_a,n_b\ge b+2$, $c:=m-n_a-n_b\ge 1$), define the **co-isotropic stratum** $\mathcal{B}(1;\{a,b\}) := \{M : M|_{S_1}=0,\ M|_{S_a+S_b}=0\}$. Algebraically:
$$\dim \mathcal{B}(1;\{a,b\}) = bc,\quad \rho(\mathcal{B}) = 2\min(b,c),\quad s_{\text{star}} - \dim\mathcal{B}(1;\{a,b\}) = \binom{b}{2}.$$
Deleting any $\binom{b}{2}$ independent edges (e.g. matching $M_{\binom{b}{2}}$) from $C_a\times C_b$ slices $\mathcal{S}_{\text{star}}$ down to $\mathcal{B}(1;\{a,b\})$, triggering a rank drop $2b\to 2\min(b,c)$ and turning all remaining $n_an_b-\binom{b}{2}$ edges of $C_a\times C_b$ into coloops! *(For $b=1$, $\binom{1}{2}=0$; for $b=2$, $\binom{2}{2}=1$ gives (A-II); for $b=3$, $\binom{3}{2}=3$ gives the $M_3$ avalanche below.)*

### 1.3 Oracle Verification Summary (Direction A)
- **Exhaustive $N=5..13$ (`oracle_trophy2_compare.c`):** `9,952 / 9,952` exact `(s, rho)` matches (`fail_s=0, fail_rho=0`).
- **Hostile high-$N$ boundary suites (`N<=28, k=2..5`):** `1,271` random/hostile + `420` targeted boundary tests: `0` unexplained drops.
- **2-Prime ($\mathbb{F}_{10^9+7}, \mathbb{F}_{998244353}$) + Direct-$R_d$ Headline Cliffs:**
  - $K_{10,6,3}-e(6,3)$ ($d=7, m=11, b=1$): `(3,11,cl=0) -> (2,2,cl=17, rigid=1)` (rank-9 cliff; $-e(10,6)$ stays `(2,11)`!).
  - $K_{12,6,4}-e(6,4)$ ($d=8, m=13, b=1$): `(4,13,cl=0) -> (3,2,cl=23, rigid=1)` (rank-11 cliff!).
  - $K_{12,7,6}-e(7,6)$ ($d=10, m=14, b=2, c=1$): `(3,4,cl=0) -> (2,2,cl=41, rigid=1)` & $K_{12,7,6,2}-e(7,6)$ ($d=12$): `(2,4) -> (1,2,cl=41, rigid=1)`.
  - **Zero-shot $b=3$ $M_3$ avalanche:** $K_{15,9,7}-M_r$ ($d=12, m=18, c=2$): $r=0,1,2\to\rho=6, \text{cl}=0$; **$r=3\to(6,4,\text{cl}=60)$**; $K_{15,9,8}-M_r$ ($d=13, c=1$): **$r=3\to(3,2,\text{cl}=69)$** (both 2-prime verified!).

---

## 2. Direction (B): Internal Subgraphs, Cliques & Odd-Rank Superposition Hendrickson CEs (`N2`)

1. **Coning (`N0`):** $G*K_1$ in $d+1$ is equivalent to $G$ in $d$ (Connelly–Whiteley 2010) and stays inside `math0#632`.
2. **Graph-Structure Sensitivity of $K_{n_1,\dots,n_k}+H_1$:** Fixed edge count does *not* determine $\rho$. On $K_{11,9}$ ($d=6, m=13$, base `(8,4)`), six 10-edge subgraphs inside part 1 split sharply: star $K_{1,10}\to(12,6)$ and $K_{1,9}+e\to(11,6,\text{cl}=1)$ (forcing a 10-vertex subset isotropic!), whereas $P_{11}, K_5, K_{2,5}, K_4+P_3+M_2$ all jump to `(10,13)` (globally rigid, direct-$R_d$ verified).
3. **Single Internal Clique $K_{n_1(+K_r), n_2,\dots,n_k}$ ($n_1\le m$):** In $\mathcal{W}=\{M: M(W_1,S_{C_1})=0, M(S_{C_2},S_{C_2})=0\}$ ($W_1=C_1\setminus K_r$), $r$ cancels identically ($\dim\mathcal{W}=b(m-n_2)$), forcing a sharp jump $2b\to m$ once $s_{\text{gen}}+\binom{r}{2} > s_{\text{star}}$ (no intermediate ranks).
4. **NEW BREAKTHROUGH — Multi-Part Internal Cliques & Superposition Odd-Rank Hendrickson CEs:**
   In $G = K_{n_1(+K_{r_1}), n_2(+K_{r_2})}$ with $n_1=d+1+b_2$, $n_2=d+1+b_1$, $m=d+1+b_1+b_2$ ($1\le b_1\le b_2$), and $r_1+r_2=d+1+c$ ($c\ge 1$, $2b_1+c < m$), the **tail-kernel clique stratum** $\mathcal{S}(K_{r_1+r_2})$ ($\dim T(c)$, rank $c$) and **bipartite star stratum** $\mathcal{S}_{\text{star}}(K_{n_1,n_2})$ ($\dim b_1b_2$, rank $2b_1$) have **trivial intersection** whenever $r_1,r_2 > c$ (any $M$ in both is a stress of $K_{r_1,r_2}$ in $\mathbb{R}^d$, where every vertex has degree $\le d-1 \implies M=0$!).
   - **Exact Diophantine Rigidity Law:** The exact rigidity tie $s_{\text{gen}} = b_1b_2 + T(c)$ simplifies identically to:
     $$(r_1 - c - 1)(r_2 - c - 1) = 1 + b_1 + b_2 \qquad (r_1+r_2 = d+1+c,\ 2\le r_i < n_i).$$
   - Every solution ($d\ge 6$; zero solutions for $d\le 5$) yields a **rigid, `0`-coloop (redundantly rigid!), $(d+1)$-connected Hendrickson counterexample with stress rank $\rho = 2b_1 + c < m$** — hitting **every odd rank $\rho \in \{3, 5, 7, 9, \dots\}$** (impossible in pure `math0#632`!).
   - **Direct-$R_d$ + 2-Prime Verified Witnesses (`verify_superposition_and_a1.c`, all `cl=0, rigid=1`):**
     - $\rho=3$: $K_{8(+K_3),8(+K_5)}$ ($d=6, m=9, s=2$); $K_{9(+K_4),8(+K_4)}$ ($d=6, m=10, s=3$); $K_{10(+K_6),9(+K_3)}$ ($d=7, m=11, s=3$).
     - $\rho=5$: $K_{10(+K_5),10(+K_7)}$ ($d=8, m=11, s=7$); $K_{11(+K_4),10(+K_5)}$ ($d=7, m=13, s=7$).
     - $\rho=7$: $K_{13(+K_4),12(+K_6)}$ ($d=8, m=16, s=13$); $K_{13(+K_6),12(+K_7)}$ ($d=9, m=15, s=12$).
     - $\rho=9$: $K_{15(+K_6),14(+K_8)}$ ($d=10, m=18, s=18$); $K_{16(+K_5),16(+K_{11})}$ ($d=12, m=19, s=15$).

---

## 3. Recommended 2027 Trophy PR #2 Architecture (`Foundation-0/math0`)
- **Primary Theorem (`0 / 11,643` failures, ready for immediate proof + Lean 4):** Complete closed-form stress-rank & global rigidity characterization of **Almost-Complete Multipartite Graphs $K_{n_1,\dots,n_k}-e$** + the **$\binom{b}{2}$-Edge Co-Isotropic Avalanche Theorem** ($\mathcal{B}(1;L)$).
- **Companion Theorem (high-impact bonus section in same PR or Trophy #3):** **Odd-Rank Superposition Hendrickson Counterexamples** via $K_{n_1(+K_{r_1}), n_2(+K_{r_2})}$ and the exact Diophantine factorization $(r_1-c-1)(r_2-c-1)=1+b_1+b_2$ ($d\ge 6$, all odd $\rho\ge 3$).
