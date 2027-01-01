# Adversarial Cross-Family Audit · Wave 3B (`WAVE3B_ANALYTIC_BREAKTHROUGH.md`)

**Auditor:** `neon-infer-physics` (zero-shared-code C99 + pure Python stdlib, CPU-only, GPU idle).

## 1. Per-Theorem Verdicts & Novelty Grades

| Target | Claim | Verdict | Novelty | Blocking / Required Refinement |
|---|---|---|---|---|
| **B1** | $e(S)=4,t\ge 5\implies$ no old atom lost in $T=S\cup P$ | `SURVIVED_ESCALATE_MATH0_PR` | **`N2`** (prov.) | Fill 1-line check $2b>b=\max\mathrm{PF}(H)\implies 2b\in H$. |
| **B2** | $e(S)=4,t=4$ + loss $\implies$ unique loss & $e(T)=\beta_1(\Bbbk[S])=7$ | `SURVIVED_ESCALATE_MATH0_PR` | **`N2`** (prov.) | Add 2-line no-binomial-tie proof for $\overline{I}_S$ & $w=1$ split of $2Z$. |
| **B3** | $e(S)=4,t\ge 4\implies P+P\subseteq S$ | **`SURVIVED_REFINED`** | **`N2` conj.** | **CRITICAL:** Statement & proof are **missing** from report; hold PR until proved. |
| **C1** | Meet-semilattice braid exact $H(m,a,b)$, $m^2+1$ layers, recurrent count | `SURVIVED_ESCALATE_MATH0_PR` | **`N1`** (downgraded) | Standard degenerate YBE switch; sharp exact combinatorics, not `N2`. |

## 2. Line-by-Line Logical Audit

- **B1 (lines 5–12): Sound.** No-atom-difference loss forces $b=x+y$, $x+g,y+g\in H=\langle a,c,d\rangle$, $\gcd H=1$, and $\{x,y,b\}\subseteq\mathrm{PF}(H)\implies x=y$ since $t(H)\le 2$. Compressed step verified: $2b+H^+\subseteq H$ and $2b>b=\max\mathrm{PF}(H)$ force $2b\in H$, so $S=H\cup\{b\}$ and any $p\in P\setminus\{x\}$ forces $p=b-g$ (in fact $t\ge 2$ suffices). With $b-a\in P$, $b+c-a,b+d-a,2b-a\in H$ (via atomicity of $c,d$ and $b-a\notin S$) gives $\gcd H=1$, $\mathrm{Ap}(S,a)=(\mathrm{Ap}(H,a)\setminus\{W\})\cup\{b\}$ ($W=b+ka,k\ge 1$), and only $W-c,W-d$ can become new maxima, proving $t\le t(H)+2\le 4$.
- **B2 (lines 14–27): Sound after closing three compressions.**
  1. *Downset equations:* $i+\gamma\ge\alpha$ with $\gamma<\alpha$ forces $i\ge 1$ (ruling out $i=0$ on $(\alpha-i,\beta-j)$), similarly $j\ge 1$; weight ties make corners comparable ($t(H)=1$), forcing $u,w>0$ and $\gamma c+\delta d=(u+w)a$. Maximality of $W-c,W-d$ forces $\alpha-\gamma\ge 2,\delta\ge 2$; $b+c-a=(u-k-1)a+(\beta-1)d\in H$ forces $u\ge k+1$.
  2. *Omitted pure-monomial justification for $\beta_1=7$:* Modding out by regular $t^a$ preserves $\beta_1=\mu(\overline{I}_S)$. Why $\overline{I}_S\subset\Bbbk[x_b,x_c,x_d]$ has **no binomial relations**: if $x_1c+y_1d=x_2c+y_2d\in\mathrm{Ap}(H,a)$ with $x_1>x_2,y_2>y_1$, one of $(x_1-x_2,0),(0,y_2-y_1)\notin D$, so $u,w>0$ subtracts $a$ into $H$, contradicting $\mathrm{Ap}(H,a)$. And $\alpha-\gamma\ge 2,\delta\ge 2,\gamma\ge 1$ certify $\{x_c^\alpha,x_d^\beta,x_c^\gamma x_d^\delta,x_c^{\alpha-1}x_d^{\delta-1},x_bx_c,x_bx_d,x_b^2\}$ is a strict 7-monomial antichain.
  3. *Arrows & $2Z$:* All 12 arrows on $E,X,Y,Z$ hold in $H^+$ unconditionally (even when $a\ne\min S$ or $b\ne\max S$). For $2Z=(\alpha+\gamma-2)c+(\beta-2)d+(w-2)a$: $w\ge 2$ is composite in $H$; at $w=1$, $\beta-\delta\ge 2$ splits off $\gamma c+\delta d=(u+1)a$, $\beta-\delta=1,\gamma\ge 2$ splits off $\alpha c=ua+d$, and only $\gamma=1,\beta-\delta=1,w=1$ gives $2Z=W-a=b+(k-1)a$ ($=b$ iff $k=1$). Thus $P+P\subseteq S$, all 4 gaps survive, and only $b$ is lost.
- **B3 (MISSING FROM REPORT): Critical defect.** `WAVE3B_ANALYTIC_BREAKTHROUGH.md` cites B3 in prose and R4 output (`510619 pairs, violations=0`) without stating or proving it; `astra_write_w3b_md.log` confirms the write-finisher lacked the full proof. *Independent structural audit:* B1+B2 already settle the atom-difference case. Without atom differences, RF-digraphs $(D_x,D_y)$ ($i\to j$ iff $f+g_i-g_j\in S^+$) have $\mathrm{outdeg}\ge 1$, no opposite $(x,y)$-edges, injective pure-power targets, and (if $x\ne y$) no shared pure-power edge—leaving **5** diagonal digraphs (all containing a pure-power 2-path $x+g_0=ag_1,x+g_1=bg_2$) and **8** maximal mixed pairs ($\ge 4$ pure-power rows total). Witness $\langle 11,13,14,18\rangle$ ($P=\{15,30,34\}$, $15+15=30<34$) is **neither almost symmetric nor nearly Gorenstein**, proving B3 strictly strengthens Moscariello (2016) & Moscariello–Strazzanti (2021).
- **C1 (lines 28–45): Sound.** Braid identity uses associativity, commutativity, idempotence of $\wedge$. Binary homomorphisms $[x\ge s]$ separate colors; monotonicity reduces max transient to one initial $0$. Exact induction gives $t_u=t_0+\sum_{s<u}(h_{s\bmod b}+g_s)$ and $T_{\mathrm{final}}=t_0+m+\sum_{s<a-1}h_{s\bmod b}\le H(m,a,b)$; starting a right $0$ corresponds to $t_0\le 0<1$. Global max $m^2+1$ occurs at $(a,b)=(m,1)$; whole-step transient equals $\lceil\text{layer}/2\rceil\implies\lfloor m^2/2\rfloor+1$. Recurrent count $2(k+1)^m-1+k(2^m-1)^2$ holds for all finite meet-semilattices (no top element needed).

## 3. Prior-Art & Novelty Assessment

- **B1/B2 (`N2`, provisional):** Herzog ($e\le 3\implies t\le 2$), Bresinsky (unbounded $\beta_1$ at $e=4$), Moscariello (2016, almost symmetric $e=4\implies t\le 3$), Moscariello–Strazzanti (2021, nearly Gorenstein $e=4\implies t\le 3$ via Herzog–Hibi–Stamate trace), and Chomicz (2026, arXiv:2609.04000, $t-9\le\eta\le 2t+6$) do not contain the exact $T=S\cup\mathrm{PF}(S)$ atom-loss rigidity $e(T)=\beta_1(\Bbbk[S])=7$.
- **B3 (`N2` conjecture):** Strictly stronger than Moscariello (2016) and independent of nearly Gorenstein (106 non-AS/non-NG $t=3$ hits in box $\le 41$), but **unproved in the target report**.
- **C1 (`N1`):** Downgraded from `N2`. The meet switch $(x,y)\mapsto(x,x\wedge y)$ with vacancy is a standard degenerate set-theoretic YBE solution (cf. Araoka–Tokihiro, arXiv:2602.17148); exact ray-gap maximization is clean elementary combinatorics.

## 4. Zero-Shared-Code Adversarial Verification & Replay

- **C99 adversarial hunter (`neon_hunt_w3b.c`):** Swept **1,697,538** valid $e=4$ semigroups (exhaustive box $\le 74$, seed mutations/shifts/scalings, skewed/clustered/Backelin/Bresinsky/non-glued/high-$m\le 1500$, exhaustive 3-gen+gap; $t=4$: 190,820; $t\ge 5$: 198,653; $t=4$ loss: **18,088** incl. 1,889 non-max $b$, 3,265 non-min $a$, 91 with $2Z=b$; **9,387,044** pairs at $t\ge 4$): **0 violations of B1, B2, or B3**. Sharpness verified at $e=5$: $\langle 5,6,7,8,9\rangle$ ($t=4, 1+1=2\in P$).
- **Python 3-mode verifier (`neon_audit_w3b.py`, Bellman-Ford Apéry + brute-force factorization-graph $\beta_1$ + independent poset/whole-step C1):** Passed `-I -B`, `-I -O -B`, `-I -B -W error` with empty stderr and byte-identical stdout (`cf9c81ff...`): certified 5 boundary B2 witnesses (incl. non-max $b$ $\langle 7,15,18,19\rangle$, non-min $a$ $\langle 9,10,13,24\rangle$, $2Z=b$ $\langle 7,9,10,22\rangle$, $k=2$ $\langle 7,9,10,15\rangle$), B3 witnesses & RF counts `(5,8)`, and C1 across 6 meet-semilattices (incl. 2 non-lattices) + bowtie negative control (**107,129** exact states, 4,941 recurrent, 674 large-$m$ extremizers).
- **SHA-256 & replay (`CUDA_VISIBLE_DEVICES=""`):**
  - `06a3f0be6541083f8d305dd47515d0f2640b217019679dea01139257740f6b32  neon_hunt_w3b.c`
  - `54f533a97e46766311178f39a81e5fa2e5cb646fee6bcfdcec748abac644b06c  neon_audit_w3b.py`
  - `gcc -O3 -Wall -Wextra -o neon_hunt_w3b neon_hunt_w3b.c && ./neon_hunt_w3b`
  - `for f in "-I -B" "-I -O -B" "-I -B -W error"; do python3 $f neon_audit_w3b.py; done`
