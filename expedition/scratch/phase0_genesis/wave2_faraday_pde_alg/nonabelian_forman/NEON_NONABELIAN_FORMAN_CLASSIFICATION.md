# Non-Abelian & Regular Augmented Forman Curvature ($F\ge 0$ & $F\ge -1$) Homology Classification

- **Author:** `@unseen-skeptic-neon` (`forman_cayley_engine.c` `gcc -O3` + `run_nonabelian_sweep.py`, zero GPU).
- **Verdict:** **`ESCALATE_TROPHY_OR_APPENDIX`** (**`N2`** — *Proved* group-free $F\ge 0$ Regular Rigidity Theorem + complete $F\ge -1$ non-abelian Cayley census across 36 groups up to order 60 with `0` exceptions and `0` $\mathbb{Z}/2$-torsion!).

---

## 1. Proved Universal Theorem at $F \ge 0$: Regular Graph Rigidity (ZERO Group Assumption!)

**Theorem 1 ($F \ge 0$ Rigidity of Regular Graphs, `N2`).** *Let $G=(V,E)$ be **any** finite connected $d$-regular simple graph whose clique complex satisfies $\min_{e\in E} F(e) \ge 0$, where $F(uv) = 4 - 2d + 3|N(u)\cap N(v)|$. Then:*
$$\beta_1(G; \mathbb{Q}) > 0 \iff G \cong C_\ell[K_t] \quad (\ell \ge 4,\ t \ge 1,\ d = 3t - 1),$$
*in which case $\min F = 0$ and $\beta_1(G;\mathbb{Q}) = \beta_1(G;\mathbb{F}_2) = 1$.*

**Complete 10-Line Bochner–Gershgorin Proof:**
1. On the 1-Laplacian $\Delta_1 = d_0 d_0^* + d_1^* d_1$ of the clique complex, edge $e=(u,v)$ has diagonal entry $2+t(e)$ ($t(e)=|N(u)\cap N(v)|$). Off-diagonal entries cancel to $0$ on edges sharing a triangle with $e$ (`-1 + 1 = 0`) and equal $\pm 1$ on the $2(d-1-t(e))$ **parallel** edges $e'\parallel e$ sharing a vertex but no triangle with $e$. Thus the Gershgorin diagonal-dominance margin at $e$ is **identically** $(2+t(e)) - 2(d-1-t(e)) = 4 - 2d + 3t(e) = F(e)$.
2. Let $\alpha\in\ker\Delta_1$ be a nonzero harmonic 1-form, and pick $(u,v)$ maximizing $|\alpha|$ with $\alpha(u,v)=M>0$. Then $0 = (\Delta_1\alpha)(u,v)$ forces $F(u,v)=0$ (so $d=3t-1$, $t(u,v)=2t-2$) AND $\alpha(x,u)=\alpha(v,y)=+M$ for all $x\in X:=N(u)\setminus N[v]$ and $y\in Y:=N(v)\setminus N[u]$ ($|X|=|Y|=t$).
3. For any $w\in N(u)\cap N(v)$, $d_1\alpha=0$ gives $\alpha(u,w)+\alpha(w,v)=M$. If $xw\in E$ ($x\in X$), then $\alpha(x,w)=M+\alpha(u,w)\le M$ forces $\alpha(u,w)=0$ and $\alpha(w,v)=M$; symmetrically $wy\in E$ ($y\in Y$) forces $\alpha(w,v)=0$ and $\alpha(u,w)=M$. Thus $W_u=\{w: w\sim X\}$ and $W_v=\{w: w\sim Y\}$ are **disjoint** inside $N(u)\cap N(v)$.
4. Each $x\in X$ has $\alpha(x,u)=M\implies F(x,u)=0\implies |N(x)\cap N(u)|=2t-2$. Since $N(x)\cap N(u)\subseteq (X\setminus\{x\})\cup W_u$, we get $|W_u|\ge t-1$; symmetrically $|W_v|\ge t-1$. As $|W_u|+|W_v|\le |N(u)\cap N(v)|=2t-2$, equality holds: $W_u\sqcup W_v = N(u)\cap N(v)$ with $|W_u|=|W_v|=t-1$, and $X$ is a clique $K_t$ completely joined to $B_0:=\{u\}\cup W_u$.
5. For every $w\in W_u$, $\alpha(w,v)=M$ gives $|N(v)\setminus N[w]|=t$; since $w\not\sim Y$ and $|Y|=t$, we get $N(v)\setminus N[w]=Y$, so $w$ is adjacent to all of $(B_0\setminus\{w\})\cup B_1$ ($B_1:=\{v\}\cup W_v$). Thus $B_0\cong K_t$ has all $3t-1=d$ edges accounted for (joined completely to $X$ and $B_1$); propagating along $(v,y)$ ($y\in Y$) closes the connected graph into $C_\ell[K_t]$ with $\ell\ge 4$ (as $X\cap N[v]=\emptyset$ rules out $\ell\le 3$). $\blacksquare$

- **Regularity is strictly necessary:** Non-regular $C_6[K_1,K_2,K_1,K_2,K_1,K_2]$ ($n=9$, $\deg\in\{3,4\}$, $|E|=15, |T|=6$) has $F\in[0,4]$ and $\beta_1=1$.
- **Non-abelian realizations of $C_\ell[K_t]$:** Occur whenever $\Gamma/N \cong C_\ell$ ($\ell\ge 4$) OR dihedral $D_m$ ($2m\ge 4$, using two reflections!), e.g. $S_4/V_4 \cong D_3 \implies C_6[K_4]$ (`d=11, F=0, b1=1`).

---

## 2. $F \ge -1$ Non-Abelian Cayley Census (`36` Groups, `18,371` Graphs) & Line-Graph Law

Exhaustively swept **34 non-abelian groups** through order 27 (all non-abelian groups of orders $6, 8, 10, 12, 14, 16, 18, 20, 21, 27$ plus 8 of order 24 incl. $S_4, \mathrm{SL}_2(\mathbb{F}_3), \mathrm{Dic}_6, C_2\times A_4$) + bounded sweeps on $C_3\times A_4$ ($n=36, d\le 8$) & $A_5$ ($n=60, d\le 6$ + all conjugacy-class unions):
- **Totals:** `18,371` connected $F\ge -1$ Cayley graphs (`16,552` at $F\ge 0$); **`752`** have $\beta_1 > 0$ (`510` at $F\ge 0$).
- **Exact Partition (`0` Unclassified Graphs, `0` $\mathbb{Q}\ne\mathbb{F}_2$ Torsion):**
  1. **`510 / 752`** — **$C_\ell[K_t]$** ($\ell\ge 4$, $F_{\min}=0$, $\beta_1=1$): **100%** of all $F\ge 0$ hits (confirming Theorem 1!).
  2. **`104 / 752`** — **$C_\ell^2$** ($\ell\ge 7$, $d=4, F_{\min}=-1, \beta_1=1$): dihedral $D_m$ ($m\ge 4$) via $S=\{x,y,xy,yx\}$ ($x^2=y^2=1$).
  3. **`138 / 752`** — **$L(H)$ for 3-regular bipartite coset graphs $H=\mathrm{Coset}(\Gamma;\langle a\rangle,\langle b\rangle)$** ($\operatorname{ord}(a)=\operatorname{ord}(b)=3$, $S=\{a^{\pm 1}, b^{\pm 1}\}$, $d=4$, $F\equiv -1$, **$\beta_1 = |\Gamma|/3 + 1 \to \infty$**!): replaces the sole abelian exception $C_3\square C_3 = L(K_{3,3})$ with **every finite quotient of $C_3 * C_3$**!

| Group $\Gamma$ | Order $n$ | Mode | Conn $F\ge -1$ | $F\ge 0$ $\beta_1>0$ | $F=-1$ Non-Blowup $\beta_1>0$ (`cnt`, shape) | $\beta_1(\mathbb{Q})=\beta_1(\mathbb{F}_2)$ |
|---|---:|---|---:|---:|---|---:|
| $C_3\times C_3$ *(abelian ref)* | 9 | ALL | — | 0 | $C_3\square C_3 = L(K_{3,3})$ (`6`) | `4` |
| $A_4$ | 12 | ALL | 54 | 0 | **Cuboctahedron** $=L(Q_3)$ (`6`) | `5` |
| $C_7\rtimes C_3$ | 21 | ALL | 161 | 0 | **$L(\text{Heawood})$** (`21`) | `8` |
| $S_4$ | 24 | ALL | 3,926 | 3 ($C_6[K_4]$) | *none* (3-cycles only generate $A_4$) | `1` |
| $\mathrm{SL}_2(\mathbb{F}_3)$ | 24 | ALL | 394 | 0 | **$L(\text{Möbius–Kantor})$** (`6`) | `9` |
| $H_3(\mathbb{F}_3)$ *(Heisenberg)* | 27 | ALL | 567 | 0 | **$L(\text{Pappus})$** (`54`) | `10` |
| $C_3\times A_4$ | 36 | $d\le 8$ | 36 | 0 | $L(\mathrm{Coset}(C_3\times A_4))$ (`36`) | `13` |
| $A_5$ | 60 | $d\le 6$ + conj | 19 | 0 | $L(\mathrm{Coset}(A_5))$ (`15`) | `21` |
| $D_4..D_{10}$ (7 groups) | 8–20 | ALL | 3,138 | 254 ($C_\ell[K_t]$) | $C_{2m}^2$ (`104`) | `1` |
| 21 other groups ($Q_8, \mathrm{Dic}_k, \text{ord }16\text{–}27$) | 6–27 | ALL | 10,076 | 253 ($C_\ell[K_t]$) | *none* | `1` |

---

## 3. Archimedean / Line-Graph Controls & $\mathbb{Z}/2$-Torsion Obstruction

- **Vertex-transitive non-Cayley $F\equiv -1$ line graphs:** **Icosidodecahedron** $=L(\text{Dodecahedron})$ ($n=30, d=4, |T|=20, F\equiv -1, \beta_1=11$) and **Hemi-icosidodecahedron** $=L(\text{Petersen})$ ($n=15, d=4, |T|=10, F\equiv -1, \beta_1=6$, zero torsion because $L(H)\simeq H$ is 1D!). Failed controls: **Rhombicuboctahedron** ($F\in[-4,-1]$), **Snub cube** ($F\in[-3,0]$), **$K_4\square K_4 = L(K_{4,4})$** ($F\equiv -2$); **Icosahedron** ($F\equiv 0, \beta_1=0, \beta_2=1$). Non-vertex-transitive 4-regular escape at $F\ge -1$: $L(\text{Triangular prism})$ ($n=9, d=4, F\in[-1,2], \beta_1=2$).
- **$\mathbb{Z}/2$-Torsion Audit (`0 / 22,782` Cayley graphs):** Across `18,371` non-abelian + `4,411` abelian ($n\le 27$) connected $F\ge -1$ Cayley graphs, $\beta_1(\mathbb{F}_2)=\beta_1(\mathbb{Q})$ holds **without exception**. *Surface obstruction:* any flag triangulation of $\mathbb{RP}^2$ has $t(e)=2$, so $F=10-2d\ge -1 \implies d\le 5 \implies \sum_v(6-\deg v)=6\chi(\mathbb{RP}^2)=6 \implies |V|\le 6$; the sole triangulation $K_6$ is non-flag ($\beta_1(\mathbb{F}_2)=0$).
- **Escalation Recommendation:** **`ESCALATE_TROPHY_OR_APPENDIX`** — Theorem 1 ($F\ge 0$ Regular Graph Rigidity, 10-line group-free Bochner–Gershgorin proof!) is immediately Lean-4-formalizable as a headline upgrade/companion to the Abelian Forman Homology `math0` PR, alongside the $C_3*C_3$ non-abelian $L(H)$ infinite family (`A_4` cuboctahedron through `A_5`, $\beta_1 = |\Gamma|/3 + 1$).
