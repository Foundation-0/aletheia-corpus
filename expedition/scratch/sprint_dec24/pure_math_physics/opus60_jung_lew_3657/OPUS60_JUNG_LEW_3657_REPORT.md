# OPUS-60 — Generic $d$-rigidity of complete multipartite graphs $K_{n_1,\dots,n_k}$ (`solved-conjectures#3657`)

ALETHEIA-SCOPE: pure-lean · CPU-only · stdlib `int`/`Fraction` · 0 floats in certificates · 0 bare `assert`s · 2026-12-30

---

## 1. Executive verdict (≤ 35 lines)

**Status of #3657: PARTIAL_SHARP_CLASSIFICATION. It is resolved for every $2\le d\le 8$, every $k$ and all part sizes. For $d\ge 9$ it remains OPEN.**

1. **Proved for all $d\ge 2$ (hand proofs, §4).**
   - (a) Exact Gale/stress identity $\operatorname{rank}R_d(p)=dN-\binom{d+1}2-c+\operatorname{rank}\operatorname{Gale}(p)$.
   - (b) Necessary conditions: Maxwell, plus every *pair* condition (coning + Bolker–Roth/Whiteley/Raymond).
   - (c) Two new obstructions beyond pairs. Lemma O is an overlap bound. Lemma Q is a reducible-quadric self-stress, valid at *every* configuration.
   - (d) Sufficiency: with no singleton parts, Maxwell, and $N\ge\binom{d+2}2$ ($N\ge7$ if $d=2$), $K$ is $d$-rigid (Raymond merging + Bolker–Roth).
   - (e) Hence for each fixed $d$ the problem reduces to a **finite window** $W_d$ (Theorem A).
2. **Proved for $2\le d\le 8$ (computer-assisted, Theorem B).** After coning away singleton parts, $K$ is $d$-rigid iff Maxwell holds, every pair condition holds, and $(d',t)\neq(8,\{10,6,4\})$. Every one of the $2+9+78+503+2744+14386+74255=91977$ window tuples is decided by an exact certificate, using two independent oracles.
3. **New phenomenon (N1_provisional).** $K_{10,6,4}$ is **not** 8-rigid, although it is Maxwell-tight and passes every pairwise condition. The proof is an explicit self-stress from the reducible quadric $\ell_1\ell_2$ in Gale space. It is the *only* such exception for $d\le 8$.
4. **No overclaim beyond $d=8$.** The closed formula of Theorem B is **false verbatim for $d=9,10,11,12$**. Counterexamples: $K_{12,6,5}$ ($d=9$), $K_{15,7,5}$ ($d=10$), $K_{13,7,7}$ ($d=11$), and $K_{21,8,6}$, $K_{15,6,6,2}$ ($d=12$). All are flexible by Lemma Q and machine-checked by both scripts. A complete criterion for $d\ge 9$ is **not** claimed. What remains open is exactly the set of window tuples, for $d\ge9$, that pass Maxwell and all pair conditions and are not caught by Lemma O or Q.
5. **Receipts.**
   - `verify_jung_lew_3657.py`: 1347 checks, 0 failures.
   - `independent_recheck.py` (zero shared code): 3803 checks, 0 problems, 76 primal witnesses.
   - `mutate_jung_lew_3657.py`: 30/30 mutants killed (100%), 0 survivors, 0 crashes.
   - 3× R4 parity: 9/9 PASS, 0 stderr bytes, byte-identical stdout (§7).
   - `sha256sum -c SHA256SUMS` returns RC=0.
6. **Novelty.** The Gale identity, Lemma G, coning, Maxwell, 0-extension and Raymond merging are N0. Lemma P, Lemma O, Lemma Q, Theorem A(c), Theorem B ($d\le8$) and the $d\ge9$ scope guard are N1_provisional, relative to the 9 primary sources in `prior_art_sources/`. Raymond 1984 and Whiteley 1984 are **not** available in full text there (§5).
7. **Issue claimant's CCG-based criterion.** It is unpublished, so we could not check it. Any correct criterion must declare $K_{10,6,4}$ (in $\mathbb R^8$) and $K_{12,6,5}$ (in $\mathbb R^9$) flexible.

---

## 2. Setting and notation

- A *framework* is a pair $(G,p)$ with $p:V\to\mathbb R^d$ and $N=|V|$.
- The rigidity matrix $R_G(p)\in\mathbb R^{E\times dN}$ has, in the row for edge $uv$, the entries $p_u-p_v$ in the $u$-block and $p_v-p_u$ in the $v$-block.
- If $N\ge d+1$ and $p$ affinely spans $\mathbb R^d$, then $\operatorname{rank}R_G(p)\le dN-\binom{d+1}2$. $G$ is *$d$-rigid* iff equality holds at some, equivalently at a generic, $p$ (Asimow–Roth; quoted as Thms 4.1–4.2 in Sun–Ye, `arxiv_1011.3208`). If $N\le d+1$, $G$ is $d$-rigid iff it is complete.
- $K=K_{n_1,\dots,n_k}$ has parts $V_1,\dots,V_k$, $|V_i|=n_i\ge1$, with edges exactly between different parts.
- $c:=\sum_i\binom{n_i}2$ is the number of non-edges (same-part pairs), so $|E|=\binom N2-c$.
- For $N\ge d+1$, put $m:=N-d-1$.
- **Maxwell:** $|E|\ge dN-\binom{d+1}2 \iff c\le\binom{N-d}2=\binom{m+1}2$.
- $h(d):=\binom{d+2}2$ for $d\ge3$, and $h(2):=7$.
- **Window:** $W_d:=\{$multisets $t$ with all parts $\ge2$, Maxwell for $d$, $d+2\le N<h(d)\}$.

Question (#3657, Jung–Lew §7, `jung_lew.txt` l.1846–1848): for given $n_1,\dots,n_k$ and $d\ge2$, decide whether $K_{n_1,\dots,n_k}$ is $d$-rigid. Jung and Lew state that this "remains open for $k\ge3$".

---

## 3. Primary sources used (all in `prior_art_sources/`)

| file | content used |
|---|---|
| `jung_lew.txt` (arXiv 2504.01181) | Thm 1.3 (Whiteley [16], Raymond [15]): for $n,m\ge2$, $K_{n,m}$ is $d$-rigid iff $n,m\ge d+1$ and $n+m\ge\binom{d+2}2$. §7: the $k\ge3$ problem is open. |
| `bolker_roth_1980.txt` | Thm 10: dimension of the stress space of $K(A,B)$, via tensor squares and quadrics. |
| `arxiv_1011.3208.txt` (Sun–Ye) | Thm 6.1 (Connelly–Whiteley): cone$(G)$ is generically rigid in $\mathbb R^{d}$ iff $G$ is in $\mathbb R^{d-1}$. Thms 4.1–4.2 (Asimow–Roth). |
| `arxiv_2105.01389.txt` (Connelly–Gortler–Theran) | Global rigidity of $K_{m,n}$. §4.1 uses the **Gale dual** $p^\vee$ with the Bolker–Roth stress theorem. |
| `jordan_egresqp_22_02.txt` (Jordán) | $K_{m,n}$ (on ≥ 3 vertices) is globally rigid in $\mathbb R^d$ iff $m,n\ge d+1$ and $m+n\ge\binom{d+2}2+1$. |
| `arxiv_0909.3802.txt` (Carlini–Catalisano–Geramita) | $\dim(I_\Lambda)_2$ for generic configurations of linear spaces (Thm 4.2). |
| `arxiv_2311.14451.txt` (Krivelevich–Lew–Michaeli) | Thm 1.1: a graph admitting a $d$-rigid partition is $d$-rigid. |
| `arxiv_2511.00298.txt` (Garamvölgyi–Jackson–Jordán–Villányi) | Kalai's bipartite-rigidity, symmetric-completion and hyperconnectivity matroids. These are different matroids, with no statement about bar-joint rigidity of $K_{n_1,\dots,n_k}$. |
| `whiteley_1984.pdf/.txt` | **Caveat:** this file is the wrong article. It is the Pacific J. Math. 110(1) issue, starting with Nag's paper, and contains only a table-of-contents line for Whiteley's "Infinitesimal motions of a bipartite framework" (p. 233). Whiteley's text is **not** available here. |

Raymond 1984 (Structural Topology 10, Thm 5, merging criterion) and Whiteley's 1983 coning paper are **not** in the folder. Their statements are taken from the issue text and from Jung–Lew/Sun–Ye. We use only the trivial direction of Raymond's criterion, and we prove it (Lemma R4).

---

## 4. Complete proofs

### 4.1 Proposition 1 (Gale/stress identity) — N0

Let $N\ge d+1$ and let $p$ affinely span $\mathbb R^d$. Let $\hat P=[\,p\mid\mathbf 1\,]\in\mathbb R^{N\times(d+1)}$ (rank $d+1$). Let $K\in\mathbb R^{N\times m}$ have columns forming a basis of $\ker\hat P^{\mathsf T}$, the affine dependencies of $p$. Its rows $k_u\in\mathbb R^m$ are the **Gale vectors**. Let $\operatorname{Gale}(p)$ be the $c\times\binom{m+1}2$ matrix whose row for a same-part pair $\{u,v\}$ is the coordinate vector of the functional $S\mapsto k_u^{\mathsf T}Sk_v$ on symmetric $m\times m$ matrices; in coordinates $S_{ab}$ ($a\le b$) this row is $\mathrm{sym}(k_u,k_v)$. Then
$$\operatorname{rank}R_K(p)=dN-\tbinom{d+1}2-c+\operatorname{rank}\operatorname{Gale}(p).$$

*Proof.*
1. A stress $\omega$ of $(K_N,p)$ satisfies $\sum_v\omega_{uv}(p_u-p_v)=0$ for all $u$. It corresponds bijectively and linearly to the symmetric matrix $\Omega$ with $\Omega_{uv}=-\omega_{uv}$ ($u\ne v$) and $\Omega_{uu}=\sum_v\omega_{uv}$. The stress condition is exactly $\Omega\hat P=0$.
2. The columns of a symmetric $\Omega$ with $\Omega\hat P=0$ lie in $\ker\hat P^{\mathsf T}=\operatorname{col}K$. Hence $\Omega=KSK^{\mathsf T}$ for a unique symmetric $S$, since $K$ has full column rank. Conversely, every $KSK^{\mathsf T}$ is a stress matrix. So $\operatorname{Stress}(K_N,p)\cong\operatorname{Sym}_m$.
3. A stress of $(K,p)$ is a stress of $(K_N,p)$ vanishing on the non-edges, i.e. $k_u^{\mathsf T}Sk_v=0$ for all same-part pairs. So $\dim\operatorname{Stress}(K,p)=\binom{m+1}2-\operatorname{rank}\operatorname{Gale}(p)$.
4. Stresses form the left kernel of $R_K(p)$, so $\operatorname{rank}R_K(p)=|E|-\dim\operatorname{Stress}=\binom N2-c-\binom{m+1}2+\operatorname{rank}\operatorname{Gale}(p)$.
5. Finally, $\binom N2-\binom{N-d}2=dN-\binom{d+1}2$. ∎

The same proof works for any graph, with $c$ the number of non-edges. A change of basis $K\to Kg$ acts on $\operatorname{Sym}_m$ by the invertible map $S\mapsto gSg^{\mathsf T}$, so $\operatorname{rank}\operatorname{Gale}(p)$ is basis-free.

**Corollary.** $(K,p)$ is infinitesimally rigid iff $\operatorname{Gale}(p)$ has full row rank $c$. Since $\operatorname{Gale}(p)$ has $\binom{m+1}2$ columns, this forces $c\le\binom{m+1}2$, which is Maxwell.

*Machine check [G]:* the identity holds exactly over $\mathbb Q$ (Fractions) on 8 frameworks, for example $K_{2,2,2}$ in $d=3$ (rank 12) and $K_{5,2,2}$ in $d=3$ (rank 21).

### 4.2 Lemma G (projective realisation + modular lift) — N0

Let $N\ge d+2$ and $m=N-d-1$. Let $X_0\in\mathbb Z^{N\times m}$ be arbitrary; it need **not** satisfy $\sum_u k_u=0$. Suppose the integer matrix $M(X_0)$, with rows $\mathrm{sym}(x_u,x_v)$ over the same-part pairs, has rank $c$ modulo the prime $\ell=2^{61}-1$. Then $K$ is $d$-rigid.

*Proof.*
1. **Lift.** Some $c\times c$ minor $F$ of $M$ is nonzero mod $\ell$, hence nonzero in $\mathbb Z$. So the polynomial $F(X)$ in the entries of $X$ satisfies $F(X_0)\ne0$.
2. **Pick a good rational $X$.** Consider the conditions $F(X)\ne0$ and $\operatorname{rank}X_{-u}=m$ for every $u$, where $X_{-u}$ deletes row $u$. Each is Zariski-open. Each is nonempty: the first contains $X_0$, and the second holds for a Vandermonde matrix with distinct nodes, since $N-1\ge m$. $\mathbb Q^{N\times m}$ is irreducible, so some rational $X$ satisfies all of them.
3. **Find a nowhere-zero dependency.** $W:=\ker X^{\mathsf T}$ has dimension $d+1$. For no $u$ is $W\subseteq\{x_u=0\}$: otherwise $e_u=Xa$ for some $a\ne0$, so $X_{-u}a=0$, contradicting $\operatorname{rank}X_{-u}=m$. A finite union of proper subspaces cannot cover $W$, so there is $\lambda\in W$ with every $\lambda_u\ne0$.
4. **Rescale.** Put $X'=D_\lambda X$, with rows $\lambda_ux_u$. Then $\mathbf 1^{\mathsf T}X'=\lambda^{\mathsf T}X=0$ and $(\operatorname{col}X')^\perp=D_\lambda^{-1}W\ni\mathbf 1$.
5. **Realise.** Choose a basis $\mathbf 1,w_1,\dots,w_d$ of $D_\lambda^{-1}W$ and set $p_u=(w_1(u),\dots,w_d(u))\in\mathbb Q^d$. Then $p$ affinely spans $\mathbb R^d$ and $X'$ is a Gale matrix of $p$.
6. **Conclude.** The rows of $\operatorname{Gale}(p)$ are $\lambda_u\lambda_v\,\mathrm{sym}(x_u,x_v)$, nonzero multiples of the rows of $M(X)$. So $\operatorname{rank}\operatorname{Gale}(p)=c$. By Prop. 1, $(K,p)$ is infinitesimally rigid at a rational $p$, so $K$ is $d$-rigid. ∎

$\ell$ is certified prime by deterministic Miller–Rabin with bases $\le 41$, which is valid for $n<3.3\cdot10^{24}$.

*Independent oracle:* `independent_recheck.py` certifies the same rigid window tuples by the **primal** matrix $R_K(p)$ at an explicit integer $p$, with rank mod $q=2^{31}-1$ ($q$ prime by trial division) equal to $dN-\binom{d+1}2$. Rank mod $q$ is at most rank over $\mathbb Q$, which is at most the maximum, so rank mod $q$ at the maximum gives rigidity.

### 4.3 Lemma R (reduction rules), valid for all $d$ — N0

- **R0′** ($d=1$): 1-rigid ⇔ connected ⇔ $k\ge2$ or $N\le1$.
- **R0** ($N\le d+1$): $d$-rigid ⇔ complete ⇔ all parts are singletons.
- **R1 (coning)** If $n_i=1$ and $d\ge2$, then $K=\operatorname{cone}(K-V_i)$. So $K$ is $d$-rigid ⇔ $K-V_i$ is $(d-1)$-rigid (Connelly–Whiteley, Sun–Ye Thm 6.1).
- **R2 (Maxwell)** If $N\ge d+1$ and $c>\binom{N-d}2$, then $K$ is not $d$-rigid.
- **R3 (predecessors)** Assume no singletons, Maxwell, and $N\ge d+2$.
  - *Claim:* $n_i\le N-d-1$ for all $i$. Proof: $k=1$ violates Maxwell. If $n_i\ge N-d$, then $\binom{n_i}2\ge\binom{N-d}2\ge c\ge\binom{n_i}2$, which forces every other part to be a singleton.
  - (a) If $K$ with one vertex removed from $V_i$ is $d$-rigid, so is $K$. The vertex is re-added with degree $N-n_i\ge d+1$, and 0-extension preserves rigidity.
  - (b) If merging two parts gives a $d$-rigid graph, then $K$ is $d$-rigid, because the merged graph is a spanning subgraph of $K$.
- **R4 (Raymond merging + Bolker–Roth)** If there are no singletons, Maxwell holds and $N\ge h(d)$, then $K$ is $d$-rigid.
  - *Proof:* By the claim, $n_1\le N-d-1$.
  - If $n_1\ge d+1$, take $A=V_1$.
  - Otherwise every $n_i\le d$. Add parts to $A$ until $|A|\ge d+1$; then $|A|\le2d$ and $N-|A|\ge h(d)-2d\ge d+1$. For $d\ge3$, $\binom{d+2}2-2d-(d+1)=\tfrac{d(d-3)}2\ge0$. For $d=2$, $7-4=3$.
  - Then $K\supseteq K_{A,\bar A}$ (spanning), with $|A|,|\bar A|\ge d+1$ and $N\ge\binom{d+2}2$. So $K_{A,\bar A}$ is $d$-rigid (Jung–Lew Thm 1.3), hence so is $K$. ∎
  - $h(2)=7$ because $K_{2,2,2}$ has $N=6$ but no valid bipartition; it is 2-rigid by a window certificate.

### 4.4 Lemma P (pair obstruction), all $d$ — N1_provisional (elementary)

Let $i\ne j$, $r=N-n_i-n_j$, and $\delta:=d-r\ge2$. If $K$ is $d$-rigid, then $K_{n_i,n_j}$ is $\delta$-rigid. Hence, with $n_i,n_j\ge2$, it is necessary that $n_i,n_j\ge\delta+1$ and $n_i+n_j\ge\binom{\delta+2}2$.

*Proof.*
1. For any graph $G$ and vertex $v$, $G\subseteq\operatorname{cone}_v(G-v)$ on the same vertex set. So if $G$ is $e$-rigid with $e\ge2$, then $G-v$ is $(e-1)$-rigid by coning.
2. Delete the $r$ vertices outside $V_i\cup V_j$ one at a time. Before each deletion the current dimension is at least $\delta+1\ge3$. The result is that $K_{n_i,n_j}$ is $\delta$-rigid.
3. Apply Jung–Lew Thm 1.3. ∎

The case $\delta=1$ gives nothing, because $K_{a,b}$ is connected.

*Remark (verified by the recheck as "rigid ⇒ Maxwell").* Under Maxwell with no singletons, the condition $n_i\ge\delta+1$ is automatic. If $n_i\le\delta$, then $N-n_j\le d$, so $\binom{N-d}2\le\binom{n_j}2<c$. So only $n_i+n_j\ge\binom{\delta+2}2$ needs testing.

### 4.5 Lemma O (elementary overlap certificate), all $d$ — N1_provisional

Let $T$ be a set of at most 3 parts and $a_i:=\min(n_i,m)$. For an ordering $(i_1,\dots,i_t)$ of $T$, put
$$UB=\sum_s\Big[\tbinom{a_{i_s}+1}2-g_s\Big],\qquad g_s=\max\Big(\max_{j<s}\tbinom{z_{sj}+1}2,\ \max_{j<l<s}\big[\tbinom{z_{sj}+1}2+\tbinom{z_{sl}+1}2-\tbinom{t_{sjl}+1}2\big]\Big),$$
where $z_{sj}=\max(0,a_{i_s}+a_{i_j}-m)$ and $t_{sjl}=\max(0,a_{i_s}+a_{i_j}+a_{i_l}-2m)$. Let $UB_T$ be the minimum of $\binom{m+1}2$ and of $UB$ over all orderings.

**If $\sum_{i\in T}\binom{n_i}2>UB_T$, then $K$ is not $d$-rigid.**

*Proof.*
1. Let $L_i=\operatorname{span}\{k_u:u\in V_i\}$. The row of same-part pair $\{u,v\}\subseteq V_i$ is the symmetric tensor $k_u\odot k_v\in\operatorname{Sym}^2L_i$.
2. Using $\operatorname{Sym}^2A\cap\operatorname{Sym}^2B=\operatorname{Sym}^2(A\cap B)$ and the chain $\dim(\sum_{s}U_s)=\sum_s[\dim U_s-\dim(U_s\cap\sum_{j<s}U_j)]$: the intersection $\operatorname{Sym}^2L_{i_s}\cap\sum_{j<s}\operatorname{Sym}^2L_{i_j}$ contains $\operatorname{Sym}^2(L_{i_s}\cap L_{i_j})$. It also contains $\operatorname{Sym}^2(L_{i_s}\cap L_{i_j})+\operatorname{Sym}^2(L_{i_s}\cap L_{i_l})$, of dimension $\binom{z+1}2+\binom{z'+1}2-\binom{t+1}2$ with the *actual* intersection dimensions.
3. These dimensions equal the generic-subspace values $a_i$, $z$, $t$ on a nonempty Zariski-open set of configurations $p$:
   - they are given by ranks of matrices rational in $p$, so they are semicontinuous;
   - the generic values are attained at a rational $p$, by the construction of Lemma G applied to a generic $X$, because row scaling preserves spans.
4. On that set, the $\sum_{T}\binom{n_i}2$ rows of $T$ span at most $UB_T$ dimensions, so they are dependent and $\operatorname{rank}\operatorname{Gale}(p)<c$.
5. That open set meets the dense open set where $\operatorname{rank}R_K$ is maximal. So the generic rank is below $dN-\binom{d+1}2$. ∎

**For $d\le8$, flexibility never rests on Lemma O alone.** The recheck independently re-proves every flexible window tuple by Lemma P (190 tuples at $d=8$, and all of them for $d\le7$) or by Lemma Q ($K_{10,6,4}$).

### 4.6 Lemma Q (reducible-quadric self-stress), all $d$ — N1_provisional

Let $N\ge d+2$ and $m=N-d-1$. Suppose $K$ is **Maxwell-tight**, $c=\binom{m+1}2$. Suppose also that its parts split into two groups $\mathcal G_1,\mathcal G_2$ with $|\bigcup\mathcal G_1|\le m-1$ and $|\bigcup\mathcal G_2|\le m-1$. Then $(K,p)$ is infinitesimally flexible for **every** affinely spanning $p$; in particular $K$ is not $d$-rigid.

*Proof.*
1. Group $r$ has at most $m-1$ Gale vectors in $\mathbb R^m$, so they lie in a hyperplane $\ker\ell_r$ with $\ell_r\ne0$.
2. Put $S_0=\ell_1\ell_2^{\mathsf T}+\ell_2\ell_1^{\mathsf T}\ne0$. It cannot vanish, because a nonzero rank-one matrix is never antisymmetric.
3. For any same-part pair $u,v$ in group $r$, $k_u^{\mathsf T}S_0k_v=\ell_1(k_u)\ell_2(k_v)+\ell_2(k_u)\ell_1(k_v)=0$.
4. So $\Omega=KS_0K^{\mathsf T}\ne0$ is a self-stress of $(K,p)$, by Prop. 1.
5. Hence $\operatorname{rank}R_K(p)\le|E|-1=dN-\binom{d+1}2-1$, using Maxwell-tightness. ∎

**Instances (machine-checked exactly with Fractions in `independent_recheck.py`).** For each $3\le k\le4$ and $2\le d\le12$, the Maxwell-tight split tuples that pass *every* pair condition are:

| $d$ | tuples |
|---|---|
| $d\le7$ | none |
| 8 | $(10,6,4)$ |
| 9 | $(12,6,5)$ |
| 10 | $(15,7,5)$ |
| 11 | $(13,7,7)$ |
| 12 | $(15,6,6,2)$, $(21,8,6)$ |

- None of them has $N\ge h(d)$, consistent with R4; a tuple there would be a contradiction.
- For each one, the exact check confirms the quadric annihilates all $c$ same-part pairs and has $q(w,w)\ne0$ for some $w$, so $S_0\ne0$.
- Exploratory only (a throwaway search, not part of the sealed scripts): such tuples exist for every $d=8,\dots,16$.

### 4.7 Theorem A (all $d\ge2$) — reduction to a finite window

Let $K$ be arbitrary. Repeatedly cone away singleton parts (R1) while the dimension is $\ge2$. This gives $(d',t)$.

- **(a) Necessary conditions** for $d'\ge2$, $t\neq\emptyset$: $N'\ge d'+2$ (R0); Maxwell (R2); every pair condition (Lemma P); no Lemma O or Lemma Q obstruction.
- **(b) Sufficient condition:** $t$ has no singletons, Maxwell holds and $N'\ge h(d')$ (R4).
- **(c) Finite reduction.** The $d$-rigidity of *all* complete multipartite graphs (any $k$, any sizes) is determined by R0–R4 together with the finite sets $W_{d'}$, $d'\le d$.

$|W_d|$ for $d=2,\dots,8$:

| $d$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| $\lvert W_d\rvert$ | 2 | 9 | 78 | 503 | 2744 | 14386 | 74255 |

Tags: (a) and (b) are N0 or elementary; (c) is N1_provisional (elementary). The status of the general-$d$ window is **open**.

### 4.8 Theorem B (complete classification for $2\le d\le 8$) — N1_provisional, computer-assisted

Let $2\le d\le8$ and let $K=K_{n_1,\dots,n_k}$ have $s$ singleton parts. Let $j=\min(s,d-1)$ and $d'=d-j$. Let $t$ be the parts left after deleting $j$ singletons, with $N'=\sum t$.

- If $d'=1$: $K$ is $d$-rigid ⇔ $t$ has $\ge2$ parts or $N'\le1$.
- If $d'\ge2$ (so $t$ has no singletons): $K$ is $d$-rigid ⇔ $N'=0$, **or** all of the following hold:
  - (i) $N'\ge d'+2$;
  - (ii) $\sum_i\binom{t_i}2\le\binom{N'-d'}2$;
  - (iii) for all $i\ne j$ with $\delta_{ij}:=d'+t_i+t_j-N'\ge1$: $t_i+t_j\ge\binom{\delta_{ij}+2}2$;
  - (iv) $(d',t)\ne(8,\{10,6,4\})$.

*Proof.*
- **"Not rigid" branches** are sound for every $d$: R0, R2, Lemma P, and Lemma Q for $(8,\{10,6,4\})$. The case $\delta_{ij}=1$ never fires, because $t_i+t_j\ge4>3$.
- **"Rigid" branch.**
  - $d'=1$ is R0′.
  - If $N'\ge h(d')$, R4 applies.
  - Otherwise $t\in W_{d'}$ with $d'\le8$. Then `verify_jung_lew_3657.py` decides every tuple of $W_{d'}$, processed in order of increasing $(N,k)$, by exactly one of: **PRED** (R3, using only previously decided tuples or R-rules); **FLEX** (Lemma O, also re-proved by Lemma P/Q); or **WIT** (Lemma G). It then checks that the decided table equals (i)–(iv) on *all* of $W_{d'}$.
  - `independent_recheck.py` re-derives the same table using primal-rank witnesses and Lemma P/Q.
- **Bookkeeping at $N'\le d'+1$.** That the formula's handling there agrees with R0 is a finite case analysis. It is also machine-checked on all tuples, singletons included, with $N\le h(d)+2$ ($d\le6$) or $N\le h(d)-1$ ($d=7,8$). ∎

**Certificate counts** (verifier [W]):

| $d$ | window | PRED | FLEX (Lemma O: 2-part / 3-part) | WIT (Gale mod $2^{61}-1$) |
|---|---|---|---|---|
| 2 | 2 | 1 | 0 | 1: $(3,3)$ |
| 3 | 9 | 8 | 0 | 1: $(2,2,2)$ |
| 4 | 78 | 73 | 3 (3/0) | 2 |
| 5 | 503 | 486 | 12 (12/0) | 5 |
| 6 | 2744 | 2697 | 36 (36/0) | 11 |
| 7 | 14386 | 14279 | 87 (87/0) | 20 |
| 8 | 74255 | 74028 | 191 (190/1) | 36 |

**Flexible window tuples with $k\ge3$:**
- $d\le5$: none.
- $d=6$: $(8,6,2)$, $(7,7,2)$.
- $d=7$: $(7,7,3)$, $(9,8,2)$, $(11,7,2)$, $(10,8,2)$, $(9,9,2)$, $(12,7,2)$, $(11,8,2)$, $(10,9,2)$, $(13,7,2)$, $(12,8,2)$, $(11,9,2)$, $(10,10,2)$.
- $d=8$: 45 tuples, listed verbatim in the verifier's output. Examples are $(8,6,2,2)$, $(7,7,2,2)$, $(10,6,4)$ and $(10,8,3)$. All except $(10,6,4)$ are explained by Lemma P.
- Without merge predecessors, exactly one extra $d=8$ witness would be needed: $(8,7,2,2)$, whose merge predecessor is $(8,7,4)$. Mutant V06 detects this.

Named consequences:
- $K_{2,2,2}$ is 2- and 3-rigid. It is the issue's example of rigidity without a Raymond bipartition.
- $K_{4,4}$ is not 3-rigid.
- $K_{8,6,2}$ and $K_{7,7,2}$ are not 6-rigid.
- $K_{10,6,4}$ is not 8-rigid, even though it passes Maxwell and every pair condition.

### 4.9 Proposition S (scope guard: Theorem B does not extend verbatim) — N1_provisional

For each $(d,t)\in\{(9,\{12,6,5\}),(10,\{15,7,5\}),(11,\{13,7,7\}),(12,\{21,8,6\}),(12,\{15,6,6,2\})\}$, conditions (i)–(iv) hold, yet $K_t$ is not $d$-rigid (Lemma Q). For the four 3-part tuples, Lemma O with 3 parts confirms this in the verifier ([S]), and Lemma O with 2 parts finds nothing. So **no claim is made for $d\ge9$** beyond Theorem A and Lemmas P/O/Q.

What remains open for $d\ge9$: the window tuples that pass (i)–(iii) and are not caught by Lemma O/Q. We do not know whether Lemmas P, O and Q together are sufficient.

---

## 5. Consistency with the literature

- **Bolker–Roth / Whiteley / Raymond, $k=2$ (Jung–Lew Thm 1.3).**
  - For $t=(a,b)$ the formula reads: Maxwell and $a+b\ge\binom{d+2}2$.
  - Conversely, $a,b\ge d+1$ and $a+b\ge\binom{d+2}2$ imply Maxwell: with $x=a-d$, $y=b-d$, we have $xy\ge x+y-1\ge\binom d2$. The min-side condition follows from Maxwell (Remark after Lemma P).
  - So for $k=2$ the formula coincides with Thm 1.3 **for every $d$**.
  - Machine checks: status equals Bolker–Roth for all $K_{a,b}$ with $a,b\ge2$ and $N\le h(d)+2$, for $d=2..8$ (verifier). Rigid ⇒ Maxwell on 2702 pairs, and isostatic boundary graphs $K_{d+1,\binom{d+2}2-d-1}$ rigid by primal rank for $d=2..6$ (recheck).
- **Bolker–Roth stress theory and Connelly–Gortler–Theran §4.1.** Prop. 1 is the multipartite version of their Gale-dual stress description: stresses are $KSK^{\mathsf T}$, and quadrics through the Gale configuration. Bolker–Roth's $\dim Q(C)$ term counts exactly such quadrics.
- **Coning (Connelly–Whiteley, Sun–Ye Thm 6.1):** used in R1 and Lemma P, with no conflict.
- **Jordán (EGRES QP 2022-02) and Connelly–Gortler–Theran.** These concern *global* rigidity of $K_{m,n}$, which is strictly stronger. Every globally rigid $K_{m,n}$ in their list ($m+n\ge\binom{d+2}2+1$) is rigid in ours, with no conflict.
- **Garamvölgyi–Jackson–Jordán–Villányi (2511.00298).** This works with different matroids (Kalai's bipartite rigidity, etc.); nothing to compare and no conflict. No other Jordán–Villányi text is in the folder.
- **Krivelevich–Lew–Michaeli.** Rigid partitions give sufficient conditions only, and nothing contradicts them.
- **Carlini–Catalisano–Geramita.** $\dim\sum_i\operatorname{Sym}^2L_i=\binom{m+1}2-\dim(I_\Lambda)_2$, with $\Lambda=\bigcup\mathbb P(L_i)$. So CCG's theorem addresses exactly the quantity that Lemma O bounds elementarily.
  - **Caution for the issue's CCG-based argument:** the same-part rows are the *off-diagonal* products $k_u\odot k_v$ ($u\neq v$). For $n_i\le m$ these span only a $\binom{n_i}2$-dimensional subspace of $\operatorname{Sym}^2L_i$. So $\operatorname{rank}\operatorname{Gale}$ is not simply $\dim\sum\operatorname{Sym}^2L_i$.
  - $K_{10,6,4}$ in $\mathbb R^8$ fails because $\mathbb P(L_1)\cong\mathbb P^9$ and $\mathbb P(L_2+L_3)$ are hyperplanes of $\mathbb P^{10}$, so $\Lambda$ lies on the reducible quadric $\ell_1\ell_2$.
- **Jung–Lew §7.** Consistent: they record the $k\ge3$ problem as open. We settle $d\le8$ and leave $d\ge9$ open.
- **Issue #3657 text.** Consistent with its Raymond sufficient condition, and with $K_{2,2,2}$ in $\mathbb R^3$ being rigid but not Raymond-mergeable. The claimant's criterion has not been checked against ours, because it is unpublished.

---

## 6. Law-4 novelty and scope accounting

| item | tag | scope | oracle / evidence |
|---|---|---|---|
| Prop. 1 Gale/stress identity | N0 | all $d$, all graphs | hand proof; exact $\mathbb Q$ check on 8 frameworks |
| Lemma G (projective realisation + mod-$\ell$ lift) | N0 | all $d$ | hand proof; MR-certified prime |
| R0–R3 (small graphs, coning, Maxwell, 0-ext., spanning subgraph) | N0 | all $d$ | standard (Asimow–Roth, Connelly–Whiteley) |
| R4 Raymond merging + JL Thm 1.3; existence of a bipartition above $h(d)$ | N0 / elementary (bipartition lemma not found in folder) | all $d$ | hand proof; recheck finds the bipartitions for $d=3..6$, $N=h(d)..h(d)+2$ |
| Lemma P pair obstruction | N1_provisional (elementary, likely folklore) | all $d$ | hand proof; recheck uses it as an independent flexibility route |
| Lemma O overlap certificate | N1_provisional | all $d$ | hand proof; verifier, 329 window certificates for $d\le8$ |
| Lemma Q reducible-quadric self-stress | N1_provisional | all $d$, every $p$ | hand proof; exact Fraction check for 7 tuples, $d=8..12$ |
| $K_{10,6,4}$ not 8-rigid despite Maxwell + all pair conditions | N1_provisional | $d=8$ | Lemma Q (recheck) and Lemma O 3-part (verifier) |
| Theorem A(c) finite window reduction | N1_provisional (elementary) | all $d$ | hand proof |
| Theorem B classification | N1_provisional, computer-assisted | **$2\le d\le8$ only** | verifier (Gale witnesses mod $2^{61}-1$ + Lemma O) and recheck (primal mod $2^{31}-1$ + Lemma P/Q); 91977 window tuples |
| Prop. S (formula false for $d=9..12$) | N1_provisional | $d=9..12$ | both scripts |
| complete criterion for $d\ge9$ | **not claimed (open)** | — | — |

The prior-art comparison is a full-text search of all 9 files: "multipartite", "k-partite", "Gale", "cone", main theorems. Only Jung–Lew discusses complete multipartite graphs, and it calls the $k\ge3$ case open. The tags are provisional for three reasons: (i) Raymond 1984 and Whiteley 1984 are not available in full text here; (ii) the issue claimant's unpublished CCG argument may overlap; (iii) no literature search beyond `prior_art_sources/` was done in this session.

---

## 7. Exact verification and mutation receipt

Environment: CPython 3.14.8, stdlib only.

### 7.1 Results

| script | key result line(s) |
|---|---|
| `verify_jung_lew_3657.py` | `checks: 1347 failures: 0`, `RESULT: PASS`; classification-table sha256 `29d85b318fe870486abf336b8829177c7d3967f50f12c9dea004d4602fd83703` (matches the recorded digest) |
| `independent_recheck.py` | `total primal witnesses: 76 checks: 3803 problems: 0`, `RECHECK: PASS`; window/flexible counts (2,0) (9,0) (78,3) (503,12) (2744,36) (14386,87) (74255,191) agree with the verifier |
| `mutate_jung_lew_3657.py` | `mutants: 30 killed: 30 survived: 0 crashed/other: 0`, `MUTATION: PASS (100% kill)` |

The two main scripts share zero code: no imports between them, different primes, enumeration, certificate types and closed-formula implementation. AST scan of all three scripts: 0 `assert` nodes, 0 float literals, and every `/` acts on `Fraction`s.

**The 30 mutants**, each a single textual change run in a private temp dir with `python3 -I -B`:
- Prime made composite (V01, R01).
- Degenerate witnesses (V02, R02).
- Rank targets ±1 (V03, R07, R11).
- Lemma O bound weakened or strengthened (V04, V05).
- Merge predecessors removed (V06, at `--dmax 8`).
- Maxwell made strict (V07, R08).
- Window shrunk (V08).
- Wrong coning dimension (V09).
- Expected counts and digest (V10, V11, R06).
- Gale identity off by one (V12).
- Asymmetric sym-product (V13).
- Pair inequality (V14).
- Bolker–Roth strict or weak (V15, R05).
- Exception dropped (V16, R04).
- Pair-only certificates (V17).
- Small-graph rule (V18).
- Antisymmetric quadric form (R03).
- Group cap $m-1\to m$ (R09).
- Annihilator sign (R10).
- Formula silently patched at $d=9$ (V19).

### 7.2 Changes made in this wrap session (provenance)

1. **No hanging mutant was found.** The original suite ran in 49.5 s but had **3 survivors**:
   - **V06** was killable only at $d=8$ (tuple $(8,7,2,2)$), so it now runs at `--dmax 8`.
   - **R03** and **R05** were equivalent mutants against the old checks. I strengthened the recheck so they are now killed by the intended checks: the quadric's diagonal positive control $q(w,w)\neq0$, and "Bolker–Roth rigid ⇒ Maxwell" with boundary primal witnesses.
2. **Added the Lemma Q scope guard** to the recheck and the [S] scope guard to the verifier. The verifier's classification table and digest are unchanged.
3. **Added mutants R09, R10, R11 and V19.**
4. **Fixed a `ResourceWarning`** in the mutation harness (bare `open().read()`). It wrote 19.6 KB to stderr under `-W error`; stdout was unaffected.

Standalone runtimes: verify ≈ 17 s, recheck ≈ 9 s, mutation ≈ 48 s.

### 7.3 3× R4 parity (receipt: `R4_PARITY.json`)

All 9 runs: exit 0, 0 stderr bytes, stdout byte-identical across `-I -B`, `-I -O -B` and `-I -B -W error`.

| script | script sha256 | stdout sha256 (all 3 modes) |
|---|---|---|
| `verify_jung_lew_3657.py` | `2639d3ce25a3f38fe3988ffceeee01009f0e8fe3bab3e5781561835823f05e42` | `f207f083f0d79c87bc5698f4c8443ac6d094b4febed33625c79da6db103b70b4` |
| `independent_recheck.py` | `fa5ca696d3642cff2fa6a870f5067e2766ade22fd97765b688c4913eb6f033af` | `edf48501cc2b00307853ef7817498a2dc663f8d43bebe88de3ef30f8981c64bf` |
| `mutate_jung_lew_3657.py` | `95f26bd914ab71c83d5193e8ce7f8732f89903d7e9d62c96e5a7b9ac99550422` | `5a2ba6f9eb39c391c6697e2a6653d914962116f348ce057233d92d37c8afa6e2` |

### 7.4 Reproduction (run from this directory)

```sh
python3 -I -B verify_jung_lew_3657.py            # RESULT: PASS   (optional: --dmax D)
python3 -I -B independent_recheck.py             # RECHECK: PASS  (optional: --dmax D)
python3 -I -B mutate_jung_lew_3657.py            # MUTATION: PASS (100% kill)
# 3x R4 parity: every line must show rc=0, err=0, and per script one identical stdout hash
O=$(mktemp); E=$(mktemp); for s in verify_jung_lew_3657.py independent_recheck.py mutate_jung_lew_3657.py; do
  for m in "-I -B" "-I -O -B" "-I -B -W error"; do
    python3 $m "$s" >"$O" 2>"$E"; rc=$?
    echo "$s [$m] rc=$rc err=$(wc -c <"$E") stdout=$(sha256sum <"$O" | cut -c1-64)"; done; done; rm -f "$O" "$E"
sha256sum -c SHA256SUMS                           # all OK, RC=0
```

---

## 8. Limitations and threats to validity

- Theorem B depends on correct code for the finite window computation. This is mitigated by two zero-shared-code oracles with different certificate types for both the rigid and the flexible direction, 30/30 mutation kills, and exact integer/Fraction arithmetic only.
- The modular witnesses are proofs, not heuristics. They are one-sided: rank mod a prime ≤ rank over $\mathbb Q$ ≤ the maximum. No step relies on a random point being generic for *flexibility*. Flexibility always comes from a structural argument (R2, Lemma P, O or Q).
- Lemma O's genericity step (§4.5) is the most delicate hand argument. For $d\le8$ it is redundant, since every Lemma O verdict is re-proved by Lemma P or Q.
- The issue's statement attributes the necessity direction for $k=2$ to Bolker–Roth. We use the full iff from Jung–Lew Thm 1.3, read from the source.
- Nothing is claimed for $d\ge9$ beyond Theorem A, Lemmas P/O/Q and Prop. S.
