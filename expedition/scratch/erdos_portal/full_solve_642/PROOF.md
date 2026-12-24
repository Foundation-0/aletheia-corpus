# Erdős Problem #642: partial results (STATUS = PARTIAL_UNSOLVED)

**Statement (erdosproblems.com/642, checked 2026-12-18).** Let $f(n)$ be the maximal number of edges in a
graph on $n$ vertices such that all cycles have more vertices than chords. Is it true that $f(n)\ll n$?
A *chord* of a cycle $C$ is an edge of $G$ that joins two vertices of $C$ and is not an edge of $C$.

**Literature status (re-checked).** Chen–Erdős–Staton give $O(n^{3/2})$. Draganić–Methuku–Munhá Correia–Sudakov
give $O(n\log^8 n)$; an unrefereed forum post and report claim $\log^7$. Draganić–Girão (arXiv:2601.08769)
prove that $\delta\ge C$ forces a cycle of length $\ell$ with $\Omega(\ell/\log^C\ell)$ chords, which is not
$\ge\ell$. OEIS A400041 lists $f(0..13)$, with $f(n)=3n-7$ for $6\le n\le13$. No source claims
$f(n)=O(n)$ or a superlinear family.

**Outcome of this attempt.** No full resolution. Below are rigorous reductions, an explicit
minimum-degree-4 example, exact small-case verification, and documented negative searches.

Call $G$ **good** if every cycle $C$ has $\mathrm{ch}(C)<|C|$, and **bad** otherwise.

## 1. Reformulation
**Lemma 1.** For a cycle $C$ in $G$, $\mathrm{ch}(C)=e(G[V(C)])-|C|$. Hence $G$ is bad iff there is a set $S$
with $|S|\ge3$, $G[S]$ Hamiltonian and $e(G[S])\ge 2|S|$.

*Proof.* The edges of $G[V(C)]$ are the $|C|$ cycle edges plus the chords. Conversely, a Hamiltonian cycle of
$G[S]$ is a cycle $C$ of $G$ with $V(C)=S$. ∎

## 2. Monotonicity and blocks
**Lemma 2.** Every subgraph of a good graph is good.
*Proof.* A cycle of $H\subseteq G$ is a cycle of $G$, and its chords in $H$ are among its chords in $G$. ∎

**Lemma 3.** $G$ is good iff every block (maximal 2-connected subgraph, or bridge) of $G$ is good.
*Proof.* Every cycle $C$ lies in a single block $B$. If $uv$ is a chord of $C$, then $C\cup\{uv\}$ is
2-connected, so $uv\in E(B)$. The chords of $C$ are therefore the same in $G$ and in $B$. ∎

**Theorem 4 (block-ratio formula).** Let
$c^*=\sup\{\,e(B)/(v(B)-1) : B \text{ good and 2-connected, or } B=K_2\,\}\in[1,\infty]$. Then
(i) $f(n)\le c^*(n-1)$ for all $n\ge1$;
(ii) $f(n)\ge\lfloor (n-1)/(v(B)-1)\rfloor\, e(B)$ for every such $B$.
Hence $\lim_n f(n)/n$ exists and equals $c^*$, and **#642 has answer YES iff $c^*<\infty$.**

*Proof.* (i) Let $G$ be good on $n$ vertices. Each block $B$ is good by Lemma 3, so
$e(B)\le c^*(v(B)-1)$. For each component $K$, the block–cutvertex tree gives
$\sum_{B\subseteq K}(v(B)-1)=v(K)-1$. Summing over blocks, $e(G)\le c^*(n-\#\text{components})\le c^*(n-1)$.
(ii) Glue $t=\lfloor (n-1)/(v(B)-1)\rfloor$ copies of $B$ along a path of cut vertices, so that copy $i$ and
copy $i+1$ share exactly one vertex. This uses $t(v(B)-1)+1\le n$ vertices; pad with isolated vertices. The
blocks are copies of $B$, so the graph is good by Lemma 3, and it has $t\,e(B)$ edges. Hence
$\liminf f(n)/n\ge e(B)/(v(B)-1)$ for every $B$, so $\liminf\ge c^*$, while (i) gives $\limsup\le c^*$. ∎

**Corollary 5 (degeneracy form).** #642 is YES iff there is a constant $D$ such that every graph with
$\delta(G)\ge D$ is bad.
*Proof.* (⇐) Every good graph has all its subgraphs good (Lemma 2), so each has a vertex of degree $<D$.
Good graphs are therefore $(D-1)$-degenerate, so $f(n)\le (D-1)n$. (⇒) If $f(n)\le Cn$ for all $n$,
then a graph with $\delta\ge 2C+1$ has $e\ge (2C+1)n/2>Cn$ edges, so it is bad. ∎

## 3. Lower bound $c^*\ge3$ (known construction, proof given here)
**Proposition 6.** $K_{1,2,b}$ is good for every $b\ge1$. It has $b+3$ vertices and $3b+2$ edges, so
$f(n)\ge 3n-7$ for $n\ge4$, and $c^*\ge \sup_b (3b+2)/(b+2)=3$.
*Proof.* Write the parts as $\{x\},\{y_1,y_2\},Z$, with $|Z|=b$, and let $C$ be a cycle. $Z$ is
independent, so consecutive $Z$-vertices on $C$ are separated by vertices of $A=\{x,y_1,y_2\}$. Put
$a=|V(C)\cap A|\le3$ and $z=|V(C)\cap Z|$; then $z\le a$. Also $e(G[V(C)])\le e(G[V(C)\cap A])+az$,
where $e(G[V(C)\cap A])\le\max(0,a-1)$ because $G[A]$ is a path.
- If $a=3$: $e\le2+3z<6+2z=2|C|$, since $z\le3<4$.
- If $a=2$: $e\le1+2z<4+2z$.
- If $a\le1$: then $z\le1$ and $|C|\le2$, which is impossible.
So by Lemma 1 every cycle has $\mathrm{ch}(C)<|C|$. ∎

**Exact small values (verified here, Section 6).** $f(3..8)=3,6,9,11,14,17$. For $n=7,8$ the extremal graphs
are exactly the $105=\binom{7}{1,2,4}$ and $168=\binom{8}{1,2,5}$ labelled copies of $K_{1,2,n-3}$. So no good
graph on $\le 8$ vertices has $e\ge 3(v-1)$, and any 2-connected $B$ with $e(B)/(v(B)-1)>3$ needs
$v(B)\ge 9$. Citing OEIS A400041 (not re-verified here), it needs $v(B)\ge14$.

## 4. Minimum degree 4 does not force a bad cycle
**Proposition 7.** A connected 4-regular graph $G$ is good iff it is non-Hamiltonian. More generally, every
Hamiltonian graph with at least $2n$ edges is bad.
*Proof.* Take $\emptyset\ne S\subsetneq V$. Connectivity gives $e(S,V\setminus S)\ge1$, so
$e(G[S])=(4|S|-e(S,V\setminus S))/2<2|S|$. Only $S=V$ can witness badness. Since $e(G)=2n$, by Lemma 1 $G$
is bad iff it is Hamiltonian. The general statement is Lemma 1 with $S=V$. ∎

**Explicit example $M_4$** (`certs.txt`, name `MINDEG4_cutvertex`). Take two copies of $K_5-e$, and join a new
vertex $v$ to the two degree-3 vertices of each copy. $M_4$ has 11 vertices and 22 edges, is 4-regular, and has
cut vertex $v$, so it is non-Hamiltonian and therefore good by Proposition 7. Both verifiers agree. Hence the
constant $D$ in Corollary 5, if it exists, satisfies $D\ge5$. The Meredith graph is a known 4-regular,
4-connected, non-Hamiltonian graph, so by Proposition 7 it is also good: even 4-connectivity together with
$\delta=4$ does not suffice. This last remark relies on the literature and is not machine-checked here.

**Consequence for proof strategies.** Any proof of YES must use a minimum degree of at least 5. Any argument
that uses only "4-regular plus high connectivity" fails. The bad configurations that a proof must produce are
dense Hamiltonian induced subgraphs, with average degree $\ge4$.

## 5. Why the attempt stops here (honest gap)
- **Direction A (YES).** By Theorem 4 we need $c^*<\infty$, i.e. a uniform bound on $e(B)/v(B)$ over good
  2-connected $B$. The DMMS method finds bad cycles inside sublinear expanders. Their loss comes from reducing
  an arbitrary graph to an expander, which costs a $\log n$ factor in average degree per step, together with
  mixing-time bounds. I found no expander-free argument. The natural elementary routes fail: longest-path
  endpoint chords give only $\deg-2$ chords on a cycle of unbounded length, and Proposition 7 kills any
  argument that uses only $\delta\ge4$ with connectivity.
- **Direction B (NO).** We need good 2-connected graphs with $e/(v-1)\to\infty$. Such a graph must avoid every
  Hamiltonian induced subgraph of average degree $\ge4$ at every scale. Toughness-type obstructions (a set $X$
  whose removal leaves more than $|X|$ pieces) are the only non-Hamiltonicity mechanism I could make work.
  Every recursive use of them that I analysed (core plus independent attachments, $d$-uniform incidence
  structures, star gadgets) either caps the ratio at 3 or, at ratio $>3$, admits closed alternating
  configurations by pigeonhole. Section 6 records the computational searches. None found a good graph with
  $e-3(n-1)>-4$.

## 6. Verification artifacts (this directory)
| file | role |
|---|---|
| `v1_dp.c` | V1: subset bitmask DP (Hamiltonian-path endpoint sets plus induced-edge counts) |
| `v2_cycles.py` | V2: explicit DFS enumeration of every simple cycle, with direct chord counting (no shared code) |
| `make_certs.py` → `certs.txt` | 54 certificates: 28 proven GOOD (Prop 6, Prop 7, wheels, $K_{3,b}$, Petersen, $K_5-e$) and 26 proven BAD negative controls (Hamiltonian with $e\ge2n$: $K_5,K_6,K_7,K_{4,4},K_{4,5}$, $C_m^2$ for $m=6..14$, cocktail-party graphs, $K_{5,5}-$PM, $K_{1,2,b}$ plus an edge) |
| `e1_exhaust.c` / `e2_exhaust.py` | exhaustive enumeration of all labelled graphs with $k$ edges: E1 (DP) for $n\le8$, E2 (cycle enumeration) for $n\le8$ |
| `run_all.sh`, `RESULTS.txt` | reproduction script and three-run parity hashes |
| `search.c`, `sa*.c`, `sae.c`, `ysearch.c`, `good.h` | heuristic searches (negative results only; not part of any claim) |
