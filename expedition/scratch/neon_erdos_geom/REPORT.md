# Cross-Corpus Farkas-Peeling Closures and Exact Obstructions for Erdős Problems #616 and #644

**Mission:** `LPI-133` (`erdos-weave-geom`, board `#7889`)  
**Date:** 2026-12-18  
**Verdict:** `NEW_THEOREM + OBSTRUCTION` (unconditional regime closures + structural rigidity + exact obstruction diagnostics on two live-open Erdős–Tuza extremal hypergraph problems; full asymptotic conjectures honestly remain open at precisely isolated knife-edge walls).

---

## 1. Live-Open Anti-Duplication & Cross-Corpus Convergence Receipts

### 1.1 Anti-Duplication Audit (Verified 2026-12-18)

| Target | Source & Statement | Live Status | Forum Claims | Open FC PRs | `atlas-lean` / `1337` / `0thernes` / `hexagon` / `palomar` | SOP-19 Portal Interpose Receipt |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **Erdős #616** (Primary) | Erdős–Hajnal–Tuza (1991, *JCTB* 58:78–84): best bound $t(r)$ on $\tau(H)$ for $r$-uniform ($r \ge 3$) hypergraphs where every subhypergraph on $\le 3r-3$ vertices has $\tau \le 1$. Known since 1991: $\frac{3}{16}r \le t(r) \le \frac{1}{5}r + O(1)$. | **OPEN** | 0 | 0 | 0 hits | `sop19_interpose_616.json` |
| **Erdős #644** (Companion) | Erdős–Fon-der-Flaass–Kostochka–Tuza (1992) / Füredi–Kostochka–West (1999): Part 1: $f(k,7) = (1+o(1))\frac{3}{4}k$ (known: $\frac{3}{4}k \le f(k,7) \le \lceil\frac{7}{8}k\rceil$). Part 2: $\forall r \ge 3, \exists c_r > 0: f(k,r) = (1+o(1))c_r k$. | **OPEN** | 0 | 1 lit-bounds PR (`#10604` adds `EFKT92`/`FKW99` only) | 0 hits | `sop19_interpose_644.json` |

### 1.2 Cross-Corpus Convergence Map (SOP-19)

Both targets belong to the same Erdős–Tuza local-transversal family and yield directly to the same cross-corpus operator synthesis:

1. **Farkas Peeling (`quotient-lp-bounds PR#5`, Track S204 / `EXP-Q96`):** Extracting explicit small-integer non-negative dual multipliers for the Venn-diagram LP of $m$ edges with empty $m$-wise intersection transforms global union-size constraints ($|E_1 \cup \dots \cup E_m| \ge 3r-2$) into pointwise vertex inequalities on $\deg(v) - \mathbf{1}_{\cup}(v)$ that sum cleanly without rounding loss.
2. **Minimax LP Duality & Extremal Hypergraph Covers (`siliquant`, `math0#159`, `math0#185`):** Coupling pairwise/triple intersection lower bounds with exact half-split / 2-cover avoidance sets $U_1, U_2$ (`exists_two_cover_exact`, `exists_halves`) yields closed-form parametric Farkas certificates across ALL Helly orders $m \ge 4$ (`#616`) and the 7-line Fano dual cover (`#644`).
3. **Pure-`Init` Lean 4.36.0 Exact-Witness Compilation (`Track S21h` / `EXP-Q19`):** Zero-dependency formalization over `Fin n → Bool` using `List.finRange` summation, well-founded `Nat.strongRecOn` minimization, and direct pointwise case analysis — compiling cleanly in seconds with `0 sorry`, `0 admit`, `0 native_decide`, and standard axioms only.

---

## 2. Universal Foundation: The $s$-Intersecting Transversal Lemma

**Lemma 0 (`s_intersecting_tau_bound`).** *Let $H$ be a non-empty $r$-uniform hypergraph on a finite vertex set. If $H$ is $s$-intersecting ($s \ge 2$, meaning every $s$-tuple of edges has a common vertex) and $\tau(H) \ge t \ge 1$, then*
$$(s - 1)(t - 1) < r \qquad \Longleftrightarrow \qquad \tau(H) \le \left\lceil \frac{r}{s - 1} \right\rceil.$$

*Proof.* Fix $E_0 \in H$. Suppose for contradiction that $r = |E_0| \le (s - 1)(t - 1)$. Partition/cover $E_0$ by $s - 1$ subsets $U_1, \dots, U_{s-1}$ each of size $\le t - 1$. Since $\tau(H) \ge t$, for each $i \in \{1, \dots, s - 1\}$ there exists an edge $E_i \in H$ disjoint from $U_i$. Then $E_0 \cap E_1 \cap \dots \cap E_{s-1} = \emptyset$, contradicting that $H$ is $s$-intersecting. $\square$

---

## 3. Part I — Erdős Problem #616 (Local $3r - 3$ Transversal Bound)

Let `HasLocal3r3 H r` denote the Erdős–Hajnal–Tuza (1991) condition: every non-empty finite subfamily $f_1, \dots, f_m \in H$ with $\bigcap_{i=1}^m f_i = \emptyset$ satisfies $|\bigcup_{i=1}^m f_i| \ge 3r - 2$ (equivalently, every subhypergraph on $\le 3r - 3$ vertices has $\tau \le 1$).

### 3.1 Automatic 2- and 3-Intersecting Properties

- **`erdos616_two_intersecting`:** For $r \ge 3$, if $E_0 \cap E_1 = \emptyset$ then $|E_0 \cup E_1| \le 2r < 3r - 2$, contradiction. Hence $H$ is 2-intersecting.
- **`erdos616_three_intersecting`:** For $r \ge 3$, if $E_0 \cap E_1 \cap E_2 = \emptyset$, pointwise inclusion-exclusion gives $|E_0 \cup E_1 \cup E_2| + |E_0 \cap E_1| + |E_0 \cap E_2| + |E_1 \cap E_2| = 3r$. Since each pairwise intersection is $\ge 1$, $|E_0 \cup E_1 \cup E_2| \le 3r - 3 < 3r - 2$, contradiction. Hence $H$ is **3-intersecting**.
- **`k_inter_ge_tau`:** If $H$ is $(k+1)$-intersecting and $\tau(H) \ge t$, then every $k$-wise intersection of edges has cardinality $\ge t$ (otherwise an edge avoiding the $k$-wise intersection creates an empty $(k+1)$-wise intersection).

### 3.2 Universal Helly-Order Farkas Inequalities (All $m \ge 4$)

For any Helly order $m \ge 4$, let $q = \min_{g_1, \dots, g_{m-2} \in H} |g_1 \cap \dots \cap g_{m-2}|$, attained by $X = E_1 \cap \dots \cap E_{m-2}$ (when $H$ is $(m-1)$-intersecting, $q \ge t$). Let $\text{excess}(v) = \deg_f(v) - \mathbf{1}_{\cup f}(v)$; for any $m$-tuple $f$ with $\bigcap f = \emptyset$, `HasLocal3r3` gives $\sum_v \text{excess}(v) = mr - |\bigcup f| \le (m-3)r + 2$.

**Theorem 616.A (`erdos616_universal_helly_caseB` — Case B: $t \le q \le 2(t - 1)$).** *Cover $X$ by two subsets $U_1, U_2 \subseteq X$ of exact size $t - 1$, pick edges $E_{m-1}, E_m \in H$ avoiding $U_1, U_2$ respectively, and set $f = (E_1, \dots, E_{m-2}, E_{m-1}, E_m)$. Then $\bigcap f = \emptyset$, and at every vertex $v$:*
$$2(m - 3) I_0(v) + (m - 2) I_1(v) \le 2\,\text{excess}(v) + \bigl(m(m - 4) + 2\bigr) Y_t(v),$$
*where $I_0 = \mathbf{1}_{X}$, $I_1 = \sum_{j=1}^{m-2} \bigl(\mathbf{1}_{\cap_{i \ne j, m} f_i} + \mathbf{1}_{\cap_{i \ne j, m-1} f_i}\bigr)$, and $Y_t = \mathbf{1}_{\cap_{i \ne m} f_i} + \mathbf{1}_{\cap_{i \ne m-1} f_i}$. Summing over $v$ using $\sum I_0 = q$, $\sum I_1 \ge 2(m-2)q$, $\sum Y_t \le 2(q - (t-1))$, and the exact polynomial identity $2(m-3) + 2(m-2)^2 = 2(m-1) + 2(m(m-4)+2)$ yields:*
$$2(m - 1)\, q + 2\bigl(m(m - 4) + 2\bigr)(t - 1) \le 2(m - 3)\, r + 4.$$

**Theorem 616.B (`erdos616_universal_helly_caseA` — Case A: $H$ not $m$-intersecting, arbitrary $q$).** *Pick any $m$-tuple $f$ with $\bigcap f = \emptyset$, and let $\text{pairSum}(v) = \sum_{a \ne b} \mathbf{1}_{\cap_{i \ne a, b} f_i}(v)$. Then $\sum_v \text{pairSum}(v) \ge m(m-1)q$, and at every vertex $v$ (checked by the number of missed edges $k \in \{1, 2, \ge 3\}$):*
$$(m - 2)\,\text{pairSum}(v) \le 2(m - 1)\,\text{excess}(v).$$
*Summing and canceling $m - 1 > 0$ yields:*
$$m(m - 2)\, q \le 2(m - 3)\, r + 4.$$

#### Exact Coefficient Table across All Helly Orders $m \ge 4$

| Helly Order $m$ | Regime of $H$ | Case B ($t \le q \le 2t - 2$, set $q \ge t$) | Case A ($q \ge 2t - 1$) | Asymptotic Slope $t / r$ | Strictly $< \frac{3}{16} = 0.1875$? |
| :---: | :--- | :--- | :--- | :---: | :---: |
| $m = 4$ | 3-int, not 4-int | $3s + 2t \le r + 4 \implies 5t \le r + 4$ (and $s \ge \frac{10}{9}t \implies 16t \le 3r + 12$) | $4s \le r + 2 \implies 8t \le r + 6$ | $\frac{1}{5}$ ($\frac{3}{16}$ if $s \ge \frac{10}{9}t$) | Closed for $s \ge \frac{10}{9}t$ |
| $m = 5$ | 4-int, not 5-int | $11t \le 2r + 9$ | $15t \le 2r + 9$ (from $15q \le 4r+4$) | $\frac{2}{11} \approx 0.1818$ | **YES** ($\frac{2}{11} < \frac{3}{16}$) |
| $m = 6$ | 5-int, not 6-int | $19t \le 3r + 16$ | $24t \le 3r + 14$ (from $24q \le 6r+4$) | $\frac{3}{19} \approx 0.1579$ | **YES** ($\frac{3}{19} < \frac{2}{11}$) |
| $m = 7$ | 6-int, not 7-int | $29t \le 4r + 25$ | $70t \le 8r + 39$ (from $35q \le 8r+4$) | $\frac{4}{29} \approx 0.1379$ | **YES** ($\frac{4}{29} < \frac{2}{11}$) |
| $m \ge 8$ | 7-intersecting | Lemma 0: $6(t - 1) < r$ | Lemma 0: $6(t - 1) < r$ | $\frac{1}{6} \approx 0.1667$ | **YES** ($\frac{1}{6} < \frac{2}{11}$) |

### 3.3 Main Closure Theorems for Erdős #616

**Main Theorem 616.1 (`erdos616_four_intersecting_closure` — Complete Unconditional Closure of ALL 4-Intersecting Hypergraphs Strictly Below $\frac{3}{16}r$).** *For EVERY $r \ge 3$ and EVERY non-empty 4-intersecting $r$-uniform hypergraph $H$ satisfying `HasLocal3r3 H r` with $\tau(H) \ge t \ge 2$:*
$$11\, t \le 2\, r + 9.$$
*Consequently, every 4-intersecting hypergraph satisfies $\tau(H) \le \lfloor (2r + 9)/11 \rfloor < \frac{3}{16}r$ for all $r \ge 176$. In particular, any hypergraph matching or exceeding `EHT91`'s $\frac{3}{16}r$ construction MUST fail to be 4-intersecting (Helly order $m = 4$).*

*Proof.* Split on whether $H$ is 5-, 6-, or 7-intersecting; apply Theorems 616.A/616.B for $m \in \{5, 6, 7\}$ and Lemma 0 for $s = 7$. Every single one of the 7 resulting integer inequalities implies $11t \le 2r + 9$ for all $r \ge 3, t \ge 2$ (verified in Lean 4 by `omega` and independently in Oracle B for all $r \in [3, 399]$). $\square$

**Main Theorem 616.2 (`erdos616_full_pairwise_closure` + `erdos616_m4_triple_bound` — Closure Outside the Knife-Edge Window $s \in [t, \frac{10}{9}t)$).** *For EVERY $r \ge 3$ and EVERY non-empty $r$-uniform hypergraph $H$ satisfying `HasLocal3r3 H r` with $\tau(H) \ge t \ge 2$ and minimum pairwise intersection $s = \min_{A, B \in H} |A \cap B|$:*
1. *(Clean recovery of `EHT91`)* $5t \le r + 4$ unconditionally.
2. *(Closure at exact conjectured constant $\frac{3}{16}$)* If $9s \ge 10t$, then $16t \le 3r + 12$.
3. *(Knife-edge triple closure)* For ANY 4 edges $E_0, E_1, E_2, E_3 \in H$ with $E_0 \cap E_1 \cap E_2 \cap E_3 = \emptyset$, the exact pointwise inequality
   $$\mathbf{1}_{E_0 \cap E_1} + \mathbf{1}_{E_1 \cap E_2} + \mathbf{1}_{E_1 \cap E_3} + 2\,\mathbf{1}_{E_0 \cap E_2 \cap E_3} \le \deg_f - \mathbf{1}_{\cup f}$$
   yields $3s + 2\max(|E_0 \cap E_2 \cap E_3|, |E_1 \cap E_2 \cap E_3|) \le r + 2$. Thus whenever $6\max(y_0, y_1) \ge 7t$, we immediately obtain $16t \le 3r + 6$.

**Main Theorem 616.3 (`erdos616_complement_star_rigidity` — Complement-Design Star Rigidity on $[3t - 1]$).** *For EVERY $t \ge 2$, let $H$ be a $t$-uniform hypergraph on $[3t - 1]$ such that (i) every $(t - 1)$-subset of $[3t - 1]$ is contained in some edge of $H$, and (ii) no 3 edges of $H$ cover $[3t - 1]$. Then $H$ is a **star**: there exists a universal center $c \in [3t - 1]$ belonging to EVERY edge of $H$.*

*Proof.* Fix any edge $E_0 \in H$ and let $R = [3t - 1] \setminus E_0$ ($|R| = 2t - 1$). Every edge $E$ containing a $(t-1)$-subset $T \subset R$ must have its unique extra vertex $a(T) \in E_0$ (otherwise $R \setminus E$ has size $t-1$, so an edge $E_2$ covering it satisfies $E_0 \cup E \cup E_2 = [3t - 1]$, contradicting (ii)). Whenever $T_1, T_2 \subset R$ are disjoint $(t-1)$-subsets, $a(T_1) = a(T_2)$ (otherwise $E_1 \cap E_2 = \emptyset$, leaving complement $T_3$ of size $t-1$ whose covering edge $E_3$ covers $[3t - 1]$ with $E_1, E_2$). For any two $(t-1)$-subsets $T, T' \subset R$ differing by a single swap ($|T \cup T'| = t$), $T_3 = R \setminus (T \cup T')$ has size $t-1$ and is disjoint from both, forcing $a(T) = a(T_3) = a(T')$. By induction on $|T \setminus T_0|$ (2-step connectivity of the Kneser graph $KG(2t-1, t-1)$), every $(t-1)$-subset of $R$ shares the same extra vertex $c \in E_0$. Finally, any edge $E' \in H$ missing $c$ cannot lie inside $R$, so $|R \setminus E'| \ge t > t - 1$; picking $T_1 \subset R \setminus E'$ of size $t-1$ gives $E_1 = T_1 \cup \{c\}$ disjoint from $E'$, and covering $[3t-1] \setminus (E' \cup E_1)$ of size $t-1$ yields a 3-edge cover, contradiction. $\square$

*Structural significance:* Complementing an `EHT91`-type core-plus-private construction on $3t - 1$ core vertices yields a $t$-uniform covering design of $(t-1)$-subsets with no 3-edge cover; Star Rigidity collapses it to a star, forcing $M_4(H) = \lfloor (t+1)/3 \rfloor$ and ruling out all $[3t-1]$-core constructions above $\frac{3}{16}r$.

### 3.4 Exact $k$-Edge Symmetric All-4-Empty Venn LP & Knife-Edge Obstruction

For $k \ge 4$ edges with every 4-tuple having empty intersection, every pair intersecting in $\ge 1$ (normalized to $t = 1$), and every 4-union $\ge 3r - 2$, exact rational LP optimization (verified in Oracle A for $k = 4, \dots, 12$) gives the exact closed form:
$$r_{\min}(k) = 6 - \frac{4}{k - 2} \qquad (k \ge 4).$$
- At $k = 6$: $r_{\min}(6) = 5$ (matches $\frac{1}{5}r$!).
- At $k = 7$: $r_{\min}(7) = \frac{26}{5} = 5.2 \implies \tau \le \frac{5}{26}r < \frac{1}{5}r$!
- At $k = 8$: $r_{\min}(8) = \frac{16}{3} \implies \tau \le \frac{3}{16}r$ (the exact `EHT91` lower bound!).

**Exact Obstruction for `#616` Full Solve:** Inside the remaining narrow knife-edge window $m = 4$, $s \in [t, \frac{10}{9}t)$, and $\max(y_0, y_1) < \frac{7}{6}t$, BOTH a 5-edge pentagon ($C_5 / \overline{C_5}$) configuration and the $k = 6$ symmetric triple configuration satisfy every pairwise and 4-union LP constraint at $r = 5t$ (whereas forcing a 7th all-4-empty edge immediately breaks $\frac{1}{5}$ to $\frac{5}{26}$). Moreover, non-Corner-A private edge families $\{C_v\}$ can admit Hadamard-like pairwise intersections $|C_u \cap C_v| = t$. Breaking $\frac{1}{5}$ unconditionally therefore requires forcing either a 7-edge all-4-empty (or non-4-empty degree-bounded) configuration inside this exact knife-edge window.

---

## 4. Part II — Erdős Problem #644 (Property $P(7, 2)$ and $f(k, r)$)

Let `HasP72 H` denote property $P(7, 2)$: every 7 edges of $H$ admit a 2-vertex transversal.

### 4.1 Main Theorems for Erdős #644

**Main Theorem 644.1 (`erdos644_fano_static_killing` — Sharpened Fano Static Killing Lemma).** *For EVERY finite hypergraph $H$ satisfying `HasP72 H` with $\tau(H) \ge t$, and ANY three edges $E_0, E_1, E_2 \in H$ with $E_0 \cap E_1 \cap E_2 = \emptyset$:*
$$t \le \left\lfloor \frac{|E_0 \cup E_1 \cup E_2|}{2} \right\rfloor + 1.$$
*(Strictly sharpens the naive $+2$ bound to $+1$ via an exact 3-part partition of $U = E_0 \cup E_1 \cup E_2$.)*

*Proof.* Partition $U = P_0 \sqcup P_1 \sqcup P_2$ into three pairwise-disjoint sets: $P_0 = U \setminus E_0$, $P_1 = E_0 \setminus E_1$, $P_2 = E_0 \cap E_1$ (since $E_0 \cap E_1 \cap E_2 = \emptyset$, $P_2$ misses $E_2$). Split each $P_i = A_i \sqcup B_i$ into exact halves with $|A_i| = \lfloor |P_i|/2 \rfloor$ and $|B_i| = \lceil |P_i|/2 \rceil$. Form the four Fano-complement forbidden sets:
$$F_3 = A_0 \cup A_1 \cup A_2,\quad F_4 = A_0 \cup B_1 \cup B_2,\quad F_5 = B_0 \cup A_1 \cup B_2,\quad F_6 = B_0 \cup B_1 \cup A_2.$$
Observe that $2|F_3| \le |U|$ and $2|F_j| \le |U| + 2$ for $j \in \{4, 5, 6\}$ (as at most two $\lceil |P_i|/2 \rceil$ terms occur in each $F_j$, contributing at most $+2$ total!). Hence if $t \ge \lfloor |U|/2 \rfloor + 2$, then $|F_j| < t$ for all $j \in \{3, 4, 5, 6\}$, yielding four edges $E_3, E_4, E_5, E_6 \in H$ with $E_j \cap F_j = \emptyset$. Every vertex $v \in V$ misses one of the 7 lines of the Fano plane $PG(2, 2)$ on $\{0, 1, \dots, 6\}$:
$$\{0,1,2\},\; \{0,3,4\},\; \{0,5,6\},\; \{1,3,5\},\; \{1,4,6\},\; \{2,3,6\},\; \{2,4,5\}.$$
Since any two Fano lines intersect, no pair $\{x, y\}$ can hit all 7 edges $E_0, \dots, E_6$, contradicting `HasP72 H`. $\square$

**Main Theorem 644.2 (`erdos644_alpha_half_closure` — Theorem A: Complete Closure of $\alpha \ge 1/2$ at Exact Constant $\frac{3}{4}$).** *For EVERY non-empty $k$-uniform hypergraph $H$ satisfying `HasP72 H` and $\tau(H) \ge t \ge 1$, if every pair of edges satisfies $2|E \cap E'| \ge k$ (i.e., pairwise intersection ratio $\alpha(H) \ge 1/2$), then:*
$$t \le \left\lfloor \frac{3k}{4} \right\rfloor + 1.$$
*This matches Füredi–Kostochka–West's lower bound $f(4m, 7) \ge 3m + 1$ to the exact integer!*

*Proof.* If $H$ is 3-intersecting, Lemma 0 gives $2(t - 1) < k \implies t \le \lfloor k/2 \rfloor + 1 \le \lfloor 3k/4 \rfloor + 1$. Otherwise pick $E_0, E_1, E_2 \in H$ with $E_0 \cap E_1 \cap E_2 = \emptyset$. Inclusion-exclusion gives $|E_0 \cup E_1 \cup E_2| = 3k - |E_0 \cap E_1| - |E_0 \cap E_2| - |E_1 \cap E_2| \le \frac{3}{2}k$. Applying Theorem 644.1 immediately yields $t \le \lfloor \frac{3}{2}k / 2 \rfloor + 1 = \lfloor 3k/4 \rfloor + 1$. $\square$

### 4.2 Companion Exact Lower Bounds & Obstruction Diagnostics for #644

- **Universal Lower Bound for All $r \ge 3$:** Letting $\gamma(r) = \max\{1 - p : \exists\text{ }p\text{-uniform hypergraph with }P(r, 2)\text{ on }[N]\}$ via complete uniform hypergraphs $\binom{[N]}{k}$, we obtain $f(k, r) \ge \lceil \frac{\gamma(r)}{1 - \gamma(r)} k \rceil$ with exact values $\gamma(3) = \gamma(4) = \frac{1}{2}$, $\gamma(5) = \gamma(6) = \frac{2}{5}$, and $\gamma(7) = \frac{3}{7} \implies \frac{\gamma(7)}{1 - \gamma(7)} = \frac{3}{4}$ (verified in Oracle A; bitmask-verified on $\binom{[6]}{4}$ vs $\binom{[7]}{4}$ in Oracle B).
- **Exact Obstructions Diagnosed (Preventing False Full-Solve Claims):**
  1. *Unbounded Fractional Transversal $\tau^*(H)$ under $P(r, 2)$:* Although $\tau(H) \le \lfloor (\tau^*(H) - 1)k \rfloor + 1$ holds universally, the hyperplane hypergraph of $PG(\lceil r/2 \rceil, q)$ satisfies $P(r, 2)$ while $\tau^* \to \infty$ as $q \to \infty$, refuting any bounded-$\tau^*$ proof route.
  2. *Static 5-Edge AM-GM Barrier & Adaptive 4-Edge Rectangle Wall ($\alpha < 1/2$):* On disjoint edges $E_1 \cap E_2 = \emptyset$, static 5-edge covering hits the AM-GM wall $c \ge 2/\sqrt{5} \approx 0.8944 > 7/8$. The 4-edge rectangle configuration $E_1 = A \sqcup B, E_2 = C \sqcup D, E_3 = A \sqcup C, E_4 = B \sqcup D$ simultaneously saturates Fano killing and adaptive rectangle covering at $7/8$ (0 of 67,501 2-class and 12 3-class continuous templates exceed $3/4$, and bipartite $P(5, (1, 1))$ yields a complete 208-antichain classification).
  3. *Part 2 Vertex Blow-Up Failure:* Naive 2-layer vertex blow-up $H^{(2)}$ breaks $P(r, 2)$ even on two stars ($\tau = 2$, splitting $\{1_0, 1_1, 2_0, 2_1\}$ across 4 edges), obstructing elementary submultiplicativity for $\lim_k f(k, r)/k$.

---

## 5. Verification Receipts (Lean 4.36.0 + Dual Zero-Shared-Code 3x R4 Python Oracles)

### 5.1 Lean 4 Formalization (`lean_erdos_616_644/Erdos616And644.lean`)

- **Toolchain:** Pure-`Init` `leanprover/lean4:v4.36.0` (zero external dependencies in `lakefile.toml`).
- **Build & Independent Kernel Verification:** `lake build` RC=0 (4 jobs, **0 errors, 0 warnings**, `2330` lines pure-`Init` Lean `4.36.0`); `lake env $HOME/.local/bin/leanchecker --fresh Erdos616And644` RC=0; forbidden-token grep scan `sorry=0, admit=0, axiom=0, native_decide=0, unsafe=0`.
- **Theorem & Axiom Audit (`#print axioms`):** All 13 core theorems (`s_intersecting_tau_bound`, `erdos616_two_intersecting`, `erdos616_three_intersecting`, `erdos616_universal_helly_caseB`, `erdos616_universal_helly_caseA`, `erdos616_m4_farkas_bound`, `erdos616_m4_large_s`, `erdos616_m4_triple_bound`, `erdos616_four_intersecting_closure`, `erdos616_full_pairwise_closure`, `erdos616_complement_star_rigidity`, `erdos644_fano_static_killing`, `erdos644_alpha_half_closure`) use **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### 5.2 Dual Zero-Shared-Code Exact Python Oracles (3x R4 Parity)

Both scripts were audited via Python AST inspection for **zero float literals**, **zero `float()` calls**, **zero bare `assert` statements**, **zero `__pycache__`**, and **zero shared code**, and executed under all three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical passing outputs:

| Oracle | Arithmetic & Method | Independent Verification Scope | Adversarial Negative Controls | 3x R4 Parity |
| :--- | :--- | :--- | :--- | :---: |
| `oracle_a_616_644.py` (338 lines) | Exact `fractions.Fraction` simplex LP solver (`0` floats) | Exact Venn LP match for `#616` Helly orders $m = 4..8$, $q \in \{1, \frac{10}{9}, \frac{6}{5}, \frac{3}{2}, 2\}$; exact $k$-edge all-4-empty formula $r_{\min}(k) = 6 - \frac{4}{k-2}$ ($k = 4..12$); `EHT91` ($\frac{3}{16}$) & 4-int ($\frac{8}{45} \le \frac{2}{11}$); `#644` exact $\gamma(r)$ ($r = 3..7$) & universal lower bound. | 3 explicit adversarial negative controls (perturbed `#616` LP infeasible, violated `EHT91` local bound rejected, missing-line `#644` Fano defect rejected). | **PASS** (3/3 identical) |
| `oracle_b_616_644.py` (244 lines) | Pure `int` + bitmasks (`0` floats, `0` true divisions) | Exhaustive $2^m$ truth-table proof of ALL `#616` pointwise Farkas identities for $m = 4..8$; exact integer check of all 7 branches $\implies 11t \le 2r + 9$ for $r = 3..399$; exhaustive 1024-graph $t = 2$ Star Rigidity (5 stars, 0 non-stars) + $KG(2t-1, t-1)$ connectivity ($t = 2..5$); `#644` Fano 7-line intersection, $31^3$ rounding triples, Theorem A, and bitmask $\binom{[6]}{4}$ vs $\binom{[7]}{4}$ $P(7,2)$ check. | Explicit $N = 6$ ($3t$, not $3t - 1$) non-star $C_6$-complement control passing 3-cover avoidance, and $\binom{[7]}{4}$ non-$P(7,2)$ bitmask rejection. | **PASS** (3/3 identical) |

### 5.3 SHA-256 Artifact Integrity Table

| Artifact | Lines | SHA-256 |
| :--- | :---: | :--- |
| `lean_erdos_616_644/Erdos616And644.lean` | 2330 | `39c3ee9b7094f0fae52fa1fd109dc41ad7200184828d92a8ccef3fbd07a88808` |
| `oracle_a_616_644.py` | 338 | `7b2bd6e62f123edc81a7709957e32a2e996faa6ed6f7ef17930720460794edea` |
| `oracle_b_616_644.py` | 244 | `a104c2f4e08deafaec22fd95885dcfbdecda48533dd02c40467d3b59588c403d` |
| `sop19_interpose_616.json` | 213 | `c162d862fe47801779a9d2eb43d0b08cb9fd29cdb7fe62c81b509029a7fdc3f5` |
| `sop19_interpose_644.json` | 213 | `af6a8e9d68a76e7a5b0def579135a397cb552f826b1af94cac9aef032970ae1b` |
