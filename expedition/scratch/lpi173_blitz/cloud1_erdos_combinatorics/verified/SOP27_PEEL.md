# SOP-27 Peel: Mechanism, $V_9(t)$ Obstruction, Universal $(s, q)$ Local-Rounding Law, and Exact 4-Edge Bonus Family

## 1. Core Mechanism Audit (3-Edge Case, $s = 3$)

Let $P_s(v, w, u)$ denote the maximum number of distinct $w$-element subsets (blocks) $B_1, \dots, B_b \subseteq [v]$ with every $s$ distinct blocks intersecting in at most $u$ points.

- **Exact complementation bridge:** Setting $E_i = [v] \setminus B_i$ yields $b$ distinct $(v-w)$-subsets of $[v]$ satisfying $|E_{i_1} \cup \dots \cup E_{i_s}| = v - |B_{i_1} \cap \dots \cap B_{i_s}|$. Avoiding $s$ edges on at most $v - u - 1$ vertices is equivalent to $|B_{i_1} \cap \dots \cap B_{i_s}| \le u$, so
  $$P_s(v, w, u) = \operatorname{ex}_{v-w}\bigl(v,\, \mathcal{F}(v - u - 1, s; v - w)\bigr).$$
- **Why local per-block rounding strictly beats the published generalised second Johnson bound (arXiv:2410.22607):**
  For $s = 3$, the global Johnson bound sums the convex chord $\binom{d}{3} \ge 3d - 8$ over all $v$ points:
  $$u\binom{b}{3} \ge \sum_{x \in [v]} \binom{d(x)}{3} \ge 3bw - 8v \iff 8v \ge 3bw - u\binom{b}{3}.$$
  Splitting the incidence sum by block $i \in [b]$ instead tracks $\operatorname{cost}(d) = (d-1)(d-2) = 2\binom{d-1}{2}$ and $\operatorname{fee}(d) = \lfloor (\operatorname{cost}(d) + 2)/4 \rfloor$, which satisfies the pointwise inequality $5d \le 12 + d \cdot \operatorname{fee}(d)$ (tight at $d \in \{3, 4\}$) and $4\operatorname{fee}(d) \le \operatorname{cost}(d) + 2$. Summing over $x \in B_i$ yields an integer $\sum_{x \in B_i} \operatorname{fee}(d(x))$, allowing a **per-block integer floor**:
  $$\sum_{x \in B_i} \operatorname{fee}(d(x)) \le L_3(b, w, u) := \left\lfloor \frac{(b-1)(b-2)u + 2w}{4} \right\rfloor \implies 12v \ge b\bigl(5w - L_3(b, w, u)\bigr).$$
  Whenever $(b-1)(b-2)u + 2w \equiv 2 \pmod 4$, every block drops $1/2$ in the floor, shaving $b/2$ total fee and tightening the lower bound on $v$ by exactly $b/24$ vertices over the unrounded bound.
- **Exact 3-edge thresholds ($w = 10 + 15t,\; u = 1 + t,\; t \ge 0$):**
  - $b = 7$ at $v = 22 + 35t$: global Johnson slack is $u\binom{7}{3} - (v + 3r) = 1 \ge 0$ (allows $b=7$), whereas $30(1+t)+2(10+15t) \equiv 2 \pmod 4$ gives $7(5w - L_3) - 12v = 2 > 0$, proving $P(v,w,u) = 6$ for $20+35t \le v \le 22+35t$ and $V_7(t) = 23 + 35t$.
  - $b = 8$ at $v = 23 + 38t$: global Johnson slack is $0$ (allows $b=8$), whereas $42(1+t)+2(10+15t) \equiv 2 \pmod 4$ gives $8(5w - L_3) - 12v = 4 > 0$, proving $P(v,w,u) = 7$ for $23+35t \le v \le 23+38t$ and $V_8(t) = 24 + 38t$.

## 2. Peel of $V_9(t)$ for $s = 3$, $w = 10 + 15t$, $u = 1 + t$

- **At $t = 0$:** `ThreeEdges.seven 0 23` gives $P(23, 10, 1) = 7 < 9$ while `ThreeEdges.jump` gives $P(24, 10, 1) \ge 9$, fixing $V_9(0) = 24$ (a direct jump $7 \to \ge 9$, skipping $8$).
- **For general $t \ge 0$:** Applying `ThreeEdges.bound` at $b = 9$ yields $24v \ge 558 + 963t + 9(t \bmod 2)$, i.e.
  $$V_9^{\mathrm{loc}}(t) = \left\lceil \frac{186 + 321t + 3(t \bmod 2)}{8} \right\rceil \quad\text{vs.}\quad V_9^{\mathrm{joh}}(t) = \left\lceil \frac{186 + 321t}{8} \right\rceil.$$
- **Two structural obstructions prevent a simple single-step linear $V_9(t) = 24 + ct$:**
  1. **Fractional slope:** The lower bound has asymptotic slope $321/8 = 40.125 \notin \mathbb{Z}$. Any single additive step matrix $(b=9, w=15, u=1)$ satisfies $12v \ge 9(75 - \lfloor 86/4\rfloor) = 486 \implies v \ge 41 > 40.125$, so matching the lower bound requires a period-8 (weight $120$, $v = 321$, $u = 8$) construction rather than a single repeated block.
  2. **Mod-8 congruence window:** Since $56(1+t) + 2(10+15t) = 76 + 86t \equiv 2t \pmod 4$, per-block rounding only triggers for odd $t$, adding $+3/8$ to the unrounded lower bound on $v$. Checking $186 + 321t \pmod 8$ for odd $t$ gives residues $3, 5, 7, 1$ for $t \equiv 1, 3, 5, 7 \pmod 8$ respectively; hence $V_9^{\mathrm{loc}}(t) > V_9^{\mathrm{joh}}(t)$ **if and only if $t \equiv 5 \pmod 8$**, where $V_9^{\mathrm{loc}}(8k+5) = 225 + 321k$ beats $V_9^{\mathrm{joh}}(8k+5) = 224 + 321k$ by $+1$.

## 3. Universal $(s, q)$ Generalization ($s \ge 3$ Forbidden Edges, Any Degree Pivot $q \ge s$)

The block-splitting local-rounding method generalizes **universally** to every $s \ge 3$ and every integer degree pivot $q \ge s$:

Let $a_d = \binom{d-1}{s-1}$ ($a_0 = 0$), $M = \binom{q-1}{s-2}$, $c = (-a_q) \bmod M \in \{0, \dots, M-1\}$, $f_q = (a_q + c)/M \in \mathbb{Z}_{\ge 1}$, and
$$\operatorname{fee}_{s,q}(d) := \left\lfloor \frac{\binom{d-1}{s-1} + c}{M} \right\rfloor.$$
Because the forward difference $\Delta a_d = \binom{d-1}{s-2}$ is non-decreasing with $\Delta a_q = M$ and $M \mid (a_q + c)$:
1. $\operatorname{fee}_{s,q}(d) \ge f_q + d - q$ for every $d \in \mathbb{Z}_{\ge 0}$, with equality at $d \in \{q, q+1\}$.
2. Multiplying by $d \ge 0$ and applying $(d - q)(d - q - 1) \ge 0$ yields the exact pointwise inequality
   $$(f_q + q + 1)\,d \le q(q+1) + d \cdot \operatorname{fee}_{s,q}(d),$$
   tight precisely at $d \in \{q, q+1\}$.
3. Summing $\binom{d(x)-1}{s-1}$ over $x \in B_i$ gives $\sum_{x \in B_i} \operatorname{fee}_{s,q}(d(x)) \le L_{s,q}(b, w, u) := \left\lfloor \frac{\binom{b-1}{s-1} u + c w}{M} \right\rfloor$, and hence
   $$q(q+1)\,v \ge b\Bigl((f_q + q + 1)\,w - L_{s,q}(b, w, u)\Bigr).$$
4. Whenever $\binom{b-1}{s-1}u + cw \equiv r \pmod M$ ($1 \le r < M$), the per-block floor improves the unrounded $(s, q)$ generalised second Johnson bound by exactly $\Delta v = \frac{r}{q(q+1)M}\,b$ vertices (recovering $\frac{b}{24}$ at $s=3, q=3, r=1$ and giving up to $\frac{b}{30}$ at $s=4, q=4, r=2$).

## 4. Exact Bonus Theorem Included in Lean 4.36.0 (`FourEdges`)

Specializing to $s = 4, q = 4$ ($M = 3, c = 2, f_4 = 1$) yields
$$20v \ge b\bigl(6w - L_4(b, w, u)\bigr), \qquad L_4(b, w, u) = \left\lfloor \frac{(b-1)(b-2)(b-3)u + 12w}{18} \right\rfloor,$$
formalized in Pure-Init Lean 4.36.0 as `FourEdges.bound4` together with an **infinite exact 4-edge threshold family** for $w = 6 + 20t,\; u = 1 + t$ ($t \ge 0$):
- **`FourEdges.six4`:** $P_4(9 + 35t,\, 6 + 20t,\, 1 + t) = 6$ for all $t \ge 0$ (witnessed by the complement-incidence of $K_{3,3}$ plus $t$ copies of the 35-point complete 4-subset step $T_4$). At $v = 9 + 35t$, the unrounded 4-edge generalised second Johnson bound $15v \ge 4bw - u\binom{b}{4}$ leaves constant slack $+2$ for every $t \ge 0$ ($135 + 525t \ge 133 + 525t$) and fails to exclude $b = 7$, whereas local rounding excludes $b \ge 7$ via $180 + 700t < 182 + 700t$.
- **`FourEdges.seven4Lower`:** $P_4(v,\, 6 + 20t,\, 1 + t) \ge 7$ for all $v \ge 10 + 35t$, establishing the exact minimum order $V_7^{(4)}(t) = 10 + 35t$ for every $t \ge 0$.
- **`FourEdges.seven4`:** $P_4(v,\, 6 + 20t,\, 1 + t) = 7$ for all $t \ge 1$ and $10 + 35t \le v \le 8 + 38t$.
