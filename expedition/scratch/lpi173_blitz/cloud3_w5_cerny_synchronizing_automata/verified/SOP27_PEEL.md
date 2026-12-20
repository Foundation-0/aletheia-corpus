# SOP-27 Peel — Synchronizing Automata Under Forward Interval Maps & Bounded Rotations (`cloud3_w5`)

## Core Mechanism
- **Base invariant (`track`, `lower`):** Tracking accumulated interval displacement $g$ and total rotation displacement $a = \operatorname{dist}(w)$ along the adversarial start state $x \equiv y + 1 - a \pmod n$ forces $g \ge n - 1$, yielding $\operatorname{gates}(w) \ge m + 1$ ($m = \lfloor (n-2)/k \rfloor$) and $a \ge m(n-k)$. Under $rd = n-k$, combining with $a + \operatorname{gates}(w)\cdot d \le |w|\cdot d$ matches $W = b(a_d^r b)^m$ of length $1 + m(r+1)$.
- **Why arbitrary nonmonotone forward maps do not help:** Any forward map $x \le f(x) \le k$ on $[0, k-1]$ fixing $[k, n-1]$ increments $g$ by $v = \min(k-q, f(q)) \le k - q$, preserving both $g \le \operatorname{gates}(w)\cdot k$ and $g \le t k + \min(q, k)$ independently of how other states are reordered inside $[0, k]$.

## SOP-27 Peel Findings
1. **Explicit Černý reduction (`cerny_letter_dichotomy`, `cerny_reduction`):**
   - At $k = d = 1$ and $n \ge 2$, every letter in `Letter n 1 1` acts as identity, $+1 \bmod n$, or the Černý merge $0 \mapsto 1$ fixing $x \ge 1$.
   - The formula collapses identically to $\operatorname{rt}(n, 1, 1) = (n - 2)(n - 1 + 1) + 1 = (n - 1)^2$.
2. **Breaking the $d \mid (n - k)$ wall — Unconditional exact formula (`trackGen`, `lowerGen`, `thresholdGen`):**
   - When $d \nmid (n - k)$, the base displacement bound amortizes partial rotations across rounds, giving only $1 + m + \lceil m(n-k)/d \rceil$.
   - Exact subset-BFS across 443 triples ($n \le 14, k \le 4, d \le n + 1$) and 222 audited triples ($n \le 12$) revealed zero cases below $1 + m(1 + \lceil (n-k)/d \rceil)$ — e.g. at $(n, k, d) = (4, 1, 2)$, exact $\operatorname{rt} = 7 > 6$.
   - **Invariant upgrade:** Replacing `dist w` by discrete rotation-letter count `rots w` and tracking ceiling progress $\phi(q) = \lceil (q-k)_+ / d \rceil$ in `budgetGen`:
     - On a wraparound landing at $q' \ge k$, keep the lap counter $t$ unchanged (since $\min(q', k) = k \ge \min(q, k)$ and $\phi(q') \le \phi(q) + 1$ for both $d < n-k$ and $d \ge n-k$).
     - On a wraparound landing inside $[0, k-1]$, increment $t \mapsto t + 1$; since $\phi(q') = 0$ and $q + s \ge n \implies q - k \ge (n - k) - d$, we get $\lceil (n-k)/d \rceil \le \phi(q) + 1$ unconditionally.
   - Matching witness `wordGen` replaces `replicate r a_d` with `rotBlock` of length $\lceil (n-k)/d \rceil$ and exact total shift $n - k$, closing the unconditional theorem for ALL $1 \le k < n$ and ALL $d \ge 1$ (including $d \ge n - k$, giving $\operatorname{rt}(n, k, d) = 1 + 2\lfloor(n-2)/k\rfloor$).

## Remaining Frontier Walls
- Allowing backward interval maps ($f(x) < x$), bidirectional rotations ($\pm s$), or disjoint active intervals breaks forward monotonicity of the lifted displacement $g$ and remains open.
- **LPI174_ESCALATE: YES** — unconditional removal of both $d \mid (n-k)$ and $d \le n-k$ strictly strengthens the base theorem via a genuinely sharper non-amortizable discrete invariant, and bidirectional / multi-interval generalizations are natural next targets.
