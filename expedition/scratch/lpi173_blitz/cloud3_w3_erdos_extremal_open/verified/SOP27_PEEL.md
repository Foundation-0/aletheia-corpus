# SOP-27 Why-Peel — Towell's Fourth Conjecture Infinite Subfamily ($R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1$)

- **LPI174_ESCALATE:** `YES`

## Bare Combinatorial Mechanism

For $k = 4t - 1$ ($t \ge 3$), $R_2^{\neq}(k)$ is the smallest $N$ forcing pairwise distinct monochromatic $x, y, z, w \in [1, N]$ with $x + y = z + kw$. The exact threshold $N = 4t^2 + 2t + 1 = (k^2 + 4k + 7)/4$ is fixed by two tight complementary mechanisms:

1. **Lower bound via isolated-multiple red block + distinct-variable blue jump (`lower`):**
   Colour $\mathrm{Red} = [1, 2t] \cup \{k, 2k\}$ and $\mathrm{Blue} = [1, 4t^2 + 2t] \setminus \mathrm{Red}$.
   - *Blue obstruction:* Every blue integer satisfies $v \ge 2t + 1$, so any distinct blue pair $(z, w)$ gives $z + kw \ge (2t + 2) + (4t - 1)(2t + 1) = 8t^2 + 4t + 1$ (and even without $z \ne w$, $z + kw \ge 8t^2 + 4t$). Meanwhile distinct $x, y \le 4t^2 + 2t$ satisfy $x + y \le 8t^2 + 4t - 1 < 8t^2 + 4t$.
   - *Red obstruction:* Distinct $x, y \in \mathrm{Red}$ satisfy $x + y \le k + 2k = 3k$, ruling out $w \ge 3$ (since $z + 3k \ge 1 + 3k$). At $w = 2$, $x + y = z + 2k \ge 1 + 2k > k + 2t$ forces $2k \in \{x, y\}$, hence $y = z$ (forbidden by distinctness). At $w = 1$, distinct $x, y \le 2t$ give $x + y \le 4t - 1 = k < z + k$, forcing $\{x, y\} \cap \{k, 2k\} \ne \emptyset$: $k \in \{x, y\}$ forces $y = z$, and $2k \in \{x, y\}$ forces $z = y + k \in [k + 2, 6t - 1] \cup \{2k\}$, which misses $\mathrm{Red} \setminus \{2k\}$ completely because $(k, 2k)$ is empty in $\mathrm{Red}$.
2. **Upper bound via a 21-point affine UNSAT core (`upper`):**
   At $N = 4t^2 + 2t + 1$, the top blue-ceiling equation $(N - 1) + N = (2t + 2) + (4t - 1)(2t + 1)$ crosses the threshold. Combining it with 65 further affine equations over 21 parametric integers in $[1, N]$ — thirteen low points $\{1, 2, t, t+1, t+2, 2t-1, 2t, 2t+1, 2t+2, 3t+1, 4t, 5t-1, 5t+1\}$ and eight high points $\{N-4t-1, N-4t+1, N-3t-1, N-3t+1, N-2t, N-2, N-1, N\}$ — produces a fixed 66-edge 4-uniform hypergraph that is 2-colour-UNSAT. Because all 21 affine points remain pairwise distinct inside $[1, N]$ for every $t \ge 3$, one finite Boolean refutation settles the entire infinite family $t \ge 3$.

## Exact Boundary Walls

1. **Sharpness of $t \ge 3$ ($k = 7$ small-parameter wall):** At $t = 2$ ($k = 7$), the 21-point affine template degenerates (`b = 2 = c`, `d = 3 = f`), and the threshold itself jumps above the quadratic formula: exact backtracking confirms $R_2^{\neq}(7) = 22 > 21 = (7^2 + 4\cdot 7 + 7)/4$, witnessed by the avoiding red set $\{1, 2, 3, 4, 7, 21\}$ on $[1, 21]$.
2. **Complementary odd residue class $k = 4t + 1$:** The exact same lower-bound colouring $\mathrm{Red} = [1, 2t + 1] \cup \{k, 2k\}$ avoids monochromatic distinct solutions on $[1, 4t^2 + 6t + 2]$ for every $t \ge 1$ because distinct $x, y \le 2t + 1$ satisfy $x + y \le 4t + 1 = k < z + k$, the gap $(k, 2k)$ stays empty ($6t + 2 < 8t + 2$), and blue distinct $(z, w)$ satisfy $z + kw \ge (2t + 3) + (4t + 1)(2t + 2) = 8t^2 + 12t + 5 > 8t^2 + 12t + 3 \ge x + y$. Exact backtracking confirms $R_2^{\neq}(5) = 14 > 13$ (same $+1$ small-$t$ anomaly at $t = 1$) and $R_2^{\neq}(9) = 31 = 4(2)^2 + 6(2) + 3 = (9^2 + 4\cdot 9 + 7)/4$ (already sharp at $t = 2$).
3. **Even $k$ wall:** When $k = 2m$ is even, $k^2 + 4k + 7 \equiv 3 \pmod 4$ is no longer divisible by $4$; the red cutoff $m + 1$ and the distinct-variable blue ceiling shift by parity, requiring a separate even-$k$ avoiding colouring and affine UNSAT template.

## Escalation Direction (`LPI174_ESCALATE: YES`)

- Extract the analogous $O(1)$-point affine 2-colour-UNSAT hypergraph for $k = 4t + 1$ ($t \ge 2$) to close all odd $k \ge 9$ of Towell's fourth conjecture in Pure-`Init` Lean 4.36.0.
- Attack the even residue classes $k \equiv 0, 2 \pmod 4$ by the same isolated-multiple lower colouring + finite affine UNSAT core method.
