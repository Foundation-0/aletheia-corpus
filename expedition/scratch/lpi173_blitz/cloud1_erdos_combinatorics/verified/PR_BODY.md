## Summary

Adds a Pure-`Init` Lean 4.36.0 formalisation and independent exact Python oracle under `studies/erdos-1157-three-edge-thresholds/` proving infinite exact extremal threshold families for the complement form of Erdős #1157 (the Brown–Erdős–Sós problem):

$$P_s(v, w, u) = \operatorname{ex}_{v-w}\bigl(v,\, \mathcal{F}(v - u - 1, s; v - w)\bigr).$$

Rather than summing the convex hull of $\binom{d(x)}{s}$ globally as in the generalised second Johnson bound ([arXiv:2410.22607](https://arxiv.org/abs/2410.22607)), the proof splits the incidence double count by block and takes an integer floor per block. That local rounding strengthens the unrounded lower bound on $v$ by up to $b/24$ vertices for $s = 3$ and $b/30$ vertices for $s = 4$, eliminating boundary cases where the unrounded bound still leaves non-negative slack.

### Main formalised theorems (`Erdos1157ThreeEdgeThresholds.lean`)

**Three-edge thresholds (`ThreeEdges`, $s = 3$, $w = 10 + 15t$, $u = 1 + t$, $t \ge 0$):**
- `ThreeEdges.bound`: $12v \ge b(5w - L(b, w, u))$ with $L(b, w, u) = \lfloor ((b-1)(b-2)u + 2w)/4 \rfloor$.
- `ThreeEdges.six`: $P(v, w, u) = 6$ for $20 + 35t \le v \le 22 + 35t$ (strictly beating the unrounded bound at $v = 22 + 35t$, where global slack is $1$).
- `ThreeEdges.seven`: $P(v, w, u) = 7$ for $23 + 35t \le v \le 23 + 38t$ (strictly beating the unrounded bound at $v = 23 + 38t$, where global slack is $0$).
- `ThreeEdges.eightLower` / `ThreeEdges.eight`: $P(v, w, u) \ge 8$ for $v \ge 24 + 38t$, with equality whenever $24v < 558 + 963t + 9(t \bmod 2)$, fixing exact minimum orders $V_7(t) = 23 + 35t$ and $V_8(t) = 24 + 38t$.
- `ThreeEdges.jump`: $P(24, 10, 1) \ge 9$, showing a direct jump from $7$ to at least $9$ at $t = 0$.

**Four-edge extension (`FourEdges`, $s = 4$, $w = 6 + 20t$, $u = 1 + t$, $t \ge 0$):**
- `FourEdges.bound4`: $20v \ge b(6w - L_4(b, w, u))$ with $L_4(b, w, u) = \lfloor ((b-1)(b-2)(b-3)u + 12w)/18 \rfloor$.
- `FourEdges.six4`: $P_4(9 + 35t, w, u) = 6$ for all $t \ge 0$ (strictly beating the unrounded four-edge bound, which leaves constant slack $2$).
- `FourEdges.seven4Lower` / `FourEdges.seven4`: exact minimum order $V_7^{(4)}(t) = 10 + 35t$, and $P_4(v, w, u) = 7$ for $t \ge 1$ and $10 + 35t \le v \le 8 + 38t$.

### Verification

- **Lean 4.36.0 (`import Init` only):** Compiled with `lean -DwarningAsError=true` and independently replayed with `leanchecker -v` and `leanchecker --fresh`. Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; all theorem axioms lie strictly within `[propext, Classical.choice, Quot.sound]`.
- **Exact Python oracle (`verify_erdos1157_thresholds.py`):** Passed under `-I -B`, `-I -O -B`, and `-I -B -W error` with zero AST `Assert` nodes, verifying all finite incidence certificates, complement union conditions, $t = 0\dots 1000$ arithmetic, explicit constructions, transversal $b/24$ savings, and eleven negative controls.

### Scope note

Unrestricted Erdős #1157 remains open, and independent literature priority confirmation for these exact threshold families remains outstanding.
