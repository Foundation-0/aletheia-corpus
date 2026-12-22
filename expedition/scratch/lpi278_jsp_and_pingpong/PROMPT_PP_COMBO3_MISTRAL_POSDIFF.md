# Ping-Pong Combo 3 (Round 1: Discrete Geometry of Positive-Part Differences in Z^d)

## Problem Statement (Pure Discrete Lattice Geometry)
For any finite nonempty set $S \subset \mathbb{Z}^d$ of cardinality $n$, define its coordinatewise positive-part difference set
$$D_+(S) := \bigl\{ (x - y)_+ : x, y \in S \bigr\} \subset \mathbb{Z}_{\ge 0}^d,$$
where $(u)_+ := (\max(0, u_1), \dots, \max(0, u_d))$. Define
$$h_d(n) := \min_{\substack{S \subset \mathbb{Z}^d \\ |S| = n}} |D_+(S)|, \qquad h(n) := \inf_{d \ge 1} h_d(n).$$

## Seed Observation (Already Verified!)
1. Elementary universal lower bound: since $x - y = (x - y)_+ - (y - x)_+$, the ordinary difference set $S - S$ is contained in $D_+(S) - D_+(S)$, so $n \le |S - S| \le |D_+(S)|^2$, giving $h(n) \ge \lceil \sqrt{n} \rceil$.
2. Surprising 2D witness: for $d = 2$, the 7-point hexagon $S_7 = \{(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2)\}$ has $|D_+(S_7)| = 6 < 7$ (every positive-part difference lies in the 6-point triangle $u_1 + u_2 \le 2$)! Scaling this hexagon to $H_m = \{(x_1, x_2) \in [0, 2m]^2 : m \le x_1 + x_2 \le 3m\}$ gives $|H_m| = 3m^2 + 3m + 1$ and $|D_+(H_m)| = (2m+1)(2m+2)/2 = 2m^2 + 3m + 1$, so already in $d = 2$, $\limsup_{n\to\infty} h_2(n)/n \le 2/3$!

## Your Role in This Ping-Pong Session
Attack this open extremal discrete-geometry problem deeply and produce a crisp, exact, high-leverage mathematical handoff (`PINGPONG_R1_PEER1.md`) plus an exact-integer verification script (`work/pp_r1_posdiff.py`, stdlib `int`/`Fraction` only, zero floats, zero bare `assert`s) for a second peer to build on, refute, or complete into a full theorem and Lean 4 formalization:

1. **Fixed-Dimension Asymptotics $h_d(n)$:**
   - For $d = 1$: $h_1(n) = n$ (trivial via minimum element).
   - For $d = 2$: Is $h_2(n) = \Theta(n)$ (and what is the exact constant $\liminf h_2(n)/n$: is $2/3$ sharp, or can a non-convex / multi-scale / product / slanted construction beat $2/3$ in $\mathbb{Z}^2$)? Or can $h_2(n) = o(n)$?! **Prove an exact lower bound on $h_2(n)$ or construct a witness beating $2/3$!**
   - For $d \ge 3$: What is the true exponent $\alpha_d$ of $h_d(n) \asymp n^{\alpha_d}$?
     - Test generalized zonotope / hyperplane-slice / simplex / product / Behrend / incidence / projective constructions in $d = 3, 4, 5, \dots$!
     - Specifically: remember the classic upper bound $h(n) \ll n^{2/3}$ (from bounding a set $S \subset \mathbb{Z}^d$ so that $D_+(S)$ has size $O(n^{2/3})$ — derive explicitly WHICH $d$ and WHICH finite construction $S \subset \mathbb{Z}^d$ achieves $|D_+(S)| \ll |S|^{2/3}$, and test whether pushing to higher $d$ or using Freiman/Ruzsa/sum-product/sparse-cube slices achieves $|D_+(S)| \ll |S|^{\alpha}$ with **$\alpha < 2/3$**!!).
2. **Sharp Lower Bounds Beyond $n^{1/2}$:**
   - Can projection / Loomis-Whitney / Shearer entropy / antichain / dominance-poset / additive-energy bounds prove a strictly stronger lower bound on $h_d(n)$ (e.g., $h_d(n) \ge c_d n^{1 - 1/d}$ or $h_2(n) \ge c n$?) OR on unrestricted $h(n)$ (beating $n^{1/2}$)?
3. **Exact Small-$n$ Values:**
   - Determine whether $n = 7$ is the EXACT minimum $n$ with $h(n) < n$ (prove $h(n) = n$ for $n \le 6$ or find a smaller witness in higher $d$!).

## Deliverables (in current working directory)
- `PINGPONG_R1_PEER1.md` (rigorous proofs, explicit finite constructions, open subgoals for the peer's next turn; zero em/en dashes, zero model/vendor/CLI names)
- `work/pp_r1_posdiff.py` (exact `int`/`Fraction` checks of every witness and bound)
