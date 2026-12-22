# Ping-Pong Combo 1 (Round 1: Peer Critique & Breakthrough Move on Erdos #23)

## Context
A peer solver spent 48 turns in this directory (`work/`) attacking Erdos Problem #23: for every triangle-free graph $G$ on $N$ vertices, is $D_2(G) = |E(G)| - \operatorname{maxcut}(G) \le N^2 / 25$ (and what is the sharp supremum for odd girth $\ge 7$, where $C_7$-blowup gives $1/49$)?

Look at all existing files in `work/` (`flagsdp.cpp`, `flagsdp2.cpp`, `ode.py`..`ode6.py`, `fit.py`, `fit2.py`, `b.sh`, `bis.sh`, `bis2.sh`). The peer already:
- Built a flag-algebra SDP solver (`flagsdp.cpp`, `flagsdp2.cpp`) that beat `1/18` already at order 5.
- Derived a comparison-curve / flip-inequality reduction with multiplier $\lambda \le 1/4$ (potentially giving a hand-checkable piecewise-linear proof for odd girth $\ge 7$ or a density window).
- Found that adding flip constraints at orders 5 and 6 did NOT lower the unconditional constant below plain-cut (`~1/23.5`), and timed out while probing order 7 and density windows.

## Your Role in This Ping-Pong Session
Do NOT redo everything from scratch and do NOT write fluff. Inspect `work/` deeply and deliver a surgical, high-leverage mathematical intervention in `PINGPONG_R1_PEER1.md` (`<=180` lines, zero em/en dashes) that unsticks the peer for its next turn:

1. **Exact Diagnosis of the Peer's Current Proof & Wall:**
   - Read `work/flagsdp2.cpp`, `work/ode6.py`, `work/fit2.py` and verify what exact theorem the peer ACTUALLY has in hand right now (especially on odd girth $\ge 7$ AND on density/degree regimes of triangle-free graphs!).
   - Diagnose mathematically WHY the flip constraints stalled at orders 5-6 in the flag SDP and identify the exact missing inequality / structural obstruction (e.g., exact extremal flag distribution at order 5/6, missing triangle-free stability / independent-set / neighborhood-cut / 2-step greedy cut constraint, or exact density cutoff where elementary/flag bounds meet!).
2. **Concrete Breakthrough Moves (Exact Formulas, Not Hints):**
   - Give the peer **2-3 concrete, fully worked algebraic / spectral / flag-algebra / rational-certificate moves** that immediately yield a publishable, zero-float, Lean-formalizable `N2` theorem! Specifically evaluate:
     (a) **Odd girth $\ge 7$ ($C_5$-free triangle-free graphs):** Can we completely close a **sharp or near-sharp hand-checkable exact theorem** (e.g. exact rational piecewise-linear proof for $D_2(G) \le c N^2$ with $c$ close to or equal to $1/49$, OR exact $1/49$ in a wide density/homomorphism/minimum-degree regime)? Check whether the peer's $\lambda \le 1/4$ comparison curve ALREADY proves a brand-new best unconditional bound for odd girth $\ge 7$!
     (b) **Triangle-free Erdos #23 (`1/25`):** Can we close a sharp new density/minimum-degree/spectral regime where $D_2(G) \le N^2/25$ holds unconditionally with a short exact rational proof (or improve the exact rational-certified unconditional constant via exact-rational Cholesky/LDL^T PSD rounding of the flag SDP)?
   - Test any proposed exact rational bound with a quick zero-float Python `Fraction` check (`work/pp_r1_check.py`) so the peer receives **verified exact numbers**, not guesses!

## Deliverable (in current working directory)
- `PINGPONG_R1_PEER1.md` (crisp, self-contained handoff memo for the peer's next round; zero model/vendor/CLI names, zero em/en dashes)
- `work/pp_r1_check.py` (optional exact `Fraction` sanity check if you derive exact rational bounds)
