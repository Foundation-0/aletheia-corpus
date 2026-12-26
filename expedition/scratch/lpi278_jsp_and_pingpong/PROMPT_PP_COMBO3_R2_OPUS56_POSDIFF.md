# Ping-Pong Combo 3 (Round 2: Synthesis, Sharp Exponents, Lower Bounds & Lean 4 Formalization)

## Context (Isolated Workspace Only)
Peer 1 has explored the pure discrete lattice-geometry problem of positive-part difference sets in $\mathbb{Z}^d$:
$$D_+(S) := \{ (x - y)_+ : x, y \in S \} \subset \mathbb{Z}_{\ge 0}^d, \qquad h_d(n) := \min_{|S|=n,\ S \subset \mathbb{Z}^d} |D_+(S)|, \qquad h(n) := \inf_{d \ge 1} h_d(n),$$
and left an exact verified handoff in `PINGPONG_R1_PEER1.md` and `work/pp_r1_posdiff.py` (along with exploratory scripts in `work/`).

STRICT RULES:
- Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
- Stay 100% in pure discrete lattice geometry, combinatorics, and convex/order geometry.
- Do NOT write any model, vendor, or CLI names in your outputs.
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in markdown files.

## Peer 1's Starting Point
- $h_1(n) = n$ exactly; $h_d(n) \le n$ for all $d, n$.
- Submultiplicativity under Cartesian product: $D_+(S_1 \times S_2) = D_+(S_1) \times D_+(S_2)$, so $h_{d_1+d_2}(n_1 n_2) \le h_{d_1}(n_1) h_{d_2}(n_2)$.
- 2D hexagon witness $S_7 \subset [0,2]^2$ has $|S_7| = 7$, $|D_+(S_7)| = 6$, giving $h(7^k) \le 6^k$ (exponent $\log 6 / \log 7 \approx 0.92078$) and scaled hexagon $H_m$ with $|D_+(H_m)|/|H_m| \to 2/3$.
- Also note the elementary universal lower bound: $x - y = (x - y)_+ - (y - x)_+$ implies $S - S \subseteq D_+(S) - D_+(S)$, so $n \le |S - S| \le |D_+(S)|^2$ (even tighter: $|D_+(S)|(|D_+(S)| - 1) + 1 \ge n$, or analyze disjoint supports of $(x-y)_+$ and $(y-x)_+$!).

## Your Mission for Round 2 (Attack All Four Frontiers!)
1. **Settle the Exact Small-$n$ Threshold in ALL Dimensions $d \ge 1$:**
   - **Prove or refute:** $h(n) = n$ for ALL $n \le 6$ in EVERY dimension $d \ge 1$ (no box restriction!), and $h(7) = 6$ in EVERY dimension $d \ge 1$!
   - Hint: For any $S \subset \mathbb{Z}^d$, the map $x \mapsto (x - y)_+$ is injective on the upset $\{x \ge y\}$; more generally, consider the directed graph / coordinatewise dominance / unique maximal/minimal points, or the pairwise disjoint-support decomposition $x - y = u - v$ with $u \perp v$ ($u_i v_i = 0$ for all $i$)! Notice how small $|S| \le 6$ is: can a clean combinatorial/case-free proof (or exact case proof formalizable in Lean 4!) settle $h(n) = n$ for all $n \le 6$ across ALL $d \ge 1$?
2. **Shatter the Exponent Gap ($\inf \frac{\log |D_+(S)|}{\log |S|}$):**
   - Peer 1 stopped at $\log 6 / \log 7 \approx 0.92078$. Can you push the exponent $e_{\inf} := \inf_{|S| \ge 2} \frac{\log |D_+(S)|}{\log |S|}$ WAY lower?!
   - Test ALL natural high-dimensional families:
     - **Boolean hypercube slices $\{0,1\}^d$:** Here $(x - y)_+ = x \setminus y$ (set difference!). For the middle layer $\binom{[d]}{k}$ (or ball/slab of weight $\approx d/2$): what is $|S|$ vs $|D_+(S)|$? What about subsets of $\{0,1\}^d$ with bounded Hamming weight / Johnson graphs / constant-weight codes / slices $\{x \in \{0,1\}^d : |x| = r\}$ (where $|S| = \binom{d}{r}$ and every $x \setminus y$ has size $\le r$ — wait: for $r = \alpha d$, compute $\frac{\log \sum_{j \le \dots} \binom{d}{j}}{\log \binom{d}{r}}$ or optimize a slab in $\{0,1\}^d$ vs $\{0,1,\dots,k\}^d$!!).
     - **Higher-dimensional zonotope / hyperplane slabs** $\{x \in [0, m]^d : A \le \sum x_i \le B\}$ for $d = 3, 4, 5, \dots$ and arbitrary $m$: compute the exact asymptotic exponent $\lim_{d \to \infty}$ or finite-$d$ best base ratio $\log |D_+(S)| / \log |S|$!
     - **Can you reach or beat exponent $2/3$**, or determine the EXACT infimum $e_{\inf}$ (e.g., is $e_{\inf} = 1/2$, $2/3$, $\log_3 2 \approx 0.6309$, or another explicit constant)?! Compare against the lower bound $h(n) \ge \sqrt{n}$ (exponent $1/2$)!
3. **Fixed-Dimension Exact Behavior ($d = 2$ and General $d$):**
   - In $d = 2$: Prove whether $h_2(n) = \Theta(n)$! Can you prove an explicit linear lower bound $h_2(n) \ge c n$ (e.g. $c = 1/2$ or $c = 2/3$?) OR construct a 2D set beating the $2/3$ ratio?!
   - In general fixed $d$: Prove the sharpest possible lower bound on $h_d(n)$ (e.g. $h_d(n) \ge c_d n^{\beta_d}$, compare with your best upper bound in fixed $d$!).
4. **Zero-Import, Zero-`sorry` Lean 4 Formalization (`PosDiffBounds.lean`) + Exact R4 Verifier (`verify_posdiff.py`) + Final Report (`REPORT_POSDIFF.md`):**
   - Formalize your cleanest proved theorems (at minimum: $h_1(n) = n$, $S - S \subseteq D_+ - D_+$ / orthogonal-support universal lower bound $h(n) \ge \lceil \sqrt{n} \rceil$ or sharper, Cartesian product submultiplicativity, $S_7$ witness, your small-$n$ theorem if proved, and your sharpest new exponent / $d = 2$ lower-bound theorem!) in zero-import zero-`sorry` Lean 4 (`PosDiffBounds.lean`).
   - CRITICAL: Test `PosDiffBounds.lean` with BOTH `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean PosDiffBounds.lean` AND `lean PosDiffBounds.lean` (v4.37.1) and ensure ZERO errors and ZERO warnings on BOTH toolchains!
   - Write `verify_posdiff.py` (stdlib `int` / `fractions.Fraction` ONLY, zero floats, zero bare `assert`s, passing `-I -B`, `-I -O -B`, `-I -B -W error`) independently checking every witness, finite bound, and asymptotic inequality.
   - Write `REPORT_POSDIFF.md` with complete self-contained proofs, exact constants, comparison with Peer 1's handoff, and remaining open walls.

Deliverables (in CWD): `REPORT_POSDIFF.md`, `PosDiffBounds.lean`, `verify_posdiff.py`. Begin immediately!
