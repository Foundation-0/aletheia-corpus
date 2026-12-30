# Frontier Combinatorics & Coding Theory Strike: Breaking the `B_D <= 4` Product Barrier for the Binary Single-Deletion Covering Constant (`arXiv:2612.22538` / `formal-conjectures#12811`)

## Problem Statement
For integers $k \ge 1$ and $p \ge 1$, a cyclic binary word $w : \mathrm{Fin}\, p \to \{0,1\}$ **covers $\{0,1\}^k$ by single deletion** (`CoversByDeletion k w`) if for every $y \in \{0,1\}^k$, there exist a starting index $a \in \{0, \dots, p-1\}$ and a deletion position $d \in \{0, \dots, k\}$ such that deleting position $d$ from the cyclic length-$(k+1)$ window $(w(a), w(a+1 \bmod p), \dots, w(a+k \bmod p))$ yields $y$.

Let $M(n)$ ($n = k+1 \ge 2$) be the minimum period $p$ of a cyclic binary word covering $\{0,1\}^{n-1}$ by single deletion, and define the leading constant:
$$B_D := \limsup_{n \to \infty} \frac{n \cdot M(n)}{2^n}.$$

### Exact State of the Art (as of 2026-12-29)
1. **Pham–Ta–Vu (`arXiv:2612.22538` §6, Dec 2026):** Proved $1 \le B_D \le 8$.
2. **`staccDOTsol` (`deletion-covering-bd4`, Dec 29, 2026):** Tightened the upper bound to **$1 \le B_D \le 4$** (for all $q \ge 2, R \ge 1$) via a Base-$q$ Shifted-Permutation Lemma, AND proved a **product-cover barrier** $Q \cdot C \ge 1/(\alpha(1-\alpha)) \ge 4$ showing that **any upper bound strictly below $4$ requires a non-product cover**.
3. **Exact small values found so far:** $M(2)=2, M(3)=2, M(4)=6, M(5)=10$ (window lengths $n = 2, 3, 4, 5$, covering $k = 1, 2, 3, 4$).
4. **Structural Anchor (Varshamov–Tenengolts Perfect Cover):**
   - Every $y \in \{0,1\}^{n-1}$ has **exact** insertion ball size $|I_1(y)| = n+1$ in $\{0,1\}^n$ (Levenshtein 1966).
   - Every Varshamov–Tenengolts coset $VT_r(n) = \{x \in \{0,1\}^n : \sum_{i=1}^n i x_i \equiv r \pmod{n+1}\}$ is a single-deletion-correcting code, so each $y \in \{0,1\}^{n-1}$ has **exactly one** supersequence in $VT_0(n)$.
   - Hence the **non-cyclic** single-deletion covering code size is literally $|VT_0(n)| \sim 2^n / n$ (constant $= 1$!).
   - The gap between $1$ and $4$ is ENTIRELY the **cyclic-overlap / De Bruijn threading cost** of packing a single-deletion cover into a single cyclic binary string $w$!

## Mission (Aim High, Stay Rigorously Honest — Laws 2, 3, 4, 5)
Attack the open gap $1 \le B_D \le 4$ from **BOTH** directions — prioritize **proving an explicit rigorous upper bound strictly below $4$** (target: **$B_D \le 2$**, **$B_D \le 3$**, **$B_D = 1$**, or any certified constant $c < 4$ via a non-product construction!), AND simultaneously compute exact small-$n$ values $M(6), M(7), M(8)$ (window lengths $n=6,7,8$) to test the true asymptotic behavior!

### Candidate Non-Product Attack Angles (Test, Falsify, Refine)
1. **De Bruijn Subgraph / Eulerian Cycle Covering (Can we prove $B_D = 1$ or $B_D \le 2$?!):**
   - Consider the binary De Bruijn graph $DB(n)$ (vertices = $\{0,1\}^{n-1}$, directed edges = $\{0,1\}^n$). A cyclic word of period $p$ is a closed walk of length $p$ in $DB(n)$.
   - **Angle 1A (Non-Product / Multi-Block / Variable-Phase Overlap):** Why did the product cover hit $Q \cdot C \ge 1/(\alpha(1-\alpha)) \ge 4$? Because a fixed block split wastes a factor of $1/\alpha$ on alignment and $1/(1-\alpha)$ on payload! What happens if you:
     - Overlap **two or more shifted blocks** with a **De Bruijn prefix/suffix overlap** (e.g., packing $VT_0(n)$ or $r$-shifted VT codes via a minimal-bridge directed spanning / Eulerian augmentation in $DB(n)$, OR partitioning $n = L + m$ with $m = \lceil \log_2 n \rceil + O(1)$ and sliding a single-deletion-correcting marker / run-length sync pattern)?
     - Wait: **CHECK THE BRIDGE COST OF `VT_0(n)` IN `DB(n)`!**
       Between two words $u, v \in VT_0(n)$, what is the average shortest overlap/bridge length in $DB(n)$?
       Wait: a random $x \in VT_0(n)$ has density $1/(n+1)$ in $\{0,1\}^n$. To transition from $u \in VT_0(n)$ to ANY $v \in VT_0(n)$ using a path of length $s$ in $DB(n)$, there are $2^s$ words reachable in $s$ steps from $u$; for $s \approx \log_2(n+1) + O(1)$, the expected number of $v \in VT_0(n)$ reachable in $s$ steps is $\approx 2^s / (n+1) = \Theta(1)$!
       WAIT A SECOND! If you take $s = \lceil \log_2(n+1) \rceil + c$, can you match almost all of $VT_0(n)$ into a **cycle cover of $VT_0(n)$ with average step length $s = O(\log n)$** — no, wait: $O(\log n) \cdot |VT_0(n)| = O(\frac{\log n}{n} 2^n)$, which is **$\Theta(\log n)$ times too big**!
       To achieve $p = O(2^n / n)$, the **average step length between consecutive covering windows MUST be $O(1)$** (in fact, average step length $= c$ gives $B_D = c$!!).
   - **Angle 1B (Constant-Step / $O(1)$-Overlap Subgraphs of $DB(n)$ — THE REAL LEVER!):**
     - To get $B_D \le c < 4$, you need a **closed walk $W$ in $DB(n)$ of length $\le (c + o(1)) 2^n / n$** whose edge-set $E(W) \subset \{0,1\}^n$ hits every insertion ball $I_1(y)$ ($y \in \{0,1\}^{n-1}$, $|I_1(y)| = n+1$)!
     - Look! What is a **closed walk of length $p$ in $DB(n)$**? It is ANY Eulerian subgraph $H \subset DB(n)$ with $|E(H)| = p$ (connected, `in-deg = out-deg` at every vertex)!
     - **TRY THIS FIRST:**
       (i) **Probabilistic / Alteration / Lovász Local Lemma on a Sparse Subgraph of $DB(n)$:**
       Can a random Eulerian subgraph (or random union of cycles, or random $(1-\delta)$-thinned De Bruijn walk, or **shift-invariant / affine-constraint subset** of $DB(n)$!) hit every $I_1(y)$ with total length $\le c \cdot 2^n / n$?
       WAIT: Careful! If you sample edges independently with probability $q = (\ln n)/n$, you get a $\ln n$ factor (`coupon collector`). Why did `staccDOTsol` get $O(1)$ (specifically `4`, with NO $\ln n$ factor!)? Because **deterministic algebraic / shifted-permutation structures beat the $\ln n$ random-coupon-collector tax!**
       (ii) **HOW TO BEAT `4` DETERMINISTICALLY (Breaking the `Q * C >= 1/(α(1-α))` Product Barrier!):**
       Look at WHY `Q * C >= 1/(α(1-α))` happened:
       In a product cover of period $p = P_1 \cdot P_2$ (or block length $b$), you pick ONE coordinate cut at fraction $\alpha \in (0,1)$:
       - Left half (length $\alpha n$) is covered by a set of density $1/Q$,
       - Right half (length $(1-\alpha)n$) has a sync/permutation gadget of density $1/C$,
       and because the deletion can fall in EITHER the left half (cost $\alpha$) OR the right half (cost $1-\alpha$), minimizing $\max$ or product gives $1/(\alpha(1-\alpha)) \ge 4$!
       **WHAT IF YOU USE $m \ge 3$ CYCLICALLY SYMMETRIC PHASES / INTERLEAVED WINDOWS OR A DIRECT CYCLIC VT / WEIGHT-CONGRUENCE / RUN-LENGTH AUTOMATON?!**
       Wait — test THIS concrete idea AND test others:
       - **Idea I (Multi-part / $r$-block cyclic partition or overlapping windows):** If you partition a window of length $n$ into $r$ blocks (or a **sliding-window De Bruijn construction over a non-binary alphabet / variable-length code / prefix-free synchronization code**!), does the constant drop from $4 = \frac{1}{\frac{1}{2}\cdot\frac{1}{2}}$ to **$e \approx 2.718$**, **$2$**, **$3$**, or **$1$**?!
       - **Idea II (Exact `staccDOTsol` Reverse-Engineering):** First reconstruct/analyze how $B_D \le 4$ works (Base-$q$ Shifted-Permutation Lemma) and why `Q * C >= 4` is tight for 2-factor products; then ask: what happens with a **3-factor cyclic cover**, an **asymmetric/staggered block cover**, or a **sub-alphabet / parity-coupled non-product cover** (e.g., coupling the deletion position $d \bmod m$ to a cyclic parity / checksum across the window without splitting the window into two independent halves)?!
       - **Idea III (Small-$n$ Exact Computation $M(n)$ for $n = 2..8$):** Compute exact $M(6), M(7)$ (and upper bounds for $n = 8, 9, 10$) via exact SAT/ILP/backtracking in Python! Look at $n \cdot M(n) / 2^n$ for $n = 2..8$:
         - $n=2: 2\cdot 2/4 = 1.0$
         - $n=3: 3\cdot 2/8 = 0.75$
         - $n=4: 4\cdot 6/16 = 1.5$
         - $n=5: 5\cdot 10/32 = 1.5625$
         What are $M(6), M(7), M(8)$?! Exact optimal cyclic words for $n = 4, 5, 6, 7$ often REVEAL the hidden non-product symmetry!

## Verification & Rigor Discipline (Laws 2, 3, 4, 5)
1. **ZERO hand-waving, ZERO unproven claims.** Every mathematical lemma must be proved with full rigor (explicit $O(\cdot)$ / finite-$n$ inequalities, no hidden $o(1)$ errors!).
2. **Exact Zero-Float Python Verifier (`verify_deletion_covering.py`):**
   - Stdlib only (`int`, `fractions.Fraction`, `json`, `hashlib`), ZERO floats, ZERO bare `assert`s (explicit `require()` raising `RuntimeError`).
   - Verify:
     (a) All explicit cyclic words found for small $n$ (`CoversByDeletion` checked exhaustively over ALL $2^{n-1}$ target strings `y`!),
     (b) Concrete finite-$n$ instances of your general non-product construction (e.g., verifying $n \cdot p(n) / 2^n < 4$ EXPLICITLY for concrete $n$ and verifying exact asymptotic constant $c < 4$ in exact rational arithmetic!),
     (c) Any lower-bound / obstruction lemmas proved.
   - Pass **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical deterministic SHA-256!
3. **Pure-`Init` Lean 4.37.1 Blueprint (`LEAN_SPEC.md`, and `lean/` if time permits):**
   - Do **NOT** run `leanchecker --help` or `leanchecker --version` (Lean 4.37.1 CLI RAM-leak bug!).
   - Write `LEAN_SPEC.md` with exact pure-`Init` theorem signatures matching `CoversByDeletion` from `formal-conjectures#12811` so a downstream Lean certifier can formalize the proof directly into pure-`Init` Lean 4.37.1!
4. **Honest Report (`QWEN4_DELETION_COVERING_REPORT.md`):**
   - State cleanly what was proved rigorously (`B_D <= c` with exact $c < 4$, or exact obstruction if an attempted construction hits a sharp barrier), exact small-$n$ table $M(2..8)$ with explicit optimal cyclic words, 3× R4 verifier SHA-256, and honest `N0/N1` status.
   - Do **NOT** push to GitHub (a shipper will handle Lean formalization, `apros`, and PR staging).
