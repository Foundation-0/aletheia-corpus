# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #642 (ALETHEIA-SCOPE: pure-math)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #642** (whether the maximum number of edges $f(n)$ in an $n$-vertex graph in which every cycle has fewer chords than vertices is $O(n)$, i.e. linear in $n$!).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#642` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Check the exact verbatim statement ("Let $f(n)$ be the maximal number of edges in a graph on $n$ vertices such that every cycle has more vertices than chords. Is it true that $f(n) \ll n$?"), known best bounds (e.g. Chen–Erdős–Staton, Draganić–Methuku–Munhá Correia–Sudakov $O(n (\log n)^C)$, or recent papers!), and every note in `falsification_trap_check`!

## Step 2 — Mathematical Strategy (Open to BOTH Full Proof AND Full Disproof!)
- **Direction A (`EXACT_PROOF` — Full YES Solve: $f(n) \le C n$!):**
  Suppose $G$ is a graph on $n$ vertices with average degree $d \ge C$ (large absolute constant!). We want to find a cycle $C$ in $G$ with AT LEAST $|C|$ chords (equivalently, total edges inside $G[V(C)]$ is $\ge 2 |V(C)|$, i.e. a Hamiltonian subgraph of average degree $\ge 4$!).
  - WAIT A SECOND!! STOP AND READ THAT REFORMULATION!!
    A cycle $C$ of length $k$ has $\ge k$ chords **IF AND ONLY IF** the induced subgraph $G[V(C)]$ has $\ge 2k$ edges — i.e., **average degree $\ge 4$ AND is Hamiltonian!!**
  - So `#642` asks: **Does every graph of sufficiently large constant average degree $d \ge C$ contain a Hamiltonian subgraph of average degree $\ge 4$ (i.e. $e(G[V(C)]) \ge 2|V(C)|$)?!**
  - Think cleanly about modern sublinear-expander / Komlós–Szemerédi / Montgomery / Tomon / Liu–Montgomery / Draganić–Sudakov / Kühn–Osthus / Pósa-rotation / BFS-layer-chord / DFS-tree-back-edge tools!
    - Look at a **DFS tree** $T$ of a $k$-connected or high-min-degree subgraph (every graph with average degree $d$ contains a subgraph of minimum degree $\ge d/2$ and even a $d/4$-connected subgraph via Mader's theorem!).
    - Wait: in a DFS tree, ALL non-tree edges are ancestor-descendant back edges!
    - Even simpler: take a **shortest cycle** vs **longest path** vs **Pósa rotation** vs **sublinear expander** vs **chord-rich theta/ear decomposition**!
    - Specifically: why did previous proofs get an extra $\log n$ or $\log\log n$ factor? Look at the EXACT bottleneck in the forum comments/literature! Is there a direct **bounded-degree / constant-average-degree induction** (like Mader's average-degree-to-topological-minor / subdivision / Krivelevich–Sudakov / Montgomery–Pokrovskiy / Fernandez–Hyde–Liu–Pikhurko–Wu!) that removes the polylog completely?!
- **Direction B (`DISPROOF_COUNTEREXAMPLE` — Full NO Solve: $f(n) / n \to \infty$!):**
  Can you construct an explicit infinite family of $n$-vertex graphs with average degree $\omega(1)$ (e.g. $d = \Theta(\log\log n)$ or $\Theta(\log n / \log\log n)$ or $\Theta(n^\varepsilon)$!) in which EVERY cycle $C$ has $< |C|$ chords (i.e. EVERY Hamiltonian subgraph has average degree $< 4$!)?
  - WAIT A SECOND!! TEST THAT IMMEDIATELY!!
    What graphs have HUGE average degree $d \to \infty$, YET every Hamiltonian induced subgraph has average degree $< 4$ (i.e. $e(G[S]) < 2|S|$ whenever $G[S]$ is Hamiltonian)?!
    - Notice: a graph with **girth $g$**? No, a long cycle of length $k \gg g$ can have lots of chords!
    - Wait: what about **bipartite graphs with $C_4$-free / $K_{2,t}$-free / high girth / Ramanujan / LPS / incidence graphs of projective planes**?
      - In an $r$-regular graph $G$, ANY cycle $C$ of length $k$ has at most $\frac{r-2}{2} k$ chords — wait, in a random $r$-regular graph, a Hamiltonian cycle has $\frac{r-2}{2} n \ge n$ chords as soon as $r \ge 4$!
      - So a counterexample CANNOT be Hamiltonian (if average degree $\ge 4$)! Every Hamiltonian subgraph $H = G[S]$ MUST have $e(H) < 2|S|$!
      - That means $G$ CANNOT contain any spanning cycle on any dense induced subgraph!
      - Wait: **what graphs have arbitrarily high average degree yet NO dense Hamiltonian subgraph?**
      - Think of **unbalanced bipartite graphs $K_{a, b}$**? No, $K_{3,3}$ has a 6-cycle with 3 chords ($3 < 6$!), $K_{4,4}$ has an 8-cycle with $16 - 8 = 8$ chords (FAILS!). WAIT A SECOND!!
        CHECK $K_{3, b}$!!
        In $K_{3, b}$ ($n = b + 3$ vertices, $3b$ edges -> average degree $6$): ANY cycle has length $4$ (at most 0 chords) or $6$ (at most $9 - 6 = 3$ chords $< 6$!)! So $K_{3, b}$ has $3n - 9$ edges and EVERY cycle has $< |C|$ chords!
      - What about **layered / blowup / hypercube / incidence / tree-like / expanders** where every cycle must alternate between sparse and dense parts, or **Kővári–Sós–Turán / $K_{4,4}$-free / $C_4$-free**? Test computationally on small/medium graphs AND analyze theoretically whether a superlinear family exists!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_642/`.
- Only claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` if you have a COMPLETE, airtight proof covering the exact statement on `erdosproblems.com/642` (zero gaps, zero handwaving, every constant verified!).
- Back up every finite construction, base case, or lemma with TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity, `>=25` negative controls).
- **Honesty Rule:** If unresolved, set `STATUS=PARTIAL_UNSOLVED` and report exact sharpest bounds/constructions proved.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_642_receipt.txt`:
```
PROBLEM=#642
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=PROOF | EXPLICIT_CONSTRUCTION | COUNTEREXAMPLE | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
WITNESS_OR_PROOF_PATH=<path>
INDEPENDENT_ORACLE=PASS | FAIL | NA
NEGATIVE_CONTROLS=<K/K>
LEAN4_STATUS=VERIFIED_0_SORRY | NOT_ATTEMPTED | PARTIAL
R4_PARITY=3/3 | NA
CORE_FLOATS=0
BARE_ASSERTS=0
PYCACHE=0
HONEST_CONFIDENCE=HIGH | MEDIUM | LOW
KNOWN_GAPS_OR_CAVEATS=<none or exact description>
```
