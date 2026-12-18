# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #151 (`LPI-129`)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #151** (maximal-clique transversal $\tau(G)$ versus triangle-free independence/Ramsey threshold $n - H(n)$).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#151` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Pay EXTREME attention to the exact definition of $H(n)$ (maximum integer $m$ such that every triangle-free graph on $n$ vertices contains an independent set of size $m$, i.e. linked directly to Ramsey numbers $R(3, k)$!) and $\tau(G)$ (minimum number of vertices hitting every **triangle** in $G$ — verify from the exact problem statement whether $\tau(G)$ hits triangles or all maximal cliques or $K_3$s, and check EVERY nuance in `falsification_trap_check` and the forum comments!).

## Step 2 — Mathematical & Computational Strategy (Aim for Complete Closure!)
- **Primary Direction (`DISPROOF_COUNTEREXAMPLE` — Full NO Solve):**
  Search for an explicit finite graph $G$ on $n$ vertices violating the conjectured inequality $\tau(G) \le n - H(n)$ (i.e., finding a graph $G$ on $n$ vertices with $\tau(G) > n - H(n)$, OR verifying the exact inequality from the verbatim statement!).
  - Notice why this is extraordinarily concrete for exact computation:
    - For small and medium $n$, $H(n)$ is KNOWN EXACTLY from exact Ramsey numbers $R(3, k)$ ($R(3,3)=6, R(3,4)=9, R(3,5)=14, R(3,6)=18, R(3,7)=23, R(3,8)=28, R(3,9)=36$ — and check exact $R(3,10) \in \{40,41,42\}$!).
    - Specifically, $H(n) = k$ when $R(3, k) \le n < R(3, k+1)$ (verify the exact off-by-one definition of $H(n)$ from the verbatim statement!).
    - Wait: if you find a graph $G$ on $n$ vertices with $\tau(G) > n - H(n)$ at a value of $n$ where $H(n)$ is rigorously KNOWN (or proved lower bound $H(n) \ge k$ via an explicit Ramsey theorem $R(3, k) \le n$!), that single finite graph $G$ COMPLETELY DISPROVES `#151`!
    - Explore:
      1. Exact SAT / MaxSAT / ILP / branch-and-bound in C++ (`g++ -O3`) for small/medium $n$ ($n \le 45$) maximizing $\tau(G)$ (or minimizing $\alpha_{\triangle}(G) = n - \tau(G)$, the largest triangle-free induced subgraph of $G$!).
      2. Wait — notice the dual formulation! For triangle transversal, $n - \tau(G)$ is the MAXIMUM size of an induced triangle-free subgraph of $G$! Wait: check whether `#151` is about **triangles** OR **maximal cliques** — read the exact statement FIRST!
      3. Structured algebraic families: Cayley graphs over $\mathbb{Z}_n$ / $\mathbb{F}_q$ / circulant graphs / Paley graphs / Kneser & Johnson graphs / Schläfli / Clebsch / Higman–Sims / Ramsey-critical blowups / Mycielski / Borsuk / Erdős–Rogers $f_{3,4}$ constructions / $K_4$-free graphs with no large triangle-free induced subgraph!
      4. Also test the **proof direction** if small/medium search confirms the conjecture holds tightly everywhere (check equality cases and structural reductions!).

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_151/`.
If you find a counterexample graph $G$ (or complete proof):
1. Verify the exact problem definition line-by-line against `erdosproblems.com/151` AND check ALL known $R(3, k)$ bounds (never use an unproven $R(3,k)$ value!).
2. Build TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity) that independently compute $\tau(G)$ (exact branch-and-bound / SAT unsat proof that NO set of size $\le n - H(n)$ hits all required cliques/triangles, or exact maximum induced witness!) AND test `>=25` negative-control mutant graphs (removing edges/vertices so $\tau$ drops).
3. Formalize in Lean 4 if feasible.
4. **Honesty Rule:** If no counterexample or proof is found, set `STATUS=PARTIAL_UNSOLVED` and report exact search frontiers, tightest extremal graphs found, and exact mathematical obstructions.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_151_receipt.txt`:
```
PROBLEM=#151
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=COUNTEREXAMPLE | PROOF | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
GRAPH_N=<int or NA>
TAU_G=<int or NA>
H_N_PROVEN=<int or NA>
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
