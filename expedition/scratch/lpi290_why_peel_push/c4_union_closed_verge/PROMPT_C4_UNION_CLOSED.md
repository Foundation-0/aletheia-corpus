You are running a deep mathematical recursive "Why?" peel and live computational/theoretical push on **Cluster 4: Union-Closed 3-Set Fibres × Verge Circuit Decomposition & Solved-Block Retention** (Portfolio Bridge #5 from `./inputs/OPUS56_HIGH_EV_ROADMAP.md` + pushing our Frankl frontier from pairs of 3-sets to **triples of 3-sets** and beyond fixed-weight linear averaging!).

### Strict Scope
Stay strictly inside your working directory (`./` and `./inputs/`). Do NOT browse outside it.
Files available in `./inputs/`:
- `OPUS56_HIGH_EV_ROADMAP.md`
- `02-sharp-extremal-bounds-union-closed-and-square-energy.md`
- `verify_frankl_frontier.py`, `FranklFrontierBounds.lean`
- `meta_search.py` (from `Foundation-0/verge`)

### Part A: Recursive "Why?" Peeling with Four-Test False-Bedrock Sieve
Apply layer-by-layer recursive "Why?" peeling (testing every barrier against **T1** prototype/capacity split, **T2** basis/metric/representation swap, **T3** dual/quotient/inversion flip, and **T4** explicit true-bedrock certificate) to BOTH:
1. **Why fixed-weight linear averaging hit sharp ceilings at $27/55$ (`{1,2,3},{1,2,4}`) and $23/47$ (`{1,2,3},{1,4,5}`):**
   - Peel the exact LP dual structure: the extremal families $F_m$ achieving $(27m+11)/(55m+20)$ and $(23m+9)/(47m+16)$ are built from a tiny support of **tight L-closed fibres**! Why do ONLY a handful of fibres out of `2,216` (or `808,154`) sit on the tight dual face?
   - **T2/T3 test:** When you move from 2 three-sets to **3 three-sets** (forcing stronger local closure constraints inside the base ground set $U_0$), WHICH triples of 3-sets push the exact fixed-weight LP value **$\ge 1/2$** (immediately proving Frankl's conjecture for EVERY union-closed family containing that triple of 3-sets!!), and which triples still stall strictly below $1/2$ with an explicit extremal family $F_m$?!
   - **T3 non-linear test:** For a pattern where linear fixed-weight averaging stalls strictly below $1/2$ (like `{1,2,3},{1,2,4}` at `27/55`), why does Gilmer/Alweiss–Huang–Sellke/Chase–Lovett **entropy averaging** or **quadratic/pairwise-coupled weighting** succeed or fail when conditioned on the local base closure $L$? Can we quantify the exact gap between linear fixed-weight LP and entropy/nonlinear bounds on these exact patterns?
2. **Bridge #5 (Column-Generation Fibre Pricing + Solved-Block Retention from `meta_search.py`):**
   - Peel why naive brute-force enumeration explodes at $|U_0| = 6$ (potentially millions/billions of L-closed fibres!), whereas **cutting-plane / column-generation pricing** (generating the single most-violated L-closed fibre for the current weight vector $w \in \mathbb{Q}_{\ge 0}^{|U_0|}$ via exact branch-and-bound / SAT-style closure pruning) combined with **solved-block retention** (retaining tight face fibres across pricing rounds, directly mirroring Verge's `meta_search.py` solved-block retention!) solves the exact rational LP over *millions* of fibres in seconds!

### Part B: Live Push (Build Engine, Calibrate Exact Controls, Solve ALL Triples of 3-Sets!)
Do NOT stop at prose — execute three concrete live pushes (budget ~8 minutes total):
1. **Push 4A (Mandatory Exact Control Calibration):**
   - Build `./bridge5_fibre_pricing.py` implementing exact column-generation pricing (exact branch-and-bound most-violated L-closed fibre oracle, ZERO heuristic misses — guaranteed exact global optimum!) + solved-block tight-fibre retention (inspired by `./inputs/meta_search.py`) + exact rational `Fraction` dual certificate verification!
   - **Mandatory Controls:** Reproduce BOTH exact theorems from `./inputs/verify_frankl_frontier.py` **without full enumeration**:
     - `{1,2,3}, {1,2,4}` -> exact `27/55` (compare fibres generated vs `2,216` total!)
     - `{1,2,3}, {1,4,5}` -> exact `23/47` (compare fibres generated vs `808,154` total — measure exact speedup factor and tight-face size!)
     - Verify a deliberately tightened impossible target (e.g. `27/55 + 1/10000`) is **rejected** with an explicit counterexample family!
2. **Push 4B (Complete Classification of ALL Non-Isomorphic Triples of 3-Sets!):**
   - Enumerate EVERY non-isomorphic triple of distinct 3-sets $\{A, B, C\}$ on $4, 5, 6, 7$ elements (checking exact intersection signatures: e.g. $K_4$-3-sets on 4 elements `{1,2,3},{1,2,4},{1,3,4}`; 5-element sunflower `{1,2,3},{1,2,4},{1,2,5}`; 5-element triangle/path/star triples; 6-element triples!).
   - For EVERY triple tractable within budget (start from $|U_0| = 4, 5$, then push $|U_0| = 6$ where naive enumeration is impossible without pricing!!):
     - Compute the **EXACT rational LP value** $v^*(A, B, C) \in \mathbb{Q}$ via exact pricing + exact `Fraction` dual weights + exact check of EVERY possible fibre (or certified exact branch-and-bound optimality proof!).
     - Identify EVERY triple where **$v^*(A, B, C) \ge 1/2$** (NEW exact Frankl-winning triples — check against known literature like Poonen 1992 / Vaughan / Morris / Marković / Bruhn–Schaudt, noting `N0` vs `N1` honestly!!).
     - For triples where $v^*(A, B, C) < 1/2$: construct the **exact matching extremal family $F_m$** proving sharpness (just like `27/55` and `23/47`!), AND test whether strict inequality `> v*` holds!
3. **Push 4C (3-Mode R4 Verifier + Lean 4 Check on Best New Theorem):**
   - Write `./verify_cluster4_union_closed.py` verifying the exact dual weights, exact pricing optimality, sharp extremal families, and tamper tests in 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical, zero `__pycache__`).
   - If a clean new sharp rational bound or `>= 1/2` triple theorem is proved on $|U_0| \le 5$, check if a concise Lean 4 certificate compiles cleanly too!

### Deliverables (write inside `./`)
1. `./WHY_PEEL_UNION_CLOSED_BRIDGE5.md`: Full T1–T4 recursive Why-Peel + complete table of exact rational bounds across triples of 3-sets + pricing speedup metrics + honest prior-art comparison (zero em/en dashes, zero host paths).
2. `./bridge5_fibre_pricing.py` + `./verify_cluster4_union_closed.py` (3-mode R4 verified, zero `__pycache__`).
3. `./RECEIPT_CLUSTER4.md` (`<=18 lines`: SHA-256s, control calibration speedup on `27/55` & `23/47`, complete table of solved triples & exact rational bounds, any `>= 1/2` winners, 3-mode R4 hash).
