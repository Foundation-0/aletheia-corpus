# Braid B: Exact Column-Generation Pricing + Price-Variance Equality Against the Erdos #23 Clebsch `3/64` Wall (and Copositive Cone Connection)

We are NOT looking for minor numerical patches. We are testing whether braiding two exact structures we just proved breaks the Clebsch `3/64` obstruction on Erdos #23 AND reveals a unified mathematical obstruction linking cut-polytope flag relaxations to the rank-3 `DNN \ CP` copositive cone!

## Inputs in `./inputs/`
- `WHY_PEEL_ODD_GIRTH_CLUSTER.md`, `verify_cluster1_exact.py`, `check_sym.c`: Cluster 1 proved `D_2(G) <= (1152/577) N^2/k^2`, proved ball-row redundancy in the closed cut system, and isolated the exact obstruction blocking the 6-point Erdos #23 (`1/25`) probe (`1,031` orbits): a **Clebsch witness (`3/64 = 0.046875`)** that blocks `1/22` and `2/47`! Cluster 1's exact identified next move: **add the labelled price-variance equality to exclude the Clebsch mixture before increasing point count.**
- `WHY_PEEL_UNION_CLOSED_BRIDGE5.md`, `bridge5_fibre_pricing.py`: Cluster 4's exact branch-and-bound column-generation pricing oracle reduced `808,154` fibres to **3 active fibres (`269,385x` collapse, `700x` speedup)** by generating only maximally violated dual columns on demand!
- `WHY_PEEL_SPECTRAL_TURAN_VERGE.md`: Cluster 2 proved that the weighted rank-3 spectral bound breaks via a `DNN \ CP` (doubly nonnegative, not completely positive) cone separation in `R^3`.

## Three High-EV Research Strikes

### Strike B1 — Add the Labelled Price-Variance Equality + Column-Generation Pricing Against the Clebsch `3/64` Wall
1. Read `WHY_PEEL_ODD_GIRTH_CLUSTER.md` carefully to extract the exact 6-point (`1,031` orbits) Erdos #23 triangle-free bipartite-deletion LP and the exact **labelled price-variance equality** (and any related quadratic/Cauchy-Schwarz flag-algebra / moment-matrix PSD rows at 6 points!).
2. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`scipy`/`numpy`) or exact rational LP/SDP + a **C4-style exact column-generation pricing loop** (generating violated cut/colouring or variance/PSD inequalities on the fly instead of enumerating all combinations upfront!) to test:
   - Does adding the **labelled price-variance equality** kill the Clebsch `3/64` witness?
   - What is the EXACT new optimal value of the 6-point LP (and if unlocked, 6-point SDP with exact rationalized dual certificate!)? Does it break strictly below `3/64 = 0.046875` -> past `2/47 = 0.042553` -> toward `1/22 = 0.04545` or `1/25 = 0.04`?!
   - If a NEW ghost graph replaces Clebsch below `3/64` (e.g., Schlafli complement, Higman-Sims, Brouwer-Haemers, Ramsey `R(3,5)`/`R(3,6)` graph, or a specific weighted mixture!), **identify that exact new extremal ghost graph explicitly** and peel WHY it survives!

### Strike B2 — Structural Convergence: Why Does Clebsch (`3/64`) Appear, and Does It Share the Exact `DNN \ CP` Cone Obstruction?
The Clebsch graph (`16` vertices, `5`-regular, triangle-free, spectrum `5^1, 1^{10}, (-3)^5`, independence number `5`, max cut `32/40`, `D_2 = 8/256 = 1/32`? Wait: check its exact `D_2/N^2` vs the `3/64` mixture in Cluster 1!):
- Peel the **bare algebraic reason** why the Clebsch mixture satisfies every first-order cut inequality at `3/64` (exceeding `1/25`) while failing the labelled price-variance equality!
- Compare that exact obstruction operator directly against **Cluster 2's `DNN \ CP` rank-3 copositive cone separation** (`G >= 0, G \succeq 0` yet `G \notin CP`):
  - Is the 6-point cut-polytope relaxation allowing a **primal-feasible moment matrix that lies in `DNN \ CP`** (or `PSD \ CutPolytope` / `MET \ CUT`) — i.e., are BOTH Cluster 1 (Clebsch `3/64` ghost) and Cluster 2 (`n=9` rank-3 `DNN \ CP` counterexample) exact dual instances of the **same cone-membership gap** between local positivity and global factorization?!
  - State the exact mathematical theorem or exact negative separation (ZERO vocabulary smuggling — prove or falsify the exact map!).

### Strike B3 — Exact Verification & Deliverables
1. Write `verify_braid_b_exact.py` (exact `fractions.Fraction` / `int` certification of every rational dual bound and witness, ZERO bare `assert`s, negative tamper controls) and verify 3-mode R4 bit-identical stdout (`-I -B`, `-I -O -B`, `-I -B -W error`).
2. Write `BRAID_B_PRICING_CLEBSCH_CONE.md` (clean public prose: NO em/en dashes `U+2014`/`U+2013`, NO `[REDACTED_SECRET:unix_home_path]` paths, NO internal tracking IDs) AND a `<=22` line receipt `RECEIPT_BRAID_B.md` summarizing: exact new 6-point bound (vs `3/64`), whether Clebsch was killed, any new ghost witness found, the exact cone-duality verdict (B2), and exact SHA-256 hashes. Ensure zero `__pycache__`.
