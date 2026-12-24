# Stream B: LPI-95 5-Lens Neighbor Excavation (`U-1` to `U-5`) + `k = 4` (Odd Girth >= 9 -> N^2/81) & Stability/Trade-Off Frontier Strike

You are running **Stream B** of the `SOP-29 B3` Breakthrough Cascade on our verified end-to-end proof of Erdos's odd-girth `>= 7` bipartization conjecture (`D_2(G) <= N^2 / 49`, sharp for balanced `C_7` blow-ups) and low-`C_5` bound (`#C_5 <= N^5 / 60000 => D_2(G) <= N^2 / 25`).

**Primary source files to read first:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/REPORT_ERDOS23.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/verify_erdos23.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/SOP27_WHY_PEEL_ERDOS23.md`

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/neighbors_work/` (create if needed).
**Final deliverables directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/`

**Hard verification & hygiene constraints:**
- **Exact arithmetic ONLY** (`int`, `fractions.Fraction`) for all proofs, certificates, and verifier checks. ZERO floating-point tolerance checks in `probe_erdos23_neighbors.py`!
- **ZERO bare `assert` statements** in `probe_erdos23_neighbors.py` (use explicit `if not cond: raise RuntimeError(...)` so `-O` parity holds!).
- Verify `probe_erdos23_neighbors.py` in **3-mode R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout!
- **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)** in ALL written markdown/code comments.
- **Honest Law 4:** Clearly distinguish proved theorems, exact certified obstructions/walls, verified finite computations, and open conjectures. Never bluff a gap.

## The Five Mandatory `LPI-95` Lenses (`U-1` to `U-5`)

### Lens `U-1`: Resonance-Threshold Probe Stencil (`k = 4` Odd Girth >= 9 -> `N^2/81` & General `2k+1`)
This is the highest-value frontier target in the cascade:
1. **Attack Erdos Conjecture 14.12 at `k = 4`:** Does every finite simple `{K_3, C_5, C_7}`-free graph (odd girth `>= 9`) satisfy `D_2(G) <= N^2 / 81` (sharp for balanced `C_9` blow-ups)?
2. **Test the exact mechanism hierarchy systematically:**
   - **(a) 3-colouring / `K_5` lift on odd girth `>= 9`:** Run our exact `K_5` / 3-colouring lift machinery (and optimize the `q = 3` objective / weights) on `{K_3, C_5, C_7}`-free graphs. Does `q = 3` already reach `1/81`, or does it hit an exact rational obstruction wall strictly above `1/81`? If it hits a wall, find the EXACT minimal rational witness graph / weight distribution!
   - **(b) `q = 4` colouring / `K_7` or `C_9`-shell / distance-profile lifts (`N_0, N_1, N_2, N_3, N_4`):** Notice why `k = 3` worked: around a base vertex/edge/structure, `C_3` and `C_5`-freeness force neighborhood shells `N_1, N_2` to be independent sets, and a 3-colouring / `K_5` lift captures the exact `C_7` structure. At `k = 4` (`{K_3, C_5, C_7}`-free), `N_1`, `N_2`, AND `N_3` have much stronger independence/bipartiteness constraints (every ball of radius 3 around a vertex is bipartite, every pair of vertices at distance `<= 3` has constrained common neighborhoods!). Test whether:
     - a **4-colouring / 4-cut average** (or BFS-shell cut family: `S_even`, `S_odd`, `N_1`, `N_2`, `N_3`, shifted cuts on `N_0..N_4`!) closes `D_2(G) <= N^2 / 81` for ALL odd-girth `>= 9` graphs, OR
     - a **general `k` BFS-shell / `C_{2k+1}`-lift theorem** closes `D_2(G) <= N^2 / (2k+1)^2` for ALL `k >= 3` (or proves a new explicit bound `D_2(G) <= c_4 N^2` strictly beating `1/49` for odd girth `>= 9`, e.g. `1/64` or `1/72` or `1/81`)!
   - **CRITICAL:** If you PROVE `k = 4` (`D_2 <= N^2 / 81`) or a general `k` theorem or a strictly sharper `k = 4` bound, verify EVERY inequality in exact `Fraction`/`int` arithmetic and state the exact theorem cleanly so we can also Lean-formalize & Astra-referee it! If you hit a genuine obstruction, certify the exact rational wall!

### Lens `U-2`: Log / Dual-Transform Microscope
- Compare the primal bipartization deficit `D_2(G) / N^2` against its natural dual relaxations across `k = 2, 3, 4`:
  - Simple 2-cut averaging (max-degree vertex `N(v)` vs complement),
  - Weighted 3-colouring / `K_5` lift LP dual,
  - Spectral Hoffman/Lovasz lower bound on `MaxCut` via `lambda_min(A)` (`C_{2k+1}` has `lambda_min = -2 cos(pi / (2k+1))`),
  - Order-`m` flag-algebra SDP hierarchy (noting Astra's order-6 wall `3728561333/80150983996 > 93/2000` at `k = 2`).
- Pinpoint the exact algebraic reason why the 3-colouring lift closes the integrality gap completely to `1/49` at `k = 3` (and compare what happens to that gap at `k = 2` and `k = 4`).

### Lens `U-3`: Eigen-Mode / Factored-Basis Dissection & Exact `C_7` Stability
- Dissect the tight inequalities / orbits of our `k = 3` proof (`D_2 <= N^2 / 49`) under `S_3` colour symmetry and BFS-shell decomposition (`N_0, N_1, N_2, N_3`).
- **Uniqueness & Quantitative Stability Test:** Inspect the exact slack on every orbit/term of our `k = 3` proof when `D_2(G) = N^2 / 49` (or `>= (1/49 - eps) N^2`). Does equality in our proof force `G` to be a balanced `C_7` blow-up (up to `0` or `O(sqrt(eps) N^2)` edge edits)? Test exact slack on small/blown-up perturbations and prove an exact uniqueness or stability corollary if it falls out cleanly from our existing inequalities (or identify the exact non-`C_7` tight modes if any exist in the intermediate relaxation!).

### Lens `U-4`: Blemishes-as-Portals (Sharp Theorem B Trade-Off & Constant Amplification)
- Follow the two concrete "blemishes" from our original proof:
  1. **Theorem B Constant Amplification (`#C_5 <= c N^5 => D_2 <= N^2 / 25`):** In `Erdos23EndToEnd.lean`, we proved `c = 1/60000`. Note that a balanced `C_5` blow-up has `#C_5 = N^5 / 3125` (unordered 5-cycles: `(N/5)^5 = N^5 / 3125`, ordered: `10 (N/5)^5`). Using the full slack `1/25 - 1/49 = 24/1225` and tightening the `C_5`-penalized `K_5` / 3-colouring lift (or an exact linear/power trade-off **`D_2(G) <= N^2 / 49 + alpha * (#C_5 / N^3)`** or `alpha * (#C_5)^{beta} N^{2 - 5 beta}`!), how much larger can we push the rigorous, exact-rational constant `c`? Can we prove an explicit **continuous interpolation bound** between `1/49` (at `#C_5 = 0`) and `1/25` (at `#C_5 = c* N^5`), beating `1/60000` by another order of magnitude?
  2. **Why order-6 flag SDP failed at `k = 2` (`> 93/2000`):** Connect Astra's 38-weight order-6 obstruction to the `C_5`-count / 3-colouring lift boundary: what exact combinatorial invariant does the 3-colouring lift see that order-6 flag algebras miss?

### Lens `U-5`: Twin-Axis Antipode Screening + Strict Law-5 Cross-Pillar Audit
- **Antipode screening:** Compute exact `D_2(G) / N^2` (and optimal weighted blow-up `sup_w D_2(G, w)`!) on key non-`C_{2k+1}` high-odd-girth graphs in exact arithmetic:
  - Odd girth 5: `C_5`, Petersen graph (`10` verts), Clebsch (`16`), Hoffman-Singleton (`50`, or exact subgraph/spectral bound), Mobius ladders `M_{2m}`;
  - Odd girth 7: `C_7`, generalized Petersen `GP(n, r)` of odd girth 7, odd-girth-7 circulants `Cay(Z_n, S)`, Kneser `KG(7, 3)` (`35` verts, odd girth 7 -> compute exact `D_2` or sharp upper/lower bounds!), Heawood / Coxeter (`28` verts, odd girth 7 -> exact `D_2`!);
  - Odd girth 9: `C_9`, `KG(9, 4)`, odd-girth-9 circulants, Mobius ladders.
  - Check whether EVERY non-`C_{2k+1}` high-odd-girth candidate sits strictly below `1/(2k+1)^2` and quantify the exact gap!
- **Strict Law-5 Cross-Pillar Classification:** Audit links to our other pillars (1. MaxCut / signed-cycle / Ising ground state; 2. Non-split Brouwer spectral gap `k = 3`; 3. Ternary/binary weight quantization / spin packing) and assign EACH an explicit tag:
  - `EXACT_ISOMORPHISM`,
  - `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION` (with the exact mathematical obstruction!), or
  - `REJECTED_VOCAB_SMUGGLING`.

## Deliverables (write ALL 3 files + run 3-mode R4 parity check!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/probe_erdos23_neighbors.py`
   - Self-contained exact `int`/`Fraction` script covering ALL five lenses `U-1..U-5` (and any new `k = 4` / Theorem B / stability certificates!).
   - Must pass `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with byte-identical stdout and exit code 0.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_NEIGHBORS_CERT.json`
   - Emitted directly by `probe_erdos23_neighbors.py`, containing exact rational numerators/denominators, SHA-256 of verified tables, explicit list of falsified hypotheses, and Law-5 tags.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_WHY_PEEL_AND_NEIGHBORS.md`
   - Complete `U-1..U-5` synthesis + `k = 4` verdict (full proof if solved, exact obstruction cert if blocked) + Theorem B trade-off upgrade + `C_7` uniqueness/stability status + `>= 4` falsifiable open questions with small-scale falsifiers.
   - Zero em/en dashes, zero internal IDs, honest Law-4 scoping.
4. Also write a `<= 25`-line summary at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/NEIGHBORS_SUMMARY.md` for coordinator quick-read.
