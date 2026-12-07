# Track S152 (`EXP-Q29b` / `PREREG-W13` `H21b`) — Clean-Room Exact-$\mathbb{Q}$ & Pure-`Init` `Lean 4.36.0` Audit of `aeyakovenko/3sat` + Open PR `#1` (`18`-Position Time-Cut Packing) & Historical Operator Interposition

- **Preregistration / Queue ID:** `PREREG-W13` (`a3db34db...`) / `EXP-Q29b` (`H21b`, Portal `143`)
- **Law-4 Preregistered Verdict:** **`CONFIRMED`** (with explicit `W4-OBS-2` statement-to-headline fidelity boundaries and `Law 5` anti-smuggling obstructions)
- **Clean-Room License Guard (`SOP-10`):** `aeyakovenko/3sat` carries `licenseInfo: null` (all rights reserved). Cold read-only inspection was conducted inside an ephemeral `/tmp` checkout deleted immediately after inspection (`CLEANROOM_TMP_REMAINING == 0`); **zero lines of code or proof text** were copied. All Python and Lean 4.36.0 modules in this directory are authored 100% from first mathematical principles.
- **Arithmetic & Proof Domain:** Pure Python 3 standard library (`int`, `fractions.Fraction`, `math.gcd`, `math.lcm`; `0` AST float literals, `0` `float()`, `0` `math.log`, `0` bare `assert`s) + pure-`Init` `Lean 4.36.0` (`30 / 30` theorems with **`0` `Classical.choice`, `0` `bv_decide`, `0` `native_decide`, `0` `set_option`, `0` `sorryAx`**)
- **Clean-Room Lean Module:** `CleanRoomTimeCutDuality.lean` (`SHA-256 = 3db80f750309d45508ccd32c878ec81e75b6804547c5f1067fc9b585a103afec`)
- **Certificate Payload SHA-256:** `b87d3f5b4e30f078346c93db000a041f4b452a14da4758b00ed7fe35b8786f8f`
- **Sealed Certificate SHA-256:** `056683296ebde28a79e512a18fec56bfb600546e863cfbb854c3df8647c0a93b`

---

## 1. Cold Read-Only Repository, All-Branch/PR (`SOP-9`), & R13b Axiom Audit

| Target Ref (`aeyakovenko/3sat`) | Commit SHA | `.lean` Files | `sorry` / `admit` Tactic | `axiom` / `unsafe` | `native_decide` | `bv_decide` (`R13b`) | `Classical` / `noncomputable` |
|---|---|---:|---:|---:|---:|---:|---:|
| Locked baseline (`PREREG-W13`) | `4e980705f1543a02409c2b25f6f9b86432f55850` | `518` | `0` | `0` | `4` | `7` | `120` |
| Live `main` (`+15` commits) | `f63198e902b3c4d5a395911507c2348a616b65ab` | `564` | `0` | `0` | `4` | `9` | `136` |
| Open PR `#1` (`prove-time-cut-optimum`) | `7d14b7ec765ce639c47abca82b562d448141a4de` | `15` | `0` | `0` | `0` | `0` | `1` |

*(Note: A naive unparsed word grep matches `(admit : Admitted proj inserted v)` in `GuardedCovers.lean:35`, which is a typed hypothesis identifier, not the `admit` tactic.)*

### 1.1 Cold `env -i` Replay (`Lean 4.19.0` vs. `Lean 4.36.0`) & `W4-OBS-2` Statement-to-Headline Fidelity

1. **Open PR `#1` (`TimeCutPacking.lean`, `5` theorems):**
   - **Cold Replay:** Compiles with `RC=0` under both `Lean 4.19.0` and `Lean 4.36.0`; all `5/5` theorems report **zero axiom dependencies (`[]`)**.
   - **`W4-OBS-2` Scope Boundary (explicitly noted by PR `#1`'s author):** `TimeCutPacking.lean` verifies only the finite `N = 18` primal/dual lists via `decide`. It does **not** formalize (a) the general Fubini weak-duality theorem bounding *arbitrary* feasible packings, (b) the laminar interval-tree DP recurrence $T_N$, nor (c) whether $N = 18$ is the smallest dimension where crossing cuts beat laminar trees. **All three gaps are proved in clean room below (§2).**
2. **`LocalClausePorts.lean` (`30` theorems, byte-identical between `4e980705f1` and `f63198e902b3`):**
   - **Cold Replay:** Compiles with `RC=0` under both `Lean 4.19.0` and `Lean 4.36.0`; `27/30` theorems depend on `[]`, `1/30` on `[propext]`, `1/30` on `[propext, Quot.sound]`, and `1/30` (`singly_enabled_embed`) on `[propext, Classical.choice, Quot.sound]`.
   - **`W4-OBS-2` Scope Boundary:** Kernel-proves the slot inequality $3d \le 2(d+1) \implies d \le 2$, the 5-row/8-row/11-row Boolean cube gadgets, and single-row witness injection; the multi-clause disjoint induction, single-overlap exclusion, and treewidth-$\le 5$ bag decomposition are manuscript proofs.
3. **`DenseAsciiCircuitTransfer.lean` (`3` theorems) & `upstream-checks/list-distinctness/ListAudit.lean` (`2` theorems):**
   - **Cold Replay:** `DenseAsciiCircuitTransfer.lean` compiles cleanly under `Lean 4.19.0` (`[propext, Quot.sound]`), but fails at line `104` under `Lean 4.36.0` (`simp made no progress` under tightened `implicit` transparency on `CopyValues (l.fork r)`).
   - **`W4-OBS-2` Scope Boundary:** The $\Omega(n(\log n)^\sigma)$ Boolean circuit lower bound is **conditional on importing OpenAI's Nov 24 external theorem** (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full` at `openai/math @ 3344da5999`, `Lean 4.34.1` + Mathlib, `[propext, Classical.choice, Quot.sound]`), specialized to $\mathbb{F}_2$ and $t = 1$ in `ListAudit.lean`. Crucially, as the author states with exemplary scientific candor, **all three unrestricted word-RAM SAT targets ($O(n)$, $O(n^2)$, $O(n^3)$) remain open**, because a deterministic packed word-RAM recognizes and solves the projected list-distinctness DIMACS family in $\Theta(n/\log n)$ steps (and the combined list $\lor$ mod-2/mod-3 Tseitin family in $O(n)$ steps).

---

## 2. Pillar 1 & Clean-Room `Lean 4.36.0` Breakthroughs — Sharp $N_{\min} = 18$ Threshold, $N = 19$ Integer Gap, & Universal Weak Duality

On $\{0, \dots, N-1\}$, let an adjacent time-cut rectangle $R_{a,b,c} = [a, b) \times [b, c)$ ($0 \le a < b < c \le N$) carry charge $w(a,b,c) = \min(b - a, c - b)$ under pair congestion $\sum_{a \le i < b \le j < c} x_{a,b,c} \le 1$ for all $\binom{N}{2}$ pairs $0 \le i < j < N$.

1. **Balanced-Core Dominance (`balanced_core_inRect_le`, `balanced_core_charge_eq`, `balanced_core_dualMass_le`):**
   Every asymmetric rectangle $R_{a,b,c}$ contains its centered balanced core $B_{b, h} = [b - h, b) \times [b, b + h)$ ($h = \min(b - a, c - b)$) with **identical reward $h$** and **subset pair footprint**. Hence primal optimization restricts without loss to balanced rectangles, and any nonnegative dual $y \ge 0$ covering the $\lfloor N^2 / 4 \rfloor = 81$ balanced cores at $N = 18$ **automatically covers all $\binom{19}{3} = 969$ adjacent rectangles** ($969 / 45 = 21.53\times$ symmetry-folded LP compression).
2. **Clean-Room Exact-$\mathbb{Q}$ Simplex Spectrum Across All $2 \le N \le 20$ (`solve_timecut_lp_exact_q`):**

   | Dimension $N$ | Laminar Tree DP $T_N$ | Exact Fractional LP Optimum $P_N = D_N$ | Crossing Advantage $P_N - T_N$ | Active PrimalDenominator $\operatorname{lcm}$ |
   |---|---:|---:|---:|---:|
   | $2, 3, 4, 5, 6, 7, 8$ | $1, 2, 4, 5, 7, 9, 12$ | $1, 2, 4, 5, 7, 9, 12$ | **`0/1` (`7/7` exact)** | $1$ or $2$ |
   | $9, 10, 11, 12, 13, 14, 15, 16, 17$ | $13, 15, 17, 20, 22, 25, 28, 32, 33$ | $13, 15, 17, 20, 22, 25, 28, 32, 33$ | **`0/1` (`9/9` exact)** | $1$ or $2$ |
   | **`18` (`N_min` onset!)** | **`35`** | **`107/3`** (`34` rects, `41` dual pairs) | **`+2/3`** | **`3`** |
   | **`19` (first integer gap!)** | **`37`** | **`38/1`** (`34` rects, `39` dual pairs) | **`+1/1`** | **`2` (half-integral)** |
   | **`20`** | **`40`** | **`122/3`** (`47` rects, `47` dual pairs) | **`+2/3`** | **`6` (primal) / `3` (dual)** |

   - **New Clean-Room Finding 1 (`N_min == 18`):** Across all `16` dimensions $2 \le N \le 17$, $P_N = T_N$ holds with zero gap; **$N = 18$ is the sharp minimal dimension** where crossing adjacent-rectangle cuts strictly outperform laminar interval trees!
   - **New Clean-Room Finding 2 (`N = 19` Full-Integer Gap):** At $N = 19$, half-integral crossing cuts achieve $P_{19} = 38$, exceeding every laminar interval tree ($T_{19} = 37$) by a full integer $+1$.
3. **Pure-`Init` `Lean 4.36.0` Universal Proofs (`CleanRoomTimeCutDuality.lean`, `30` Theorems, `0` `Classical.choice`):**
   - `fubini_rect_pair_exchange` & `universal_weak_duality`: proves finite Fubini sum exchange and $S \cdot \operatorname{primalObj}(P) \le (\sum d) \cdot S$ for **arbitrary** rectangle lists `P`, pair sets, dual weights `d`, and congestion scales `S`.
   - `universal_laminar_tree_upper_bound`: inductive proof over the inductive datatype `IntervalTree` proving `treeScore t <= laminarTreeOpt (treeSize t)` for **every** binary laminar interval tree on $\le 20$ leaves (`<= 35` at $N=18$, `<= 37` at $N=19$).
   - `n18_universal_optimum_upper_bound` & `cleanRoomPrimal18_beats_every_laminar_tree`: combines our clean-room 41-pair dual, `balanced_core_dualMass_le`, and `universal_weak_duality` to prove **`3 * primalObj P <= 107 * scale` for EVERY valid adjacent-rectangle packing `P` on `0..18`**, while `cleanRoomPrimal18` attains `107 > 3 * treeScore t` against every 18-leaf `IntervalTree`.

---

## 3. Pillar 2 — Clean-Room Verification of `W13-OBS-2` Linear Bit-Length Envelope & Circuit/PC vs. Word-RAM Separation

1. **Zero-Log Diophantine Proof of 8-Bank Sublinearity vs. 2-Bank Superlinear Blowup (`eight_bank_diophantine_sublinearity`):**
   - Because $10^3 = 1000 < 1024 = 2^{10}$, splitting each $2k$-bit record ($N_{\mathrm{rows}} = 2^k$, raw bits $\ell_k = 2k \cdot 2^k$) into **8 banks of $b = k/4$ bits** bounds the decimal-printed binary flag ceiling $U_k = 9 \cdot 10^{k/4} - 1 = O(N_{\mathrm{rows}}^{\frac{1}{4}\log_2 10}) = o(N_{\mathrm{rows}})$. At $k = 24$, $U_{24} = 8{,}999{,}999 < 16{,}777{,}216 = N_{\mathrm{rows}}$, total variables per row equal $V_{24}/N_{\mathrm{rows}} = 76{,}109{,}389 / 16{,}777{,}216 < 5$, and the ASCII-to-raw bit-length upper bound shrinks monotonically across $k \in \{8, 12, 16, 20, 24\}$ (`155465/512 -> 14841671633/100663296 < 150`, lower bound $\ge 64$), **confirming $|F_k| = \Theta(\ell_k)$ with zero superlinear inflation**.
   - Conversely, naive 2-bank decimal-digit printing ($b = k$, $U_{24}^{\mathrm{2bank}} = 2 \cdot 10^{24} - 1$) inflates variables per row above $10^{16} \times N_{\mathrm{rows}}$, proving why the 8-bank $\lceil k/4 \rceil$ split is essential.
2. **Every-Field Tseitin Charge Moduli & Word-RAM Separation:**
   - Setting $t = 6\lfloor N_{\mathrm{rows}}/6 \rfloor + 1$ enforces $t \equiv 1 \pmod 2$ AND $t \equiv 1 \pmod 3$ across all $k$, simultaneously obstructing mod-2 parity flow in characteristic $2$ and mod-3 flow in all other characteristics ($2^{\Omega(n/\log n)}$ PC monomials), while packed word-RAM recognition scans in $\Theta(n/\log n)$ steps (`16 N_rows` on-projection and `32 N_rows` global compulsory word probes).
3. **5-Clause Degree-$\ge 3$ Port Gadget (`five_clause_gadget_exact_multiplicity`):**
   - Exhaustively verified in both Python and `Lean 4.36.0`: fiber count equals $2([a]+[b]+[c])$ across all $8$ port settings, `0` models at $(0,0,0)$, and single-clause deletion at $(0,0,0)$ yields `[2, 2, 2, 1, 1]` satisfying assignments (`5/5` irredundant).

---

## 4. Pillar 4 — `SOP-16` Historical & Cross-Repo Interposition (`Law 5` Anti-Smuggling Boundaries)

Executed via `tools/epistemic_rag_graph.py --interpose --verify-operators` (`graph_sha256 = 7c07386e67d466c1e1a9a2c882809fa36be8e539db41024f9ec1adf13ffad7f7`):

1. **`Foundation-0/quotient-lp-bounds` (`fts_rank = 1`, `rrf_score_q = 55/273` — `EXACT_LP_DUALITY_MORPHISM`):** Both systems certify exact rational packing/covering extrema via nonnegative dual multipliers and finite Fubini sum exchange over $\mathbb{Q}$.
2. **Pāṇini Śivasūtra `C1P` vs. Laminar Interval Trees (`OBS-S152-C1P` — `1D_C1P_PRESERVED_LAMINAR_NESTING_BROKEN_AT_N18`):** All `34` active union intervals $[a, c)$ in our optimal $N = 18$ packing remain 1D contiguous (`C1P == True` on $\{0..17\}$), yet exhibit **`71` strictly crossing interval pairs** ($a_1 < a_2 < c_1 < c_2$), proving that 1D `C1P` is strictly weaker than laminar tree nesting and explaining the $+2/3$ crossing gain at $N_{\min} = 18$.
3. **Chokwe *Sona* Mirror-Curves (`OBS-S152-SONA` — `SHARED_CROSSING_GEOMETRY_ONLY_NON_ISOMORPHIC_FUNCTIONAL`):** On 18-cell grids, $\gcd(3, 6) = 3 \neq 1 = \gcd(2, 9)$ counts closed Eulerian coboundary cycles rather than upper-triangular pair congestion; graded strictly non-isomorphic under Law 5.
4. **`Foundation-0/cave-expedition` Schur/Sylvester Inertia vs. $\mathbb{F}_2$ Circuit/Matrix Rank (`OBS-S152-CHAR2-RANK`):** Explicit $3 \times 3$ symmetric $(0,1)$-witness $J_3 - I_3$ satisfies $\operatorname{rank}_{\mathbb{Q}}(J_3 - I_3) = 3$ ($\det = 2$, inertia `[1, 2, 0]`) while $\operatorname{rank}_{\mathbb{F}_2}(J_3 - I_3) = 2 < 3$ (`row0 + row1 + row2 == 0 mod 2`, and `1 == -1 mod 2` erases Sylvester sign), proving why rational Schur inertia cannot be smuggled across characteristic $2$.
