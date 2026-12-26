You are acting as a ruthless, skeptical, top-journal mathematical referee performing an independent adversarial audit of a claimed **computer-assisted theorem**:

> **Claimed Theorem:** Every simple non-split graph `G` satisfies `gap_2(G) = m(G) + 3 - S_2(G) > 2 - sqrt(2)`, and `inf { gap_2(G) : G non-split } = 2 - sqrt(2)` (sharp, never attained, approached by `Q_{p,0} = C_4 + p` pendants).

## Files in Read-Only Snapshot
- `REPORT_LPI274A2_NONSPLIT_JOIN.md`: full 6-step proof sketch + receipts
- `BrouwerSharpBounds.lean`: standalone Lean 4 algebraic lemmas
- `test_nonsplit_gap.py`: exact `int`/`Fraction` checker for constants in Steps 2-5
- `bfs.cpp`: C++ hereditary search program for Step 6 (`d1 <= 29, d2 <= 11, d3 <= 5`)
- `ex10.txt`, `fn.txt`, `PRIOR_ART_BROUWER_274A.md`

## Your Adversarial Referee Mandate (TRY TO BREAK EVERY SINGLE STEP!)
Audit EVERY step line-by-line with zero charity:
1. **Step 0 (Heredity):** Verify `gap_2(G) >= m(H) - S_2(H)` from Ky Fan (`S_2(A+B) <= S_2(A) + S_2(B)`) + HMT (`S_2(F) <= m(F) + 3`). Any edge cases (isolated vertices, disconnected `H`)?
2. **Step 1 (Disconnected):** Check ALL cases of disconnected non-split `G` (including `1` nontrivial non-split component + isolates vs `>= 2` nontrivial components).
3. **Step 2 (`d_3 <= 5`):**
   - If `d_3 >= 6`, can we ALWAYS pick `4` edges to non-hubs from each of the 3 top-degree vertices? (Check edges among the 3 hubs!)
   - Check `test_nonsplit_gap.py`: do the `81` count patterns REALLY cover ALL possible graphs `H` formed by `3` hubs each sending `4` edges into `V \ {h_1, h_2, h_3}`? (Check vertex multiplicities / overlap patterns / shared neighbors / exact eigenvalue lower bound!)
4. **Step 3 (Two-hub graphs):**
   - Verify EVERY case (`uv in E` -> split; `c=0, t>=2`; `a,c>=1, t>=1` with `max(a,c)>=2` AND `a=c=1`; `t=0`; `c=0, t<=1`).
   - Check the exact characteristic polynomials, eigenvalue ordering (`nu_3`, `nu_4` — could `mu_1 + mu_2` come from a different pair of roots or multiplicity-1 eigenvalues `1` or `2`?! CHECK THIS CAREFULLY!!), and interval inequalities!
5. **Step 4 (`d_2 >= 12`):**
   - Verify Li-Pan `[LP]`: does `mu_2(G) >= d_2(G)` hold for EVERY connected simple graph with `n >= 3` without exception? (Check known exceptions like `K_n`? Wait: for `K_n`, `mu_2 = n > n-1 = d_2`; what about `K_3`, `P_3`, `C_4`, `K_{2,m}`, stars `K_{1,m}` where `d_2 = 1, mu_2 = 1`? Check whether there is ANY connected graph `n >= 3` with `mu_2 < d_2`!)
   - Verify the exact orthogonal-projection derivation `sum_{k=1}^2 x_{k,i}^2 <= d_3 / (d_2 - d_3)^2`, `tr(P L_e) <= 4 d_3 / (d_2 - d_3)^2 < sqrt(2) - 1`, and `gap_2(G) >= gap_2(G_0) + r(1 - tr)`!
   - WAIT: check whether `G_0` being split vs non-split matters when `r >= 1`! Notice if `r >= 1` and `1 - tr > 2 - sqrt(2)` (i.e. `tr < sqrt(2) - 1`), then since `gap_2(G_0) >= 0` by HMT (even if `G_0` IS split!), `gap_2(G) >= 0 + 1 * (1 - tr) > 2 - sqrt(2)`!! CHECK THE ARITHMETIC `4 * 5 / (12 - 5)^2 = 20/49 = 0.408163... < sqrt(2) - 1 = 0.4142135...`!! Verify every inequality AND check if `d_i` could equal `d_2` or exceed `d_3`!
6. **Step 5 (`d_2 <= 11, d_1 >= 30`):**
   - CHECK EVERY SINGLE BOUND LIKE A HAWK!!
   - Verify `theta = lambda_1(L(B) + D) <= 16` (does `d_2 <= 11, d_3 <= 5` ACTUALLY force `theta <= 16` via Perron test vector = degrees? Check a vertex `u` of degree `11` in `G` adjacent to `v` and to `10` vertices of degree `<= 5` vs NOT adjacent to `v`! Write out the exact row sum of `diag(d)^{-1} (L(B) + D) diag(d)` or `|L(B)+D|` — remember `L(B)+D` has NEGATIVE off-diagonals so Perron-Frobenius applies to `|L(B)+D| = 2 D_B + D - A_B` or `deg(u) + deg(w)` edge bound!! CHECK IF THERE IS A COUNTEREXAMPLE TO `theta <= 16` OR TO `mu_1 < d_1 + 1 + (d_1 + b)/(d_1 (d_1 - theta))`!!).
   - Verify the Schur complement inequality `mu_1 < d_1 + 1 + (d_1 + b)/(d_1 (d_1 - theta))`! (Compute the exact `1`-vertex Schur complement of `L(G)` on `v`: `mu_1 - d_1 = 1_N^T (mu_1 I - (L(B) + D))^{-1} 1_N`! Wait: `1_N^T 1_N = d_1`, NOT `1`! Check if `(L(B) + D) 1_N` cancels `d_1` via the `1` vector of `G`!! Derive it from scratch and check if there is ANY missing factor or error!).
   - Verify EVERY case of the `V = b + 2 - theta` classification (disconnected `B`, cycles in `B`, non-star trees `q >= 6`, `q = 5`, `P_4`, stars with centre not adjacent to `v`, `b >= 17 -> V >= 3`)!
7. **Step 6 (`bfs.cpp` finite search):**
   - Audit EVERY line of `bfs.cpp`:
     - Does starting from `K_2` and adding 1 edge (either a new leaf or an edge between existing vertices) reach EVERY connected graph up to isomorphism while preserving connectedness at every intermediate step? (Yes, spanning tree + remaining edges! WAIT: does `m(H) - S_2(H) <= c_0` hold for SOME connected edge-adding chain from `K_2` to `G`? YES, because `m(H) - S_2(H) <= gap_2(G) <= c_0` holds for EVERY subgraph `H` of `G`, so EVERY spanning-tree-first chain stays connected AND satisfies `m(H) - S_2(H) <= c_0` at EVERY step!!).
     - CHECK `norm()` twin-class merging & `sp()` twin-class splitting: could `sp()` miss a non-isomorphic child (e.g., adding an edge between two vertices in the same twin class when `m[i] == 2` vs `m[i] >= 3` — LOOK AT LINE 32 OF `bfs.cpp`: `if(i==j){ if(h.m[i]==1)y=i; else y=sp(h,i);}` — CHECK THAT LINE!!)?!
     - CHECK `canon()` canonicalization (could two NON-isomorphic graphs collide in `canon()` or `KH` hash? Note `unordered_set<Key, KH>` compares full `Key` on collision, so check ONLY `canon()` & `dec()` bit-packing on line 24!).
     - CHECK `S2()` eigenvalue computation on twin-class quotient matrix (`M[i][j] = -sqrt(m_i m_j)` plus eigenvalues `d` of multiplicity `m_i - 1` -> does `put(d)` twice for `m_i >= 3` capture ALL eigenvalues of `L(G)`?!).
     - CHECK floating-point error risk (what is the tightest margin near `m - S_2 = c_0`, and what is needed to make Step 6 100% rigorous interval/exact arithmetic?).
8. **Lean 4 (`BrouwerSharpBounds.lean`) & Python (`test_nonsplit_gap.py`):** Check for any vacuity, hidden assumptions, or mismatch with the proof.

## Required Output
Return a structured, brutally honest referee report (`<= 85` lines) with:
- **REFEREE VERDICT:** `SOUND_PENDING_EXACT_STEP6` / `FIXABLE_GAPS_FOUND` / `FATAL_FLAW`
- **BLOCKING GAPS / BUGS FOUND:** numbered list with exact step / `file:line` / counterexample if any (or `None`).
- **EXACT FIXES NEEDED TO MAKE THIS A PUBLISHABLE ZERO-GAP `N2` PROOF:** numbered checklist (including exact Step 6 interval/exact certification spec).
- **VERIFICATION OF EACH STEP (0..6):** 1-2 line verdict per step (`SOUND` / `NEEDS_TIGHTENING` / `BUG`).
