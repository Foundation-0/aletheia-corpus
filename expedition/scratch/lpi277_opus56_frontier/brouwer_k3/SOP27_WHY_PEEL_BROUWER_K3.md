# SOP-25 x SOP-27 Why-Peel and T1-T4 False-Bedrock Audit: Non-Split Brouwer Gap (`k = 3` and General `k`)

## 0. Scope and Executive Verdict

This document audits every theorem, proof step, Lean 4 declaration, and exact C++/Python verifier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3` (`REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, `verify_brouwer_k3.py`, `work/bfs_k3_exact.cpp`, `work/gen.hpp`, `work/cert_k3_exact.txt`) under SOP-25 (expectation-mismatch inversion), SOP-27 (recursive why-peeling to true bedrock), and the T1-T4 false-bedrock sieve.

**Top-line verdict:**
1. **All proved theorems in `REPORT_BROUWER_K3.md` (Sections 1-7) and the exact certificate (Section 8) are mathematically sound.** No proof fails or contains a fatal error.
2. **One real CI break was found in `BrouwerK3Sharp.lean` under Lean `v4.36.0`:** lines 271, 274, and 277 fail `#guard_msgs` because `cograph_nonneg`, `cograph_gap_ge_one`, and `integer_gap` depend only on `[propext, Quot.sound]` in Lean 4.36.0 (without `Classical.choice`), whereas Lean 4.37.1 emits `[propext, Classical.choice, Quot.sound]`. Every proof body and `Lean.Grind.CommRing` compiles cleanly in both 4.36.0 and 4.37.1.
3. **Four supposed "walls" in `REPORT_BROUWER_K3.md` turn out to be false bedrock** and break immediately under T2/T3 representation swaps (full proofs in `PINGPONG_R1_NEON.md`, verified with zero floats by `work/pp_neon_check.py`, 27,151 checks):
   - The `4k(k+1)` universal bound (Section 5, `c_3 >= -42`) collapses to the subquadratic SOS bound `S_k(G) <= e(G) + k(k+1)/2 + k^(3/2)`, i.e. `gap_k(G) >= -k^(3/2)` (`c_3 >= -3*sqrt(3)`, rational `-21/4`), slashing the unconditional degree cutoff `D_3` from `215` to `39` (and `19` conditional on `gap_3 >= 0`).
   - Section 9's "no effective hub rate" breaks via an exact 6-line Quantitative Hub-Peeling Lemma giving explicit `O(1/d_u)` finite-degree bounds with zero error when `t = 1, Lambda = 0`.
   - Section 9's open `l = 2` limit wall (`Phi_2(H, Delta) >= 2 - sqrt(2)`) breaks completely for ALL split graphs `H` (`Phi_2(H, Delta) > 2 - sqrt(2)` unconditionally), reducing all `l = 2` limits to `min(2 - sqrt(2), c_2)` and eliminating all infinite limits at `k = 3` given `c_2 = 2 - sqrt(2)`.
   - The all-`k` non-split family frontier expands far beyond cographs to ALL non-split regular graphs (`>= 3 - sqrt(5)`, sharp uniquely at `C_5, k = 2`; `>= 1` for all other regular graphs), ALL non-split trees for `k != 2` (`>= 1`), saturated cones `K_r join H` (`r >= k`), and the modular/bridge-splitting closure.

---

## 1. Theorem-by-Theorem Audit Under T1, T2, T3, T4

### Section 1: Exact Identities (Cone, Union, Complement)
- **T1 (Edge-case & bug check):**
  - Cone identity `gap_(k+1)(K_1 join H) = gap_k(H)` correctly requires `0 <= k <= n - 1`. At `k = n` it fails by `+1` because `mu_n(H) = 0` stays `0` rather than shifting to `1`. The report handles `k = |H|` properly when deducing `c_(k+1) <= c_k` by padding with an isolated vertex.
  - Saturated cones (`r >= k` universal vertices, `G = K_r join H`) are omitted in Section 1; direct calculation gives `gap_k(K_r join H) = e(H) + (r - k)|H| + (r - k)(r - k - 1)/2 >= e(H) >= 2` unconditionally for every non-split `H`.
  - `BrouwerK3Sharp.lean` formalizes only the integer identities `cone_shift`, `coneIter_gap`, `union_gap`, `compl_gap`, `hub_shift` without the `k <= n - 1` guard or eigenvalue definitions (honestly disclosed in Section 10).
- **T2/T3 (Representation & duality):** Complement invariance `gap_k(G) = gap_(n-1-k)(G^c)` is a structural symmetry that halves not only finite search (`k <= floor((n-1)/2)`) but also analytic degrees (reducing `d`-regular graphs to `d <= (n-1)/2`) and structural decompositions (converting disconnected unions into co-disconnected joins).

### Section 2: Cographs (`gap_k(G) >= 1` for Non-Split Cographs)
- **T1 (Edge-case & bug check):**
  - The induction on `n` is completely well-founded: when `G^c = A + B`, `k < n` flips to `G^c` (which immediately enters the union branch on strictly smaller `A, B`), while `k = n` uses `gap_n(G) = e(G^c) + n >= n + 2 >= 2`.
  - Subtle Lean discrepancy: `REPORT_BROUWER_K3.md` rightly notes the proof does not use spectral integrality, yet `BrouwerK3Sharp.lean` defines `Profile` with `g : Nat -> Int`, silently restricting the formalization to integer gaps. The proof uses only ordered additive monoid monotonicity (`0 <= g_1 a`, `0 <= g_2 b`, `1 <= a*b`, `0 < e -> 1 <= e`) and generalizes verbatim to any linearly ordered ring `R`.
- **T2 (Representation swap / why-peel):**
  - *Why #1:* Why did cographs give `>= 1` without touching eigenvalues? Because the union identity produces a strictly positive cross term `ab >= 1` whenever both sides contribute to `S_k`, and edge count `e(B) >= 1` whenever one side contributes zero eigenvalues.
  - *Why #2:* Strip the label "cograph": the proof never used `P_4`-freeness except to guarantee a top-level union or join! Therefore the exact same 4-line proof gives a **Modular Composition Theorem**: for ANY Brouwer-valid graphs `A, B` with `e(A), e(B) >= 1`, `gap_k(A + B) >= 1`, and dually if neither `A` nor `B` is a clique (`e(A^c), e(B^c) >= 1`) and `A^c, B^c` satisfy Brouwer, then `gap_k(A join B) >= 1`.
  - *Why #3 (Bedrock):* Any minimal non-split counterexample to `gap_k(G) >= 1` (under Brouwer for smaller graphs) must be **connected** (mod isolated vertices) AND **co-connected** (mod universal cone vertices `K_r`, which drop `k` to `k - r`). Complete multipartite graphs are merely a subcase of cographs.

### Section 3: The Case `k = 1` (`c_1 = 1`)
- **T1 (Edge-case & bug check):**
  - Completely airtight. Every step in Merris' bound `d_u m_u = d_u + |N_2(u)| <= n - 1` holds cleanly in trees (no triangles or 4-cycles, so `{u}`, `N_1(u)`, `N_2(u)` are pairwise disjoint). Convexity of `d + (n-1)/d` on `[2, n-3]` holds for all `n >= 5`.
  - Bonus sharpness observation: for `n >= 6`, `d + (n-1)/d < n - 1` strictly, and at `n = 5` (`P_5`), `mu_1(P_5) = 3 + phi < 4`, so EVERY non-split tree has `gap_1(T) > 1` strictly. Equality `gap_1(G) = 1` is attained by `2K_2`, `C_4`, and `K_(1,s) + K_2` (not uniquely `2K_2`; the report accurately states "attained by `2K_2`").

### Section 4: Upper Bound `c_k <= 2 - sqrt(2)` (`k >= 2`)
- **T1 (Edge-case & bug check):**
  - Quotient matrix on `(h, {a,c}, b, pendants)`, orthogonal modes (`2` mult 1; `1` mult `p-1`), cubic `f_p(x) = (x-1)(x-2)(x-4) - p(x^2 - 4x + 2)`, sign changes, and rate `r_3 - alpha <= 2(sqrt(2)-1)/p` are all exact and independently certified in both `BrouwerK3Sharp.lean` and `verify_brouwer_k3.py`.
- **T2/T3 (Why-peel on the witness):**
  - Why does `C_4 + p pendants` give `2 - sqrt(2)` while cographs stop at `1`? Because `C_4` is a cograph (`gap_2 = 1`), and attaching `p` pendants at a single vertex `h` creates an induced `P_4` inside the quotient neighborhood structure (breaking cograph/spectral integrality) while turning `h` into a hub whose deleted remainder `C_4 - h = P_3` has `Delta(centre) = 1`, dropping `Phi_1` from `1` to `2 - sqrt(2)`.

### Section 5: Universal Bound `S_k(G) <= e(G) + 4k(k+1)`
- **T1 (Bug/slack check):**
  - Proof is valid, with three sources of avoidable slack:
    1. For fixed `u` with `q = 1 - p_u > 0`, `sum_{v != u} (p_v + P_uv^2 / q) = (k - p_u) + p_u = k`, not `k + p_u <= k + 1` (the report drops `-p_u`).
    2. Edges with both endpoints in `{u : p_u > 1/4}` are counted twice.
    3. The fixed threshold `1/4` admits up to `4k - 1` heavy vertices.
- **T2 (False-bedrock break!):**
  - *Why did Section 5 give a quadratic `-3.5 k^2` floor?* Only because it bounded `x_uv = p_u + p_v - 2 P_uv - 1` asymmetrically with a single threshold `1/4`.
  - *Representation swap:* Introduce a tunable threshold `tau in (0, 1)` with `alpha = 1/tau`, `beta = 1/(1 - tau)` and the exact sum-of-squares identity
    `alpha a b + beta c^2 - (a + b - 2c - 1) = alpha (a - tau)(b - tau) + beta (c + 1/beta)^2 >= 0`
    valid on BOTH `B x B` (`p_u, p_v <= tau`) AND `A x A` (`p_u, p_v > tau`), while `A x B` absorbs `E_AA` because `1/q_u > beta`.
  - Optimizing `tau = sqrt(k)/(sqrt(k) + 1)` yields `S_k(G) <= e(G) + k(k+1)/2 + k^(3/2)`, i.e. **`gap_k(G) >= -k^(3/2)` for all `G` and `k`** (`-3*sqrt(3)` or rational `-21/4` at `k = 3`, vs `-42`). This matches Brouwer's leading `k^2/2` term unconditionally!

### Section 6: Limit Functional and Compactness (Theorems 6a, 6b, 6c)
- **T1 (Edge-case & bug check):**
  - **Blow-up splitness (`N >= 2` vs `N >= 1`):** Because private pendants have degree `1`, none can lie in an induced `C_4` or `C_5`, and at most one per hub can lie in an induced `2K_2`. Thus splitness is already invariant for `N >= 1` (using `N >= 2` makes `U subset K^*` immediate in one line).
  - **Hub edges inside `U` (Theorem 6b item (ii)):** The report states "Edges inside `U` contribute at most 2 each" (meaning to `S_k`, hence at most `1` each to `S_k - e`). This holds unconditionally because `0 <= P <= I` implies `(e_u - e_v)^T P (e_u - e_v) <= ||e_u - e_v||^2 = 2`, a step worth stating explicitly.
  - **Non-splitness under twin-class trimming (Theorem 6c):** Keeping `min(|T_S|, l + 2) >= min(|T_S|, 2)` isolated vertices from each `U`-neighborhood twin class `T_S` preserves every induced `2K_2` (uses `<= 1` false twin), `C_5` (`<= 1`), and `C_4` (`<= 2`). Since `|R_i| -> infty` while non-isolated `R_i` has bounded size, at least one class hits `l + 2`, guaranteeing `|H| >= l + 2 > l`.
  - **Dropping isolated vertices (`|G_i| >= k`):** If `k >= 2` and `G_i` has `n_0 < k` non-isolated vertices, then `e(G_i) <= (k-1)(k-2)/2` forces `gap_k(G_i) >= k(k+1)/2 - (k-1)(k-2)/2 = 2k - 1 >= 3 > 2`, contradicting `gap_k(G_i) <= 2`. So stripping all isolated vertices preserves `|G_i| >= k`.
  - **Subtle omission for `U = K_t` with `t >= 2`:** For complete `U = K_t`, splitness of `C_N` depends ONLY on `supp(Delta) = {v : Delta(v) >= 1}` (since `U subset K^*` forces `Delta = 0` on `K = K^* cap H`). Replacing `Delta` by `min(Delta, 1)` preserves non-splitness and can only lower `Phi_l(H, Delta)` by Weyl monotonicity. This justifies restricting Section 8's `limits` mode to `Delta in {0,1}^H` for ALL `t >= 1`, not only `t = 1`.
  - **Subtle omission on negative eigenvalues of `L(H) - diag Delta`:** Padding `H` with `l` isolated vertices having `Delta = 0` preserves non-splitness and replaces `S_l(M)` by `S_l^+(M) = sum_{i=1}^l max(lambda_i(M), 0)`. At `l = 2`, if `lambda_2(M) <= 0` then `Phi_2^+ = Phi_1^+ + 2 >= 4 - sqrt(2) > 2 - sqrt(2)`, so negative eigenvalues never create hidden counterexamples at `l = 2`.
  - **Off-hub edge slack:** In Theorem 6c, `k(k+1)/2 - k^2 = -k(k-1)/2`, so `e(R) <= gap_k(G) + k(k-1)/2 + 2k D_k` (tighter than `+ k^2 + 2k D_k`).
- **T2 (False-bedrock break on effective rates):**
  - Theorem 6b proves only qualitative `- o(1)` via `q_u -> 0`, and Section 9 says "no effective rate established here."
  - Keeping the exact `1 - q_u` factor in Cauchy-Schwarz (`2 sqrt(d q(1-q)) - d q`) and maximizing over `q in [0, 1]` yields the **Quantitative Hub-Peeling Lemma** (`PINGPONG_R1_NEON.md`, Theorem C2): for EVERY finite graph `G` and hub set `U`, `gap_k(G) >= Phi_l(R, Delta) + t(t-1)/2 - e(U) - sum_{u in U} (y(d_u, C_u) - 1)`, with `(y - 1)(y + d_u - C_u + 1) = C_u - 1` and `C_u = t + Lambda`. Effective `O(1/d_u)` rates fall straight out of Section 6's own proof!

### Section 7: Limit Configurations with `l <= 1`
- **T1 (Edge-case & bug check):**
  - Proof for `l = 0` and `l = 1` (incomplete `U`, non-split `H`, cyclic/disconnected `H`, stars `K_(1,s)` for `s >= 2` and `s = 1`, double stars `DS_(a,b)`, Perron-Frobenius strict drop on bipartite connected `H`, equality characterization at `P_3`) is 100% sound.
  - Minor prose nit: for double stars with `b = 1, a >= 3`, the report writes `0.41 * 3.18 > 1` (floating decimals). Exact zero-float replacement: `(sqrt(2) - 1)(2 + sqrt(2) - 1/4) = (3*sqrt(2) + 1)/4 > 5/4 > 1`.
- **T2/T3 (Push to `l = 2`):**
  - Section 7 stops at `l = 1`. Why did `l = 2` look hard? Because `Phi_2(H, Delta)` on split graphs `H` was not separated from non-split `H`.
  - Swapping to the minimum covering clique `K` (`r = |K|`) + Grone-Merris `S_2(L(H)) <= 2n - n_1(H)` gives `gap_2(H) >= (r-2)(r-3)/2 + sum_{w in I, d_w >= 3} (d_w - 2)`, eliminating ALL `r >= 4` and `(r = 3, exists d_w >= 3)` in 3 lines! Exact quotient factorizations + our Quantitative Hub-Peeling Lemma then prove `Phi_2(H, Delta) > 2 - sqrt(2)` for ALL split graphs `H` (`PINGPONG_R1_NEON.md`, Theorem A).

### Section 8: Exact Finite Certificate (`work/bfs_k3_exact.cpp`, `work/gen.hpp`)
- **T1 (Overflow, algorithm, and boundary audit):**
  - **64-bit Faddeev-LeVerrier (`charpoly`):** On `N <= 10`, eigenvalues of `L(H) - diag Delta` lie in `[-1, 10]`, so `|k * c_(n-k)| <= k * C(10, k) * 10^k <= 10^11 << 2^63` (over 7 orders of magnitude of headroom), and `M_k` norm `<= 10^9 * 2^10 ~ 10^12 << 2^63`. Computing mod `2^64` in `u64` and casting `v = (i64)tr` is 100% exact.
  - **128-bit Descartes shift (`above`):** After `i` Ruffini-Horner passes, `|b_j^(i)| <= C(n, j) 2^(n-j) 2560^(n-j) <= 5121^10 < 2^124 < 2^127`. Zero signed 128-bit overflow.
  - **Exact roots at `a / 256`:** Skipping zero entries of `b` evaluates the sign variations of `R(y)` where `P(y + a) = y^m R(y)`, counting roots STRICTLY greater than `a/256` exactly. Binary search invariant `above(P, n, lo) >= i` and `above(P, n, h) <= i - 1` holds on `[-257, 256*N]` since all eigenvalues lie in `[-1, N]`.
  - **Completeness (`gen.hpp`):** `pack(h)` encodes the actual permuted adjacency matrix, so distinct packed forms imply non-isomorphic graphs; matching OEIS A000088 counts (`2, 4, 11, 34, 156, 1044, 12346, 274668, 12005168`) rigorously certifies 100% completeness and zero duplicates. `is_split` (Hammer-Simeone) is independently cross-checked against brute-force clique cover enumeration in `limits` mode.
  - **Scope gap noted honestly:** `limits` mode tests only complete `U = K_t`. At `l = 2` (any `t >= 1`), incomplete `U` is covered analytically by `Phi(C) >= gap_2(H) + 1 >= 1 > 2 - sqrt(2)` via Haemers-Mohammadian-Tayfeh-Rezaie (2010).

### Section 9: Open Wall (T4 True Bedrock vs False Bedrock)
- **False bedrock (BROKEN in this round):**
  1. `c_3 >= -42` (replaced by `-3*sqrt(3)` / rational `-21/4`, universal `gap_k >= -k^(3/2)`).
  2. "No effective hub rate" (replaced by explicit `O(1/d_u)` Quantitative Hub-Peeling Lemma).
  3. "Item 2 (`Phi_2(H, Delta) >= 2 - sqrt(2)` for 1-hub limits) open" (PROVED unconditionally for ALL split graphs `H`, reducing all `l = 2` limits to `min(2 - sqrt(2), c_2)`).
  4. "Only cographs known for all `k`" (expanded to all regular graphs, all trees for `k != 2`, modular/bridge-splitting closure).
- **TRUE BEDROCK (genuine remaining open boundary):**
  1. **Unconditional `c_3 > 0` strictly implies Brouwer's `k = 3` conjecture (`gap_3(G) >= 0`) for all non-split graphs.** (True structural obstruction: split graphs satisfy Brouwer, so `c_3 >= 0` is equivalent to Brouwer at `k = 3`.)
  2. **Closing `c_3 = 2 - sqrt(2)` reduces to finite graphs `gap_3(G) >= 2 - sqrt(2)` for `n >= 11`** (connected, co-connected, bridgeless, non-split, with `d_4 <= 18` under `gap_3 >= 0` or `d_4 <= 38` unconditionally), PLUS a self-contained proof of `c_2 = 2 - sqrt(2)` (which itself now has an explicit finite box via `D_2 = 11` + Hub-Peeling!).

---

## 2. Lean 4.36.0 Compatibility Audit (`BrouwerK3Sharp.lean`)

Direct verification run against both toolchains installed on this host:
- `lean BrouwerK3Sharp.lean` (`Lean v4.37.1`): exits `0`, zero output.
- `elan run leanprover/lean4:v4.36.0 lean BrouwerK3Sharp.lean` (`Lean v4.36.0`, math0 CI toolchain): **FAILS with 3 `#guard_msgs` errors**:

| Line | Theorem | Lean 4.37.1 axioms (currently in file) | Lean 4.36.0 actual axioms |
|---|---|---|---|
| 271 | `BrouwerK3.cograph_nonneg` | `[propext, Classical.choice, Quot.sound]` | `[propext, Quot.sound]` |
| 274 | `BrouwerK3.cograph_gap_ge_one` | `[propext, Classical.choice, Quot.sound]` | `[propext, Quot.sound]` |
| 277 | `BrouwerK3.integer_gap` | `[propext, Classical.choice, Quot.sound]` | `[propext, Quot.sound]` |

**Root cause:** In Lean 4.36.0, `omega` and `by_cases` on decidable `Nat` inequalities (`k < n`, `a = 0`, `e_1 = 0`) stay constructive (`[propext, Quot.sound]`), whereas Lean 4.37.1's updated `omega`/`grind` elaborator pulls `Classical.choice` into those three proofs. Every proof body, `grind` call, `Lean.Grind.CommRing` instance, and all other 19 `#guard_msgs` blocks pass identically on both Lean 4.36.0 and Lean 4.37.1.

**Clean fix for math0 CI (`leanprover/lean4:v4.36.0`):**
- Update lines 270, 273, 276 docstrings from `[propext, Classical.choice, Quot.sound]` to `[propext, Quot.sound]` when targeting Lean `v4.36.0` (verified: these three theorems are even cleaner constructively in 4.36.0, requiring no `Classical.choice` at all).
- Also consider generalizing `Profile` from `g : Nat -> Int` to an ordered ring parameter (or documenting explicitly that `Profile` is specialized to `Int`), and adding standalone Lean 4 proofs of our new zero-import algebraic identities (`SOS` pointwise identity, `Hub-Peeling` quadratic identity, `Regular` algebraic identity, and `H(a,0,c)` quartic/cubic factorizations).

---

# Round 2: Why-Peel of the Open Wall `c_3 > 0` and of the Spectral Collision

Scope: Theorem 12 (sharp hub lemma), Theorem 13 (vertex-deletion descent), Lemma 10.1, Corollary 10b and Remark 12d of `REPORT_BROUWER_K3.md`. Sieve labels as in Round 1: T1 edge cases and bugs, T2 representation, T3 duality and extension, T4 true bedrock.

## R2.1 Why did `c_3 > 0` stay open despite Theorems 12 and 13?

- *Why #1:* Theorem 12 gives `gap_3(G) >= Phi_2(R, Delta) - err`. The error is subtracted, so the bound is useful only when `Phi_2` exceeds `err` by a definite amount. For non-split `R` we know only `Phi_2 >= c_2`, and `c_2 > 0` is itself open.
- *Why #2:* Theorem 13 bounds `ex_k(G)/(n(n-1))`, not `ex_k(G)`. A graph with `gap_3 <= 0` forces ancestors only above a threshold that shrinks like `j(j-1)/(N(N-1))`. The descent decides each fixed `N`, but nothing in it stops `N` from growing.
- *Why #3:* So one tool works for one very large degree, the other for one fixed order. The uncovered region is large `n` with several comparable hubs, or moderate degrees.
- *Why #4 (bedrock):* Corollary 10b shows that `c_3 > 0` holds iff `gap_3(G) > 0` for every finite non-split `G`. That is strict Brouwer at `k = 3` for non-split graphs. No limit argument can avoid it.

| Claimed wall | Sieve | Finding |
|---|---|---|
| "`c_3` might be a limit value that no finite graph attains" | T2 | False bedrock. If `c_3 < 2 - sqrt(2)`, a finite graph attains it (Corollary 10b), with no assumption on `c_2`. |
| "Theorem 10 depends on an external memo" | T1 | Real defect, repaired. The proof is now inline. Two slips were found: `lambda_1 < a+c+2` needs `a >= 1` (at `a = b = 0, c = 2` it equals 4), and the support `{v, w}` at `b = 0, c = 1` gives `Phi_2 > 1`, not `= 1`. |
| "Residue of the one-hub peel at `r = 3` is a double star" | T1 | Real gap in the memo: common neighbours of `u_1, u_2` were not treated. The Schur complement shows that they only shrink the coupling, so the double-star bound survives. |
| "The descent is only finite search" | T3 | Correct as stated. It needs `k <= n-1` or zero-padding. Its runs at `N = 11..16` are floating-point evidence, not certificates. |
| "Strict Brouwer at `k = 3` for finite non-split graphs" | T4 | True bedrock for `c_3 > 0`. |

## R2.2 What the spectral collision reveals

**The false claim.** Round 2 first stated that bounded boundary (`kappa`, `Q` bounded) gives error `O(D^(-2))`.

**The counterexample.** Adjacent `u, v` share `D-2` independent neighbours, have one private pendant each, and there is a disjoint `K_(D+1)`. Then `kappa = 1`, `Q = 2`, `nu_k = D+1`, `a - nu_k = 1/(D(D+1))`. The second error term is 2 and the true loss is `(sqrt(D^2+4) - D)/2`, about `1/D`.

- **T1 (the proxy).** The proof bounded the residual `|g|^2 <= Q/(D(D+1))` and treated the boundary degree as the whole error. It is only the numerator. The denominator `a - nu_k` was silently taken to be of order `D`. Every tested family had small `R`, where that is true, so the tests could not expose the slip.
- **T2 (the barrier).** In spectral terms this is second-order perturbation theory: the shift is `|coupling|^2 / separation`. The boundary controls the coupling, and only the spectrum of `B` controls the separation. A second vertex or clique at energy near `D+1` is resonant with the star of `u`. At resonance the scale changes from `coupling^2/D` to the coupling itself, `sqrt(Q/(D(D+1)))`, which is of order `1/D`.
- **T3 (where it can occur).** Two different objects collide here. The clique makes `nu_k = D+1` and breaks the bound. The twin hub `v` carries the true loss, through the odd vector `e_u - e_v`. The clean repair for a twin hub is to peel both at once (Lemma 10.1 with `t = 2`), so that the pair is no longer perturbed one at a time.
- **T4 (what remains true).** The exact hypothesis is uniform separation, `D + 1 - nu_k >= c > 0`, together with bounded boundary. Bounded `e(G-u) = m` with `D >= m+2` supplies both.

**Observation for the next round (proof sketch, not refereed, not used in the report).** Near the threshold at `k = 3` a collision with `nu_3` is impossible for large `D`. If `gap_3(G) < 2 - sqrt(2)` then at most three vertices have degree above 38 (Section 9). Let `u` have the largest degree `D >= 39`. Deleting the other at most two such vertices from `B` and interlacing gives `nu_3 <= 76`. The separation is then automatic. What can still be large is the boundary, because the other hubs may contribute of order `D` to `kappa` and `D^2` to `Q`. That gives an error of order `1/D`, not `D^(-2)`. So in the relevant region the obstacle is the boundary of a second hub, while in the counterexample it is the separation. Neither quantity alone is a valid proxy for the error.
