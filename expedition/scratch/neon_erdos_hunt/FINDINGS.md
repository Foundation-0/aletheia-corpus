# FINDINGS — `erdos-weave-hunt` (`LPI-133`)

- **Chosen Target:** Erdős Problem **`#600`** (`e(n,r) = F_r(n) + 1`, edge-triangle booksize thresholds for $r \ge 2$).
- **Live-Open & Forum Receipt:** `erdosproblems.com/600` & `/forum/thread/600` HTTP 200 at `2026-12-18T16:23:17Z` (`Open`, `0` proof claims, `0` proof expositions, `0` open FC PRs across 487 swept IDs, `0` `atlas-lean` PRs across 23,447 swept PRs, `1` forum comment by `TheAbandonedThinker` on 11 Jun 2026; web search confirms only $n \le 10$ & boundary $r=n-2,n-3$ known).
- **Verdict:** **`NEW_THEOREM` + `OBSTRUCTION`** (unconditional super-near-quadratic `limsup` separation for $r=2$, unbounded `limsup` for all $r \ge 2$, Q2 relative-gap rate obstruction, non-regular same-$n$ closure, and infinite regular obstruction refuting single-edge addition; full $\lim = \infty$ remains open at diagnosed `SOP-25` dyadic density-peak / locally-linear regularity wall).
- **Cross-Corpus Operators Used:** `gfq-codes` symplectic polar space $W(3,2) \cong GQ(2,2) = \operatorname{srg}(15,6,1,3)$ + Kronecker codegree factorization $(A^{\otimes k}\otimes J_t)^2 = t((A^2)^{\otimes k}\otimes J_t)$; `math0` non-adjacent twin-clone, weighted blowup, safe vertex-deletion, and pure-$\mathbb{N}$ extremal density telescoping operators.

## Top-5 Live-Open Shortlist (Anti-Duplicate Filtered to 66 Virgin Targets)
| # | Problem | Status / PRs / Claims | Operator & Outcome |
|---:|---|---|---|
| 1 | **`#600`** | Open / 0 FC, 0 Atlas / 0 claims | **Executed:** Twin-clone + blowup + $W(3,2)$ → 5 Lean-verified theorems (`NEW_THEOREM`+`OBSTRUCTION`). |
| 2 | `#719` | Open / 0 FC, 0 Atlas / 1 partial ($n\le 9$) | Erdős–Sauer $K_r^r/K_{r+1}^r$; tight at $K_6^3$, hits hypergraph Turán wall for $n \ge 10$. |
| 3 | `#993` | Falsifiable / 1 partial FC / 0 claims | Tree independence unimodality; `SOP-25` variance barrier $\sigma_{\mathrm{out}}^2 \ge (1-p_U)(\Delta\mu)^2$. |
| 4 | `#660` | Open / 0 FC, 0 Atlas / 0 claims | 3D polyhedron distinct distances; Andrews $O(L^{3/2})$ integer-hull wall. |
| 5 | `#1181` | Open / 0 FC, 0 Atlas / 0 claims | $q(n,\log n) < (1-c)(\log n)^2$; smooth consecutive integers wall. |

## Verbatim Proved Theorem Suite (`e(n,r) = F_r(n) + 1`, Lean 4 `Erdos600.lean`)
1. **Twin-Clone Inequality (`twinClone_F_bound`):** $\forall r \ge 2, m \ge 1,\; (m+2)F_r(m) \le m F_{r+1}(m+1)$.
2. **Blowup Inequalities (`k_blowup_F_bound`, `two_blowup_F_bound`):** $\forall k,m \ge 1,\; k^2 F_2(m) \le F_{k+1}(mk)$ (in particular $4 F_2(m) \le F_3(2m)$), and weighted partial 2-blowup $m(m-1)F_3(n) \ge (n(n-1)-2(n-m))F_2(m)$ (beats $GQ(2,2)$ at $n=15$: $51>45$, and $GQ(2,4)$ at $n=27$: $147>135$).
3. **Unconditional `limsup`, Super-Near-Quadratic Gap & Q2 Rate (`limsup_unbounded_general`, `dyadic_sup_ge_3F2`, `super_near_quadratic_r2`):** Under Ruzsa–Szemerédi ($n^{2-c/\sqrt{\log n}} \le F_2(n) \le F_r(n) = o(n^2)$): (a) $\forall r \ge 2,\; \limsup_{n\to\infty}(e(n,r+1)-e(n,r))/n^{1-\varepsilon} = \infty$ and $\sum_{n\ge 3}(e(n,r+1)-e(n,r))/(e(n,r)-1) = \infty$; (b) $\forall n_0 \ge 1,\; \sup_{j\ge 1}(e(2^j n_0,3)-e(2^j n_0,2)) \ge 3 F_2(n_0)$ and $\sum_{j\ge 1}(e(2^j n_0,3)-e(2^j n_0,2))/(e(2^j n_0,2)-1) = \infty$ (ruling out $O(1/(\log n)^{1+\varepsilon})$ Q2 convergence); (c) $\forall q \ge 2, C, N_0,\; \exists n > N_0,\; (e(n,3)-e(n,2))^q > C^q n^{2q-1}$ (i.e. $\limsup (e(n,3)-e(n,2))/n^{2-\varepsilon} = \infty$).
4. **Safe Deletion & Non-Regular Closure (`safeDelete_admissible`, `nonregular_gap_bound`):** For every extremal $F_r$-admissible $G$ on $n+1$ vertices, $2(e(n+1,r+1)-e(n+1,r)) \ge 2\Delta(G) - (r+1)\delta(G) - 2r$, plus $(n+1)F_2(n) \ge (n-2)F_2(n+1)$.
5. **Infinite Single-Edge Obstruction (`B_rk_obstruction`):** $\forall r \ge 2, k \ge 1$, $B_{r,k}=(W(3,2)^{\times k})^{(r-1)}$ on $15^k(r-1)$ vertices is $((r-1)6^k)$-regular, diameter $\le 2$, $F_r$-admissible ($b(e)=r-1$), with EVERY non-edge codegree $\ge 3(r-1) \ge r+1$ (adding any single edge breaks $F_{r+1}$, refuting `/forum/thread/600` single-edge route).

## Verification Receipt & SHA-256 Checksums
- **Python Oracles (`3x` R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 floats, `PYCACHE=0`):** both `oracle_erdos600_primary.py` (bitmasks + 5 neg controls) & `oracle_erdos600_independent.py` ($A^2$ matrices + $W(3,2)$ + 3 neg controls) passed RC=0.
- **Lean 4.37.1 (`0 sorry`, `0 admit`, `0 native_decide`, `0` warnings):** `lake build` RC=0; all 10 main theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`; `$HOME/.local/bin/leanchecker --fresh Erdos600` **RC=0** (49s).
- **SHA-256:** `REPORT.md` `077462b614c94ce2430994095552397067667ef78d26eb3fc7dfeb2797a367ec` | `Erdos600.lean` `28e9df30e8ebe301e6f04683ea19c36d41501b02fcad127d4bada9f58e979733` | `oracle_erdos600_primary.py` `969dea699315a276c0e0d4ba1a25176bead0f29b1d493bd6d65b891452deb12e` | `oracle_erdos600_independent.py` `91b6f64d7bba1d182626e11d60f0b233c3cf7c50ca920a321ee71d6088e8c620`.
