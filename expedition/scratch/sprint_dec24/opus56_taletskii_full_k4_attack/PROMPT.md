# Frontier Pure Mathematics Strike: Full Connected `k = 4` Taletskii Conjecture — Degrees $\le 3$ and $\ge 7$

## Exact Statement & Prior Sealed Result
For a finite simple graph $G = (V, E)$, let $i(G)$ be the number of independent sets of $G$, and let $D_4(G)$ be the number of $4$-dominating sets of $G$ (equivalently, sets $A \subseteq V$ — complements of $4$-dominating sets — such that every $v \in A$ satisfies $d_A(v) \le d_G(v) - 4$). Notice that every vertex $v$ with $d_G(v) \le 3$ is **forbidden** from $A$ ($v \notin A$ always).

Define the Taletskii ratio potential
$$\Phi(G) = \frac{4^{|V|} D_4(G)^2}{2^{|E|} i(G)^2}, \qquad \Phi(G)^2 = \frac{D_4(G)^4}{2^S i(G)^4}, \qquad S = 2|E| - 4|V| = \sum_{v \in V} (d_G(v) - 4).$$
Notice:
- Whenever $G$ has average degree $\le 4$, we have $S \le 0$, so $D_4(G) \le i(G)$ follows from $\Phi(G) \le 1$ (indeed, $\Phi(G) \le 1 \iff D_4(G)^4 \le 2^S i(G)^4 \le i(G)^4$!).
- Wait — **ALSO distinguish the two distinct questions clearly!**
  1. **Stronger universal potential inequality ($\Phi(G) \le 1$):** Does EVERY finite simple connected graph $G \not\cong K_6$ satisfy $\Phi(G) \le 1$ (i.e. $D_4(G)^4 \le 2^{2|E|-4|V|} i(G)^4$), OR are there other connected exceptions (e.g., among $K_n$ for $n \ge 6$, or graphs mixing degrees $\le 3$ and $\ge 5$)?
  2. **Connected `k = 4` Taletskii inequality (`D_4(G) <= i(G)` at average degree $\le 4$ — or general Taletskii conjecture `D_k(G) <= 2^{|V|/k} ...`? Check BOTH exact formulations!):** Specifically, for connected graphs $G$ of average degree $\le 4$ (so $S \le 0$):
     - Does $\Phi(G) \le 1$ hold for ALL connected graphs with average degree $\le 4$?
     - Does $D_4(G) \le i(G)$ hold for ALL connected graphs with average degree $\le 4$?
     - What happens when $d_G(v) \ge 7$ (e.g. $K_7$, $K_8$, or high-degree hubs attached to low-degree trees/subgraphs)?

### What Is Already Sealed (`../opus56_taletskii_v5v6_seam/PROOF_V5V6_CLOSURE.md` & `prior_45_seal/PROOF.md`)
We have a 100% exact-rational (`fractions.Fraction` / integer, `9,397,504` nonnegative Bernstein coefficients, ZERO floats) proof that:
- Every finite simple graph with ALL degrees in $\{4, 5, 6\}$, no $K_6$ component, and $S = n_5 + 2 n_6 > 0$ satisfies $\log(D_4/i) \le B\, S$ with $B < 17319194/10^8 < (\ln 2)/4$, hence $\Phi(G) < 1$ (and if $S = 0$, 4-regular, $D_4 = i$, $\Phi = 1$).
- **Exact open gap diagnosed in Section 7–8 of `PROOF_V5V6_CLOSURE.md`:**
  1. **Degrees $\le 3$ ($V_{\le 3}$):** Every $u \in V_{\le 3}$ has $u \notin A$ always, so $Z(0) = i(G - V_{\le 3})$ rather than $i(G)$! Thus
     $$\log\frac{D_4(G)}{i(G)} = \underbrace{\log\frac{D_4(G)}{i(G - V_{\le 3})}}_{\text{integral over } V_{\ge 4}} \;+\; \underbrace{\log\frac{i(G - V_{\le 3})}{i(G)}}_{\text{STRICTLY NEGATIVE DEFICIT from } V_{\le 3}!}$$
     Here each $u \in V_{\le 3}$ has negative surplus $d_G(u) - 4 \in \{-4, -3, -2, -1\}$, demanding a negative deficit of $\frac{\ln 2}{4}(d_G(u) - 4)$, possibly aided by an edge potential / transfer between $V_{\le 3}$ and $V_{\ge 4}$!
     Wait: **CRITICAL CHECK!** In $G - V_{\le 3}$, a vertex $v \in V_{\ge 4}$ has induced degree $d_{G - V_{\le 3}}(v) < d_G(v)$, yet its $A$-cap in $G$ is STILL $d_G(v) - 4$ (strictly LARGER relative to its induced degree in $G - V_{\le 3}$!). So a degree-5 vertex adjacent to two degree-1 leaves has $d_A(v) \le 1$ while having only 3 neighbors in $V_{\ge 4}$! Analyze this **EXACTLY**!
  2. **Degrees $\ge 7$ ($V_{\ge 7}$):** Check first on $K_7, K_8, \dots$ and stars/cliques/mixed graphs whether $\Phi(G) \le 1$ even holds for $K_7$ (compute $D_4(K_n)$, $i(K_n)$, $\Phi(K_n)$ for $n = 5, 6, 7, 8, 9, 10$ IMMEDIATELY!) and for connected graphs with $d \ge 7$!

## Mission (Laws 2, 3, 4: Discover Truth — Proof OR Counterexample OR Exact Classification!)
Work systematically in two phases:

### Phase 1 — Adversarial Exact Exploration & Counterexample Search (First ~5 min)
1. **Exact small-graph & family stress tests (C++ / Python exact `int`):**
   - Compute exact $D_4(G)$, $i(G)$, $S = 2|E| - 4|V|$, $\Phi(G)^2 = D_4^4 / (2^S i^4)$, and $D_4 / i$ on:
     - All cliques $K_n$ ($n = 1 \dots 15$), complete bipartite graphs $K_{a,b}$, stars with cliques attached, $K_6$ minus $e$ with pendant leaves/paths/cycles (bringing average degree $\le 4$!), blown-up $K_n$ with degree-1/2/3 pendants, and $K_7$/$K_8$ components with low-degree tails!
     - **CRITICAL TEST 1:** Does there exist ANY connected graph $G$ with **average degree $\le 4$** ($S \le 0$) that violates $\Phi(G) \le 1$ (i.e., $D_4^4 > 2^S i^4$)?
     - **CRITICAL TEST 2:** Does there exist ANY connected graph $G$ with **average degree $\le 4$** ($S \le 0$) that violates $D_4(G) \le i(G)$?
     - **CRITICAL TEST 3:** Does there exist ANY connected graph $G$ with $\Delta(G) \le 6$ (degrees $\{1,2,3,4,5,6\}$, no $K_6$ component) that violates $\Phi(G) \le 1$?
     - **CRITICAL TEST 4:** For $d \ge 7$, which cliques / graphs violate $\Phi(G) \le 1$ (e.g., $K_6, K_7, K_8$?), and if you attach degree-1/2/3 vertices to $K_6$ or $K_7$ until average degree $\le 4$, what happens to BOTH $\Phi(G)$ and $D_4(G)/i(G)$?!

### Phase 2 — Prove the Strongest True Theorem (Next ~12 min)
Based on Phase 1's exact truth:
- **Case A (If a counterexample to $\Phi \le 1$ or $D_4 \le i$ at avg degree $\le 4$ is found!):**
  - Find the **minimal** counterexample (and infinite family if one exists!), prove exact integer arithmetic verification (`D_4`, `i`, `S`, `Phi^2 > 1` or `D_4 > i`), diagnose WHY the prior weight-only reduction failed, and prove the exact corrected boundary theorem!
- **Case B (If $\Phi \le 1$ holds across all tests with $V_{\le 3}$ and/or $V_{\ge 7}$!):**
  - Prove an **exact mathematical theorem** extending the sealed `{4,5,6}` theorem into $V_{\le 3}$ (e.g., **ALL finite simple graphs with $\Delta(G) \le 6$ and no $K_6$ component**, OR exact **vertex-removal / edge-potential theorem for degrees $\{0,1,2,3\}$** + **exact upper bound for degrees $\ge 7$**)!
  - Check whether the exact factorization $\log(D_4/i) = \log(D_4(G)/i(G - V_{\le 3})) + \log(i(G - V_{\le 3})/i(G))$ plus edge-potentials from $V_{\le 3}$ to $V_{\ge 4}$ closes **ALL** graphs with $\Delta \le 6$ (no $K_6$ component) — or closes ALL connected graphs of average degree $\le 4$!
  - Be 100% rigorous about how vertices $v \in V_{\ge 4}$ with neighbors in $V_{\le 3}$ behave (their $d_G(v)$ stays $\ge 4$, while their neighbors in $V_{\le 3}$ are forced OUT of $A$, which ONLY HELPS or HURTS $F_v$? Check carefully: forcing a neighbor $u$ OUT of $A$ means $u$ can NEVER contribute an $A$-edge to $v$, so $d_A(v)$ only sees $V_{\ge 4}$ neighbors, which REDUCES $d_A(v)$ AND can NEVER force $v$ out of $A$ — wait: forcing $u \notin A$ makes it EASIER for $v$ to enter $A$ at $\mu=0$ too, wait — at $\mu=0$ in $G-V_{\le 3}$ vs $G$, $v$'s $A$-cap is $d_G(v) - 4$ while its $G-V_{\le 3}$ degree is smaller, so $v$ could form MORE edges in $A$? Check BOTH directions with zero handwaving!).

## Deliverables & Verification
1. **`verify_taletskii_full_k4.py`:** Pure Python stdlib (`int`, `fractions.Fraction`, ZERO floats, ZERO bare `assert`s) exact verifier checking:
   - All exact small-graph & family witnesses (cliques, pendants, bridges, counterexamples if any),
   - Every finite certificate / inequality of your proved theorem,
   - At least 10 adversarial negative / fault-injection controls,
   - Verified byte-identical across **`3x R4`** (`python3 -I -B`, `-I -O -B`, `-I -B -W error`).
2. **`TALETSKII_FULL_K4_THEOREM.md`:** Complete mathematical proof (or minimal counterexample + sharpened true theorem), exact scope table (`PROVED` vs `OPEN` vs `FALSIFIED`), and `SOP-27` Why-Peel.
3. **`FINDINGS.md`** (`<= 30` lines: verbatim headline theorem/counterexample, exact integers/Fractions, honest scope, `3x R4` stdout SHA-256, file list).
4. `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`, `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).

Do NOT run `lake build`. Keep all paths relative (zero `/home/` paths in deliverables).
