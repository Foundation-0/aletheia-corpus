# Round 2 Completion: Full Connected `k = 4` Taletskii Conjecture — Counterexamples, Infinite Family, $S=0$ Test, and Repaired Bounds

Your Round 1 exploration in `explore/` (`ce.py`, `conn.py`, `b.cpp`, `cl.cpp`, etc.) ALREADY achieved a **major breakthrough**:
- `explore/ce.py` produced explicit connected graphs $G_m$ (`m=1,2,3`, `n=62, 70, 78`, `E=121, 137, 153`, `S = 2E - 4n = -6`, degree set `{1, 4}`) satisfying
  $$D_4(G_m)^4 \cdot 2^{-S} > i(G_m)^4 \quad\Longleftrightarrow\quad \Phi(G_m) > 1$$
  (specifically `m=1`: $n=62, E=121, S=-6$, $D_4 = 23{,}106{,}244{,}864$, $i = 65{,}312{,}478{,}016$, $\Phi(G_{62}) \approx 1.00128199 > 1$).

Do NOT repeat Round 1 search from scratch. Build directly on `explore/` and deliver a **complete, publication-grade, 100% exact-integer verified package** within this run (budget ~15 min max so you finish cleanly with all deliverables sealed!).

## Exact Mathematical Questions to Seal
1. **Minimal Counterexample & Infinite Exponential Family for $\Phi(G) > 1$ (with $S < 0$, degrees $\subseteq \{1, 2, 3, 4\}$):**
   - Finish minimizing the vertex count of a connected counterexample to $\Phi(G) \le 1$ with $\Delta(G) \le 4$ (check `explore/conn.py` and whether $n < 62$ exists, e.g., by replacing $K$-connectors or using fewer/smaller $Q$-gadgets or degree-2/3 vertices).
   - Construct and **prove rigorously** an **infinite family** of connected graphs $H_r$ with degree set $\{1, 4\}$ (and $S(H_r) \to -\infty$) such that $\Phi(H_r) \ge c \cdot \alpha^r \to \infty$ exponentially with explicit exact rational/algebraic lower bound on $\alpha > 1$ (using transfer matrix / exact cluster factor algebra!).
2. **CRITICAL TEST — Does $D_4(G) \le i(G)$ ITSELF fail for connected graphs of average degree $\le 4$ ($S \le 0$)?!**
   - Notice: in $G_{62}$ ($S=-6$), $\Phi(G_{62}) > 1$ means $D_4(G_{62}) > 2^{-3/2} i(G_{62})$, while $D_4(G_{62}) < i(G_{62})$ still held because $S = -6$.
   - **TEST IMMEDIATELY:** What if we take a connected graph with **$S = 0$ (or $S \le 0$)** by bridging our $\{1,4\}$ negative-$S$ excess cluster (`ucluster`) with high-degree excess gadgets (e.g., $K_6$ minus an edge, $K_7$, $K_n$, or $V_{\ge 5}$ hubs)?
     - First compute exact $D_4(K_n)$, $i(K_n)$, $S(K_n)$, and $\Phi(K_n)$ for $n = 1, \dots, 12$!
     - Explicitly test whether ANY connected graph $G$ with $S = 2|E| - 4|V| \le 0$ (average degree $\le 4$) satisfies **$D_4(G) > i(G)$**!!
     - Also explicitly check **Taletskii's exact graph-parameter inequality** (for connected graphs $G$ with $\delta(G) \ge 4$, vs average degree $\le 4$, vs general graphs): clarify **exactly** which conjecture(s) are refuted and which remain open or proved!
3. **Degrees $\ge 7$ Exact Analysis:**
   - Classify $\Phi(K_n)$ for all $n \ge 1$ (exact closed form for $D_4(K_n)$ and $i(K_n)$, prove exact range of $n$ where $\Phi(K_n) > 1$ vs $\Phi(K_n) \le 1$!).
   - Determine whether $V_{\ge 7}$ introduces additional local obstructions beyond $K_6$ (e.g., $K_7, K_8$, stars, or cliques attached to $\{4,5,6\}$ graphs).
4. **Honest Law-2b Steelman / Sharp Repaired Potential (if $\Phi \le 1$ fails on $V_{\le 3}$):**
   - Explain **WHY** (`SOP-27` bedrock!) $\Phi(G) \le 1$ fails on $\{1,4\}$ graphs (exact structural mechanism: why the leaf+gadget cluster's exact ratio $D_4/i$ beats $2^{-3/4}$ per negative surplus!).
   - Give the sharpest honest upper bound OR repaired hypothesis (e.g., $\delta(G) \ge 4$ with no $K_6$ vs adjusted negative-surplus slope $\beta_- < \frac{\ln 2}{4}$).

## Mandatory Deliverables (in THIS working directory)
1. **`PROOF_FULL_K4_TALETSKII.md`**: Complete, self-contained mathematical paper (zero `/home/` paths, zero internal IDs, exact definitions, explicit adjacency lists / constructions for every counterexample, full proof of the infinite $\Phi \to \infty$ family, exact $K_n$ classification, $S \le 0$ $D_4 > i$ verdict, and structural explanation).
2. **`verify_taletskii_k4_full.py`**: Independent, zero-shared-code exact-integer / `fractions.Fraction` verifier (ZERO floating-point arithmetic in any check, ZERO bare `assert`s — use explicit `if ...: raise AssertionError(...)`). Must independently verify:
   - Connectivity, simplicity, degree sequence, exact $n, E, S$, exact $D_4(G)$ and $i(G)$ (using an independent exact DP/branch-and-bound + independent brute-force cross-check on small gadgets), and exact integer inequality $D_4^4 \cdot 2^{-S} > i^4$ (and $D_4 > i$ if found!) for every claimed counterexample.
   - Exact transfer-matrix / algebraic inequality verifying the infinite $\Phi \to \infty$ family!
   - Exact $K_n$ table ($n = 1..12$) and negative controls (verify $\Phi(G) \le 1$ on $K_5$, $K_{4,4}$, $C_5$, 4-regular graphs, etc.).
   - Run `3x R4` parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm exit 0, zero stderr, non-empty output, identical stdout SHA-256 across all 3 runs!
3. **`SHA256SUMS`**: Generated over `PROOF_FULL_K4_TALETSKII.md`, `verify_taletskii_k4_full.py`, and `FINDINGS.md` (`sha256sum -c SHA256SUMS` 100% OK).
4. **`FINDINGS.md`** (`<=30` lines): Ultra-crisp executive summary with exact smallest counterexample $(n, E, S, D_4, i)$, $S \le 0$ $D_4 > i$ verdict, $K_n$ verdict, infinite family growth factor, `3x R4` stdout SHA-256, and honest Law-4 novelty/scope tag.
