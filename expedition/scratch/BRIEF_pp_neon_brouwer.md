# Ping-Pong Combo 2 (Round 1: Gemini Neon XHigh -> Pure Opus 5.6) + Mandatory SOP-27 Why-Peel

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3`

## Context
A peer solver completed Round 2 in this directory (`REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, `verify_brouwer_k3.py`, `work/cert_k3_exact.txt`), proving for general $k$:
- $c_k \le 2 - \sqrt{2}$ for all $k \ge 2$, $c_1 = 1$, $c_{k+1} \le c_k$;
- $\operatorname{gap}_k(G) \ge 1$ for every non-split cograph ($0 \le k \le n$, sharp for $1 \le k \le n-2$);
- Compactness theorem: $c_k$ is attained by a finite graph or a hub-limit configuration $\Phi_\ell(H, \Delta)$;
- All $\ell \le 1$ limit configurations have value $\ge 2 - \sqrt{2}$ (equality only at $P_3$);
- Exact zero-float certification for all non-split graphs $n \le 10$ (all $1 \le k \le n$) and clique-hub limit configs $|H| \le 10$ ($1 \le \ell \le |H|$).
- Open wall: $c_3 = 2 - \sqrt{2}$ (or even $c_3 > 0$, vs proved elementary $c_k \ge -7k(k+1)/2$).

## Your 2 Tasks (Write Directly to Working Directory)
1. **Mandatory `SOP-25 x SOP-27` Why-Peel + T1-T4 False-Bedrock Sieve (`SOP27_WHY_PEEL_BROUWER_K3.md`):**
   - Read `REPORT_BROUWER_K3.md` and `BrouwerK3Sharp.lean` in full; audit EVERY proved theorem (especially the cograph `gap_k >= 1` proof, the compactness/limit-functional proof, the `l <= 1` theorem, and the Section 9 obstruction) under T1 (prototype/bug/edge-case split), T2 (basis/representation swap), T3 (dual/quotient/complement flip), T4 (explicit true-bedrock certificate vs open boundary).
   - Check if ANY Lean 4.36 compatibility issue exists in `BrouwerK3Sharp.lean` (so we can fix it cleanly for math0 CI).
2. **Ping-Pong Combo 2 R1 Breakthrough Memo (`PINGPONG_R1_NEON.md`, `<=180L`, zero em/en dashes, zero model/vendor names):**
   - Attack the `k = 3` and general-$k$ open wall with concrete algebraic/spectral moves for the peer's next round:
     (a) **Crack $\ell = 2$ limit configurations ($\ge 2 - \sqrt{2}$):** Can you push Section 7 from $\ell \le 1$ to $\ell = 2$ (using the $k = 2$ non-split gap / perturbed Laplacian $L(H) - \operatorname{diag} \Delta$ reduction) or identify the exact minimal obstruction?
     (b) **Expand infinite non-split families with $\operatorname{gap}_k(G) \ge 2 - \sqrt{2}$ (or $\ge 1$):** Beyond cographs, what about $P_5$-free, unicyclic, bicyclic, regular, bipartite, threshold+1-edge, or complement-split graphs for ALL $k$?
     (c) **Sharpen the universal bound $S_k(G) \le e(G) + 4k(k+1)$** or isolate the exact finite-plus-limit reduction needed to prove $c_3 = 2 - \sqrt{2}$ (either unconditionally or conditionally on Brouwer's $k = 3$ inequality $\operatorname{gap}_3 \ge 0$!).
   - Back any exact new bound with a quick zero-float Python `int`/`Fraction` check (`work/pp_neon_check.py`).

## Completion Protocol (Strict)
Write `SOP27_WHY_PEEL_BROUWER_K3.md` and `PINGPONG_R1_NEON.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3`, then post a `<=8L` `[done]` message mentioning `@coordinator` with file paths, SHA-256 prefixes, and key verdict, and call `swarm_wait` in the same turn.
