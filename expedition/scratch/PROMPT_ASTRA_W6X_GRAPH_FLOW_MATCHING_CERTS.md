# Brand-New Public Repository Task: `Foundation-0/graph-flow-matching-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6x-graph-flow-matching-certs`
(target GitHub repo: `Foundation-0/graph-flow-matching-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Network Flows, Matchings, Exact Combinatorial Duality & Obstruction Witnesses (Max-Flow/Min-Cut, Hall, König–Egerváry, Tutte–Berge, Menger & Gomory–Hu Trees)**:

1. **Exact-$\mathbb{Q}$ Max-Flow / Min-Cut & Circulation Duality Certificates:**
   - Certify exact flow conservation at all internal vertices, capacity feasibility ($0 \le f(e) \le c(e)$), and zero duality gap $|f| = c(S, T)$ via explicit $(S, T)$-cut partitions across dense, layered, diamond, and irrational-trap (Ford–Fulkerson non-terminating rational-proxy / bad-augmenting-path exponential blowup) networks.
   - Certify **Hoffman's Circulation Theorem** (feasible flow with lower & upper bounds $\ell(e) \le f(e) \le u(e)$) paired with an explicit cut obstruction witnessing $\ell(T, S) > u(S, T)$ when infeasible.
2. **Exact Combinatorial Matching & Connectivity Duality Certificates (Hall, König, Tutte–Berge, Menger):**
   - **Hall's Marriage Theorem:** Certify both exact perfect matchings and explicit Hall obstruction sets $S \subseteq L$ with $|N(S)| < |S|$.
   - **König–Egerváry Theorem:** Certify exact equality $\nu(G) = \tau(G)$ (maximum matching size equals minimum vertex cover size) on bipartite graphs via explicit matching + cover pairs.
   - **Tutte–Berge Formula (Non-Bipartite General Graphs):** Certify exact maximum matching size $\nu(G) = \frac{1}{2}\left(|V| + |U| - \operatorname{odd}(G - U)\right)$ via explicit matching + Tutte barrier set $U$ with verified odd connected components (including Petersen graph, hypohamiltonian, and odd-blossom graphs).
   - **Menger's Theorem & Gomory–Hu All-Pairs Cut Tree:** Certify exact edge-disjoint and internally vertex-disjoint $s$-$t$ path families matching minimal separating sets, plus exact Gomory–Hu tree cut-equivalence for all $\binom{n}{2}$ pairs.
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) fractional bipartite/non-bipartite LP relaxation integrality gap (odd-cycle fractional matching $1/2$ weight giving $3/2 > 1$ integral optimum!), (b) `binary32`/`binary64` capacity-scale loss ($10^{16} + 1 - 10^{16} = 0$) causing false min-cut saturation or flow conservation violation, (c) forged Tutte barrier $U$ with even-component miscount, and (d) forged vertex cover missing a single edge.
4. **Bit-Exact C11/SIMD Network Residual-Capacity, Cut-Value & Augmenting-Reachability Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` network-flow feasibility/cut-capacity evaluator and bitset BFS/push-relabel residual-graph reachability verifier.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied graph sizes and densities, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, max-flow/Hall/Konig/Tutte-Berge/Gomory-Hu/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6X_GRAPH_FLOW_MATCHING_CERTS_DEC11.md`
