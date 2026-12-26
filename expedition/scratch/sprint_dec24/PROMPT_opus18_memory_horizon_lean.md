# Pure-Math Lean 4 Formalization: Contracting Integer Workspaces, Protected Memory & Sticking Floors (`ContractingMemory`)

## Scope & Strict Hygiene (`--scope pure-lean`)
- 100% pure discrete mathematics, finite automata, de Bruijn combinatorics, finite group actions, integer rounding/contraction dynamics, and lattice geometry. ZERO domain/ML/systems vocabulary anywhere in Lean files, comments, oracle, or receipt.
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU calls.
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_contracting_memory_lean/`.
- Reuse the exact pinned Lean 4.36.0 + Mathlib toolchain and manifest from `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_pcs_wy_hopf_llg_lean/{lean-toolchain,lake-manifest.json}` (and reuse its local `.lake/packages` cache cleanly so you do NOT re-download or rebuild Mathlib from scratch!).
- `-DwarningAsError=true` on ALL study modules; ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s; `#print axioms` MUST be a subset of `{propext, Classical.choice, Quot.sound}` ONLY.

## Exact Mathematical Specification (Formalize ALL Core Modules + Mandatory Controls)
Read `$HOME/Projects/expedition/scratch/sprint_dec24/peer_pingpong/LEAN_SPEC_MEMORY_HORIZON.md` verbatim as your primary theorem specification. Implement a clean, modular Lean 4 library `ContractingMemory` with umbrella `ContractingMemory.lean` and `VerifyAxioms.lean`:

1. **`ContractingMemory/TaskQuotient.lean` & `ContractingMemory/GridMemory.lean` (Autonomous Core):**
   - Reachable minimal deterministic transducer `Q` over finite alphabet `Sigma` with transition `T_a : Q -> Q`; equivalence chain `E_0 := (=)`, `s E_{j+1} t <-> forall a, T_a s E_j T_a t`, monotonicity and stabilization in `<= |Q| - 1` steps.
   - Realization `(C, W, g, f, R, pi)` on finite core `C` (`K = |C|`), integer box `W = {0, ..., L}^m` (`L >= 1`), shared-core contraction `||f_{a,c}(w) - f_{a,c}(v)||_infty <= q ||w - v||_infty` (`0 < q < 1`), integer contraction sequence `d_0 := L`, `d_{j+1} := floor(q * d_j)`, integer horizon `H := min {j | d_j = 0}`.
   - Prove integer-distance induction (`||w_j - w_j'||_infty <= d_j`) and the **Autonomous Minimum Theorem** (`g_a(c)` independent of `w`): `K_min^aut = |Q / E_H|`, sharp with an explicit attainment construction realizing `|Q|` reachable states via nested scale-`d_{H-1-j}` indices.
   - Negative controls: full-box contraction collapses to `H = 1`; non-minimal output partition witness.

2. **`ContractingMemory/FeedbackWindow.lean` & `ContractingMemory/DelayParity.lean` (Non-Autonomous Feedback & Delay+Parity Walls):**
   - **Trajectory Root Bound:** For all words `u` of length `j <= H`, `|T_u(Q)| <= K^(j+1) * (d_j + 1)^m`; at `j = H`, `max_{|u|=H} |T_u(Q)| <= K^(H+1)`, and `K = 1 <-> |Q / E_H| = 1`.
   - **Overlapping-Window Characterization:** `K` is feasible at unrestricted finite width iff a closed subset of length-`<= (H+1)` `(c, a)`-windows admits a `T_a`-consistent `Q`-labeling.
   - **Delay+Parity Exact Walls (`n >= 1`):** `k_min = ceil((1 + max(0, n - H)) / (H + 1))`, `n_max(k, H) = k * (H + 1) + H - 1`. Explicit `A8` (`L = 254, q = 1/2, H = 8`) exact witnesses for delays `n = 12, 16, 25` (1, 1, 2 protected bits) and ternary decoder at `n = 17`; exact impossibility theorems rejecting `K = 2` at `n = 17` (`1024 > 512`) and `K = 4` at `n = 26` (`524288 > 262144`).

3. **`ContractingMemory/IdleCycles.lean` & `ContractingMemory/GroupCodes.lean` (De Bruijn Idle Capacity & Regular Group Actions):**
   - Under an identity letter `id` (`T_id = id_Q`), distinct states induce vertex-disjoint directed cycles in the order-`(H+1)` de Bruijn graph, proving `|Q| <= N_K(H+1) = (1/(H+1)) * sum_{j=0}^H K^{gcd(H+1, j)}` (sharp via reset + rotation).
   - **Explicit `K = 2, H = 8` Cut Certificate (`N_2(9) = 60 < 512`):** Formalize the 60-word decycling set and decreasing-rank elimination certificate on its complement (NO `native_decide`! Use kernel-checked `decide`/structural proof!), proving `|Q| <= 60 < 512` for binary idle automata at `H = 8`.
   - **Group Separations:** At `H = 1`, Hall-matching criterion; regular `S_3` (all 6 letters) requires `K = 4` vs `K = 3` for `Z_6` and 3-letter `S_3`; at `H = 8`, explicit binary codes for `S_3`, `D_4`, `Z_16` and exact `K = 3` for `D_32` (`|D_32| = 64 > 60`), plus explicit impossibility proofs rejecting binary `D_32` at `H = 8` and 3-symbol all-letter `S_3` at `H = 1`.

4. **`ContractingMemory/RoundingFloor.lean` & `ContractingMemory/PairHorizon.lean` (Implemented Discrete Contraction & Pair-Graph Forgetting):**
   - For unforced `x' = R(q * x)` with `0 < q < 1`, `A = 1 / (2 * (1 - q))`, `R = floor(A)`, `E = R - 1_{A = R and R odd}`, `N = ceil(A) - 1`, `J = ceil(1 / (1 - q)) - 1`: prove the exact fixed-point sets in `Z` for all five rounding rules: `[-R, R]` (ties away), `[-E, E]` (ties even), `[-N, R]` (ties `+infty`), `{0}` (toward zero), `[-J, 0]` (signed floor); instantiate `q = 4/5` fixing exactly 5 values (`[-2, 2]`).
   - Exact stochastic rounding tail bound `Pr(X_t != 0) <= q^t * |X_0|` (equality at `|X_0| = 1`) and non-existence of any finite worst-case deadline.
   - **Finite Pair-Graph Forgetting:** Recursion `B_0 := {{s, t} subset R : c(s) = c(t) and w(s) != w(t)}`, `B_{j+1}` preserves unequal-workspace successors; prove `B_H = empty <->` finite forgetting horizon `<->` no surviving pair cycle.
   - Negative controls: driven truncation cycle `trunc(4x/5 + 1)` fixing `{1, 2}`; alternating 2-step reset maps cycling `{{0,1}, {1,2}}`; false symmetric half-up count; false deterministic stochastic deadline.

5. **`ContractingMemory/OddGrid.lean` (Optional Companion — Include cleanly if time allows!):**
   - Unclipped symmetric grid corner attainment on `S^{d_0 - 1} cap (1/L) Z^{d_0}` requires `L >= 1, 1 <= d_0 <= 4 L^2, d_0 equiv 4 L^2 (mod 8)`, gap bound `4 L^2 E_sq <= d_0 - g / (4 L - 1)`, and counterexample `(L, d_0) = (1, 12)` satisfying congruence mod 8 while failing attainment.

## Verification & Deliverables (MANDATORY)
1. `lake build` returning `0` with ZERO warnings across ALL modules.
2. `VerifyAxioms.lean` listing `#print axioms` for EVERY main theorem and confirming ONLY `{propext, Classical.choice, Quot.sound}`; save `axiom_audit.log`.
3. Per-module `leanchecker` replay (one module per process) returning `0` on EVERY study module + umbrella + `VerifyAxioms`, AND verified kernel + `leanchecker` rejection (`rc != 0`) of a deliberately false control theorem (remove temp control afterward).
4. Independent exact-`int`/`Fraction` Python oracle `oracle.py` (ZERO floats, ZERO bare `assert`s!) verifying finite instances, `N_2(9) = 60`, `S_3`/`D_4`/`Z_16`/`D_32` codes, `q = 4/5` sticking sets, pair-graph cycles, and `OddGrid` in ALL THREE isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) producing byte-identical `certificate.json` + verified mutation-kill test (remove temp script afterward).
5. Write concise receipt (`<=38L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_CONTRACTING_MEMORY_LEAN_RECEIPT.md` with exact per-module declaration & theorem counts, `leanchecker` replay table, axiom set, negative controls, and 3-mode oracle counts. (Do NOT push to GitHub; a dedicated shipper will `apros`-package and open the `Foundation-0/math0` PR once your formalization is verified.)
