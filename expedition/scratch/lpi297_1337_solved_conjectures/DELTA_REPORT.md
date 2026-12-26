# DELTA REPORT — LPI-297 Stage 1
## 1337isnot1337/solved-conjectures — Full Delta Excavation since 2026-12-20

**Check date:** 2026-12-22T23:42Z
**Prior watermark:** `3794f408cb58` (LPI-192, 2026-12-20)
**New HEAD:** `28328e858` (merge PR #2789, 2026-12-22T22:20Z)

---

## 1. Repo Delta Overview

| Metric | Prior (3794f408) | Now (28328e858) | Delta |
|---|---|---|---|
| HEAD SHA | `3794f408cb58` | `28328e858` | — |
| Commits on main | — | +309 | — |
| Commits on research | — | +105 | — |
| Total commits (all branches, since Dec 19) | — | 497 | — |
| Merge commits | — | 159 | — |
| Branches | 5 | 6 | +1 |
| Total PRs | 1,483 | 1,624 | +141 |
| `.lean` files | 4,976 | 10,682 | **+5,706** |
| `lean/` .lean | 4,385 | 9,642 | +5,257 |
| `integrations/` .lean | 579 | 1,028 | +449 |
| `lean/Conjectures/` modules | 3,955 | 8,673 | +4,718 |
| `results/` directories | 564 | 564 | 0 |
| `sorry` count | 335 | 462 | +127 |
| Lean toolchain | v4.35.0 | v4.35.0 | same |

**Branches now:** `main` (`28328e858`), `research` (`2102d921e`), `review/feray-prove2me-inventory` (`f22252b28`), `review/lean-memory-1221` (`0002194c5`), `review/planar-distance-moments` (`9d041acc5`), `review/tutte-growth-sequences-1222` (`9ec5947dd`)

---

## 2. SOP-9: New & Updated Solves (28 catalogued)

### ACTIVE TARGET HITS (2 of 14)

| Target | Solve | PR | Lean | Key Result |
|---|---|---|---|---|
| **#616** | Erdos-Hajnal-Tuza local transversals | #2717 | verified | `tau <= ceil((r+2)/(5+10^-8))`, improves 1/5 coefficient; lower construction 3/16 |
| **#361** | Matijasevic odd-target / forbidden subset sums | — | partial | `F(N,t) = floor(N/q) + q - 2`; `eta = exp(-a(log N)^(1/9))`; sparse Freiman `3k-3` as hypothesis |

### Other Erdos Solves (NEW)

| Erdos # | Title | PR | Lean |
|---|---|---|---|
| #120 | Two-summand similarity theorem | #2758 | verified |
| #158 | Two-representation construction | #2753 | verified |
| #301 | Density theorem | #2725 | verified |
| #357 | Greedy-sequence theorem | #2726 | verified |
| #404 | Fixed-start theorem (factorial sums) | #2729 | verified |
| #554 | Odd-cycle Ramsey results | #2720 | verified |
| #761 | Two orientation bounds | #2727 | verified |
| #1192 | Polynomial graph theorem (quadratic energy) | #2724 | verified |
| #1194 | Perfect difference sets power saving | #2751 | verified |
| — | Square-modulus concentration estimate | #2787 | verified |
| — | Erdos-Galvin-Hajnal Problem 9/C CH witness | #2762 | verified |

### Non-Erdos Major Solves (NEW)

| Solve | PR | Lean | Domain |
|---|---|---|---|
| Permutation group expanders (linear-size, gap 1/4) | #2798 | partial | group theory / spectral |
| Density Folkman disproof + uniform hitting | #2797 | verified | Ramsey theory |
| Bell-Skandera conjecture | #2796 | verified | algebraic combinatorics |
| Arista-Rivero uniqueness conjecture | #2794 | verified | combinatorics |
| Weetman finiteness (locally strongly regular) | #2793 | verified | graph theory |
| Hornak-Wozniak conjectures | #2788 | verified | graph coloring |
| AFKK Conjectures 2.8 & 5.1 DISPROOF | #2786 | verified | boolean analysis |
| Alexandersson graphical dist counterexamples | #2785 | verified | combinatorics |
| Curgus-Mascioni root-matching attainment | #2784 | verified | metric geometry |
| Mazak-Zrubak K_n minus edge | #2783 | verified | graph theory |
| Ferreira-Simon beta-prime convolution | #2782 | verified | special functions |
| Ferreira-Simon diagonal Mittag-Leffler | #2781 | verified | special functions |
| Sagan-Wilson plactic limiting mode | #2780 | verified | algebraic combinatorics |
| Dukes revstack interlacing | #2779 | verified | combinatorics |
| Kovalev Hardy-norm duality DISPROOF | #2778 | verified | analysis |
| Cosimple zonotope theorem | #2777 | verified | discrete geometry |
| Le-Qiu order ratio (Kneser-free) | #2776 | verified | additive combinatorics |
| Betetermin FCC/BCC cold-spot | #2775 | verified | statistical mechanics |
| Jeffries hypertournament dice face bound | #2774 | verified | combinatorics |
| Adjacency Nordhaus-Gaddum equality case | #2773 | verified | spectral graph theory |
| Minimal covering systems both limits | #2772 | verified | number theory |
| Divisor estimate reciprocal growth | #2771 | verified | number theory |
| Binary Sidon spaces cyclic codes | #2770 | verified | coding theory |
| Augmented pentagon Turan density | #2768 | verified | extremal combinatorics |
| Buys-van den Heuvel-Kang Conjecture 12 | #2767 | verified | combinatorics |
| McCrea single-crossover | #2764 | verified | mathematical biology |
| Sagan-Swanson normality | #2763 | verified | algebraic combinatorics |
| Rainbow seven-cycle density + odd-cycle thresholds | #2791 | verified | extremal combinatorics |
| Jalan-Moshkovitz constant-bias (abelian) | #2790 | verified | additive combinatorics |
| First-passage limit shapes + Bukh independent distances | #2759 | verified | probability |
| Linear Lipschitz clustering | #2756 | verified | metric geometry |
| Sagan-Wilson plactic centralizer | #2757 | verified | algebraic combinatorics |
| Strictly convex coloring counterexample | #2752 | verified | graph coloring |
| Strict star theorem for double partitions | #2747 | verified | combinatorics |
| Verify 46 published results (ranks 1,5) | #2580 | verified | meta/verification |
| Verify 53 more results | #2737 | verified | meta/verification |
| Prove2Me: 130 missions archived | #2750 | — | meta/verification |

---

## 3. SOP-10: Author-Graph Sweep (54 public repos)

### Recently pushed (since 2026-12-19):
- `solved-conjectures` — 2026-12-22T22:58Z (this repo)
- `1337isnot1337.github.io` — 2026-12-22T19:59Z (project shelf)
- `3-SAT` — 2026-12-22T19:48Z
- `erdos-99` — 2026-12-22T19:48Z
- `matrix-mult-bounds` — 2026-12-22T19:48Z
- `alpoge-lean-deobfuscated` — 2026-12-22T18:25Z ("Completed" — 44,128 modules checked)
- `bsd-further` — 2026-12-22T18:53Z (weak BSD Lean proof shortening, WIP)
- `cops` — 2026-12-22T18:37Z (Compact OPerationS — one-token shell commands)
- `DOPPLERGEIST` — 2026-12-22T20:17Z (aircraft Doppler geolocation)
- `autoprize-gemm` — 2026-12-22T11:43Z (FP32 matmul kernels)

### New repos created since 2026-12-01:
- `bsd-further` (2026-12-20) — weak BSD over Q, Lean proof shortening
- `ricky-mccormick-notes` (2026-12-19) — forensic investigation of 1999 notes
- `mcp_agent_mail_rust` (2026-12-18) — Rust MCP server for AI agent coordination
- `collatz` (2026-12-07) — Collatz conjecture research
- `open-math-agents` (2026-12-08) — registry of open/AI-solved problems
- `autoprize-gemm` (2026-12-08) — FP32 matmul kernels
- `cops` (2026-12-03) — one-token shell commands
- `scientific-correctness` (2026-12-04) — numerical correctness findings

---

## 4. SOP-19: Interposition Hits

**Law5 guard:** `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`

| Pillar | Score | Matched Primitives |
|---|---|---|
| `architecture_silicon` | 3 | `fast_transform_fourier_hadamard` (convolution, spectral), `recurrent_loop_state_transport` (cayley) |
| `pure_math_formal` | 2 | `spectral_inertia_duality`, `formal_lean_certificate` |
| `verification_swarm` | 2 | `asymptotic_mirage_mutation_gate` |
| `historical_heritage` | 1 | `classical_exact_operators` |
| `optimization_quantization` | 1 | `convex_covering_packing` |

**Key convergence signals:**
- **Cayley/spectral** -> `Moissanite-Labs/holosphere` (HoloSphere-V5), Track S164 finite-N FWHT
- **Spectral inertia duality** -> `Foundation-0/continuum` (LiftedConeDefect, Gram envelope)
- **Convex covering/packing** -> `Foundation-0/incentre-lattices`, `Moissanite-Labs/quant`

---

## 5. Top Convergence Candidates for Our Active Work

1. **Erdos #616 local transversals** (`tau <= ceil((r+2)/(5+10^-8))`) — direct hit on active target #616. Hypergraph transversal bounds converge with `Foundation-0/incentre-lattices` (covering/packing LP duality) and `Moissanite-Labs/quant` (convex optimization).

2. **Erdos #361 odd-target / forbidden subset sums** (`F(N,t) = floor(N/q) + q - 2`) — direct hit on active target #361. Additive combinatorics + Freiman theory converges with `Foundation-0/math0` (tropical/GCD covariance work).

3. **Permutation group expanders** (Cayley spectral gap 1/4, O(n) generators) — strong convergence with `Moissanite-Labs/holosphere` (HoloSphere-V5 spectral transforms) and `Foundation-0/continuum` (Gram envelope / Hadamard).

4. **Jalan-Moshkovitz constant-bias theorem** (abelian groups) — Fourier-analytic primitive matches Track S164 finite-N FWHT tooling.

5. **Binary Sidon spaces -> cyclic codes** — coding-theoretic convergence with `Foundation-0/gfq-codes`.

6. **AFKK disproof + Kovalev Hardy-norm disproof** — boolean function analysis / norm duality converges with `Foundation-0/continuum` (Hermitian Descartes, trace-1 Gram).

7. **Betetermin FCC/BCC cold-spot theorem** — statistical mechanics of sphere packings converges with `Foundation-0/continuum` (sphere-cover build B25, Leech lattice work).
