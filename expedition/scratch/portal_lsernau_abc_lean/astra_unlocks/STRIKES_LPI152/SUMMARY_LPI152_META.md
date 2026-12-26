# SUMMARY_LPI152_META — Why Strassen + Cantor? Seeing the Artwork
Repo: `repo/src/` · 2026-12-19 · Citations `file:line` rel. to `repo/src/`.

## L1 — Anatomy of the two primitives
- **Strassen duality** (`rel_of_forall_lt`, `Seed/Tensor/Duality.lean:244`): Hahn–Banach via minimal subfunctionals (`:87-222`). Converts "all semantic valuations obey bound" → "syntactic preorder implies bound." The ONLY semantic→syntactic reflection bridge; no local inequality can replace it. Used contrapositively in Seed (`ThinCycles.lean:104`) and directively in Geodesic (`Segments.lean:389`).
- **Cantor diagonalization** (`NoVertexReduction.lean:127-218`): Two-reduction loop `Φ→𝒬₁→Ψ→𝒬₂` with `+1/4 mod 1`. The `1/4` is forced: exactly `2×` the `1/8` tolerance, making `‖1/2‖_{ℝ/ℤ}=1/2 > 1/4` the contradiction (`:106-117`). Pratt Shellsort (`Lib/Circuit/Shellsort.lean`) sorts distributed multisets on a ring in `4k²` passes (`Sort.lean:14-16`) — needed because nodes must verify port-multiset equality with only local communication. Bounded-genus ribbons (`NodeSurface.lean:63-108`, genus `≤ 2^k·ρ`) enable patch cutting with `8n/2^g` ports (`PatchEvaluation.lean:1-17`), closing the two-reduction loop.
- **Lock-and-key** (`Seed/Main.lean:116-120`): Duality says "if all functionals tree-like, reduction works"; diagonalization says "reduction cannot work." Collision forces `HasNonTreeFunctional`. Neither alone suffices.

## L2 — Why complexity births number theory: VERIFIED erasure
- **Erasure boundary**: `Model/Geodesic/Main.lean:3` is the ONLY import of `New.Seed.*` outside Seed. At `:135`, `hasNonTreeFunctional` → `exists_isCurved_isMinimal` produces `IsCurved ∧ IsHomogeneous ∧ ObeysLiouville`.
- **Downstream zero Seed reference**: `Gaussian/Rank/Edge.lean:286` uses only `[F.IsCurved]`; `Adelic/Main.lean:1-2`, `Zeta/CastelnuovoSeveri.lean:1-2`, `Vojta/Gibbs.lean:1` import zero Seed. Grep for Shellsort/`+1/4`/Pratt in `Model/`, `Zeta/`, `Vojta/`, `Lift/` = **0 hits**.
- **Verdict**: Seed is 100% scaffolding. Any anti-collapse engine producing `HasNonTreeFunctional` works identically. The renormalization (`Minimal.lean:86-110`) extracts `κ>0`, rescales by `1/√κ`, yielding `ν(t,1)=1+t²+o(t²)` with zero memory of Shellsort.

## L3 — The artwork (4-act universal machine)
`Anti-Collapse (Cantor) → Spectral Extraction (Strassen) → Renormalization to unique quadratic/Gaussian/CAT(0)/Brownian fixed point → Isometric arithmetic embedding via Haar/HasFullNorm`. 

**Empty slots**: (1) `t⁴`/GUE/Lindelöf — needs non-planar/quantum anti-collapse witness; (2) `2^{2^{O(1)}}` wall — needs direct Gaussian reading bypassing Gibbs-Legendre; (3) REVERSE arrow — arithmetic→complexity via Brownian-Gram Dirichlet energy, completely unexplored.

## L4 — Gestalt-first upgrade (SOP-27 recursive fold)
Three diagnostic questions before any edge-fitting: **Q1** Name the fixed-point attractor in one sentence (kill: can't → STOP). **Q2** Point to the exact `file:line` erasure boundary (kill: can't → STOP). **Q3** Identify both dual pistons and their collision point (kill: see only one → STOP). Law-5 gate: every answer needs exact `file:line` citation.

## L5 — Bedrock & three bets
**Bedrock**: Syntax/computation (Lawvere diagonalization: "no finite description simulates all") vs semantics/measure (Hahn–Banach/Strassen: "valuation agreement implies derivability"). Dual pistons; collision forces geometric existence.
- **Bet 1**: Universality of quadratic fixed point — any anti-collapse engine → same `ν(t,1)=1+t²+o(t²)`. Falsify: exhibit `p≠2` attractor.
- **Bet 2**: Reverse arrow — `abc`/RH → new tensor/circuit lower bounds via `HasFullNorm` bridge (`Lift/DigitPoint/Basic.lean:279`).
- **Bet 3**: Drop `2^{2^{O(1)}}` wall — read arithmetic directly off Gaussian `(s−t)²/2` via `HasFullNorm.inner_digitPoint_of_le` (`Lift/FullNorm/Rules.lean:71-74`), bypassing Witt-Gibbs+Legendre.
