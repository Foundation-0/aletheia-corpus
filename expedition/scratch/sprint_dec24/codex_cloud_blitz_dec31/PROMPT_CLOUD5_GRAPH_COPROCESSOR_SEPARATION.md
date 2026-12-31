# Frontier Theoretical CS & Inference Architecture Challenge (Exact Arithmetic ONLY): Algebraic Separation of Deterministic Graph-Operator Layers vs. Soft-Attention Transformers

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer/rational arithmetic (`int`, `fractions.Fraction`) — ZERO floating-point arithmetic anywhere.

## Core Research Question
A transformer is fundamentally a **probabilistic/statistical soft-mixing operator** (fixed-depth softmax attention + pointwise MLP). When forced to execute **deterministic, exact, relational/algebraic tasks** (non-Abelian group word composition like $S_4 \times \mathbb{Z}_2$ or $A_5$, exact cycle/parity/shortest-path reachability over long graphs, exact multi-hop key-value retrieval with adversarial distractors), pure soft-attention suffers sharp failure walls.
What is the **EXACT mathematical separation theorem** characterizing:
1. WHICH deterministic/structured tasks provably collapse in bounded-depth / bounded-precision softmax attention (or require $\Omega(N)$ / exponential width/precision)?
2. WHAT **minimal deterministic graph-operator coprocessor layer** (complementing a probabilistic backbone + external key-value memory, NOT replacing them!) makes those exact tasks $O(1)$-error and length-generalizing to arbitrary $L \to \infty$?
3. WHAT is the **exact algebraic interface (conservation / idempotence / routing contract)** between a probabilistic/statistical selector and a deterministic graph-state layer so noise in the probabilistic router does NOT corrupt the deterministic state?

## Your Frontier Mission (Prove Sharp Exact Separation & Construction Theorems!)
1. **Exact Communication / Rank / Precision Lower Bounds for Pure Softmax Attention:**
   - Analyze three canonical benchmarks:
     (T1) **Non-Abelian Group Word Problem** ($G = S_4 \times \mathbb{Z}_2$ and $A_5$, word length $L$): prove via exact Krohn-Rhodes / communication-matrix rank / finite-depth $\mathsf{TC}^0$ vs $\mathsf{NC}^1$ algebra why constant-depth soft-attention has a sharp non-Abelian composition obstruction (contrasting abelian/solvable vs non-solvable $A_5$ and $S_4$ depth thresholds!).
     (T2) **Exact Multi-Hop Graph Reachability / Pointer Chasing of Depth $k$ on $N$-Vertex Sparse Graphs** (with adversarial near-duplicate keys): prove the exact communication complexity lower bound $\Omega(N / k)$ (or $\Omega(N)$ for single-pass) AND exact softmax-attention **score-margin dilution bound** (for $N$ distractors at logit margin $\Delta$, exact rational lower bound on required precision / inverse-temperature $\beta$ to keep top-1 error $< \epsilon$: $\beta \Delta > \ln((N-1)(1-\epsilon)/\epsilon)$!).
     (T3) **Exact Conservation / Parity / Mod-$m$ Invariant Tracking:** prove the exact sensitivity / spectral-collapse obstruction for soft-averaging layers vs exact discrete permutation/group-action transitions.
2. **Minimal Deterministic Graph-Operator Coprocessor (Exact Algebraic Construction + Capacity/Interference Law):**
   - Formulate a clean, minimal **Typed Sparse Graph-Operator Layer** $\mathcal{G} = (V, E, \Sigma, \Phi)$ with exact sparse adjacency/incidence transition $\mathbf{s}_{t+1} = \Phi(e_t, \mathbf{s}_t)$ over a finite semiring / group / sparse key-address space, coupled to a probabilistic query/write router $q_t \in \Delta(E)$ via an **exact hard-threshold / margin-certified abstention gate**!
   - **PROVE THE EXACT NOISE-ISOLATION & ABSTENTION THEOREM:** If the probabilistic router produces top-1 confidence $p_1$ and runner-up $p_2$ with calibrated margin $\delta = p_1 - p_2$, derive the exact closed-form rational error propagation bound across a $k$-hop deterministic graph traversal (and prove the exact threshold where **abstaining / branching on low-margin edges** strictly dominates soft-mixing in expected accuracy and zero-hallucination reliability!).
   - Compare **four external-memory / state architectures** on exact algebraic collision & interference floors (100% exact rational/combinatorial bounds, NO hand-waving!):
     (i) N-gram Hash Table (Engram-style),
     (ii) Low-Rank Dense Latent Memory (`.omem`-style rank-$r$ matrix in $\mathbb{R}^{d \times d}$),
     (iii) Orthonormal-Salience Sparse Projection (`W_mem`-style on $S^{d-1}$ / Welch bound),
     (iv) Exact Typed Sparse Graph Coprocessor (exact edge-indexed adjacency + deterministic semiring/group state).
   - Prove the exact **Regime Crossover Map** (exact rational inequalities in $(N_{\text{facts}}, d, r, k_{\text{hops}}, \text{noise }\sigma)$) showing where EACH mechanism provably wins and how their **composite braid** (Probabilistic Router + Orthonormal Salience Retriever + Deterministic Graph Coprocessor) strictly dominates every single component!

## Strict Output Requirements
- Execute all exact proofs, matrix-rank verifications, finite-group word tests ($S_4, A_5$), pointer-chasing exact bounds, and regime-crossover calculations in Python inside your cloud container (100% exact `int`/`Fraction` arithmetic, ZERO floats).
- Return in your final response:
  1. **Executive Verdict Table** of all proved separation theorems, exact crossover inequalities, and architectural interface laws.
  2. **Complete, rigorous self-contained proofs** and explicit finite witnesses.
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud5_graph_coprocessor.py`) in a single fenced python code block runnable locally in `< 60s` with 100% exact arithmetic!
