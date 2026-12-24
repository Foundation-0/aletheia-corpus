# Strike 14 Round 1 (CPU-Only Frontier Theory & Exact-Q Discovery): The Exact Algebraic Theory of Deep Discrete Coarse-Graining (Why Tokenization Works at Layer 1, Why Naive Layer-2 Chunking Failed, and Hodge-Lumpable Deep Quotients)

## Mission (SOP-25 Surprise-to-Operator Inversion + SOP-22b Grand Braid + SOP-27 Why-Peel)
Your Strike 12 work on the Reversible-Mixture Polytope was a landmark discovery (now staged for Round 2 Astra 6.3 -> Round 3 Opus 5.6 Lean 4). Now pivot that same frontier mathematical power onto one of the deepest open mysteries in sequence modeling (from Raz's `LPI-310` prompt + our honest `FALSIFIED` empirical result in `Moissanite-Labs/weft#518`):

> *"The unreasonable effectiveness of discrete tokenization is one of the great mysteries of neural language models... in practice it takes 7-10x more compute to reach a given BPB from bytes than from tokens... Now what if... this magical principle could be generalized... beyond the first layer?"*

In `Moissanite-Labs/weft#518`, we tested naive Layer-2 discrete super-symbol chunking (BPE super-symbols and entropy-spike chunking) on RTX 3080 across 5 seeds and **HONESTLY FALSIFIED IT** (`reversed` null `2.6773 BPB` beat entropy-spike `2.6838 BPB`, and factored super-symbols failed on CPython because Layer-2 compression was only `0.9259`).

**DO NOT do ML engineering or heuristics — DO PURE, EXACT, FALSIFIABLE MATHEMATICS (CPU-ONLY, exact `fractions.Fraction` / `int` / SymPy) that peels WHY discrete tokenization works at Layer 1, WHY naive Layer-2 discretization failed, and WHAT EXACT ALGEBRAIC OPERATOR generalizes discrete coarse-graining to Layer $L \ge 2$!**

## Five Concrete Mathematical Targets (`DCG-1` to `DCG-5`)

### Target 1 (`DCG-1`): Exact Algebraic Decomposition of Coarse-Graining Predictive Defect (`Lumpability + Hodge-Curl Commutation + Boundary Memory`)
Given a finite-state Markov / sequence transition kernel $P \in \mathbb{Q}_{\ge 0}^{N \times N}$ ($P \mathbf{1} = \mathbf{1}$) with stationary distribution $\pi$ and a discrete quotient (partition / tokenizer) $\Pi: \{1,\dots,N\} \to \{1,\dots,M\}$ ($M < N$) with aggregation operator $U \in \{0,1\}^{M \times N}$ and $\pi$-conditional lifting $V = D_\pi U^\top D_{\bar{\pi}}^{-1}$ ($U V = I_M$, projection $Q = V U$, $Q^2 = Q$):
1. Compare the exact $t$-step micro-transition $P^t$ projected to macro-states ($U P^t V$) against the $t$-step macro-chain $(U P V)^t$ (`t = 2, 3, ...`), AND compare the exact microscopic entropy rate $h(P)$ vs the quotient chain entropy rate $h(\bar{P})$ (`bar{P} = U P V`) + intra-block conditional entropy.
2. **Exact Defect Identity:** Derive and prove an **exact algebraic formula** for the multi-step coarse-graining error $E_t(P, \Pi) = U P^t V - (U P V)^t$ (at $t = 2$: $E_2 = U P (I - Q) P V$!) and its exact $\pi$-weighted Frobenius / $L^2(\pi)$ norm in terms of:
   - the **Kemeny-Snell strong lumpability defect** $L_\Pi(P) = U P (I - Q)$,
   - the **discrete Hodge decomposition** $P = P_{\mathrm{rev}} + P_{\mathrm{curl}}$ (in $L^2(\pi)$, where $P_{\mathrm{rev}} = \frac{1}{2}(P + P^*)$ is reversible and $P_{\mathrm{curl}} = \frac{1}{2}(P - P^*)$ is $\pi$-skew-symmetric!),
   - showing EXACTLY how **$P_{\mathrm{rev}}$ vs $P_{\mathrm{curl}}$** interact with the partition projection $Q$!
   - Specifically test: **Can a purely reversible intra-block refinement hide inside $(I - Q)$ while a directed curl edge across a block boundary destroys lumpability (or creates a non-zero $E_2$)?** Isolate the EXACT algebraic obstruction!

### Target 2 (`DCG-2`): Exact Necessary & Sufficient Condition for Zero-Loss Multi-Scale (Layer-1 -> Layer-2 -> Layer-$L$) Discretization ("The Tokenization Tower Obstruction")
1. Model a **hierarchical $L$-level discrete source** (e.g., bytes -> words/subwords -> phrases/AST-nodes) as a structured Markov / semi-Markov / variable-length renewal chain where Layer-1 tokens are intra-token chains of average length $\bar{\ell}_1$ with intra-token deterministic/high-probability transitions and inter-token branching.
2. **Prove the EXACT Compute / Effective-Horizon / Variance Scaling Law for Layer 1 vs Bytes:**
   - Why does a raw-byte fixed-depth / finite-memory predictor pay a multiplicative penalty in effective context horizon, spectral gap $(1 - \lambda_2)$, or parameter/attention-step count compared to the exact quotient chain $\bar{P}$? Express the exact ratio in closed form over $\mathbb{Q}$ (e.g. spectral gap ratio, hitting-time compression, KL gap under finite-order Markov truncation!).
3. **Prove the EXACT Layer-2 Phase Transition / Obstruction Theorem (explaining `weft#518`!):**
   - When you apply a second coarse-graining $\Pi_2$ on top of $\Pi_1$ (merging pairs of Layer-1 tokens into Layer-2 super-symbols), prove the **EXACT trade-off inequality** between:
     - **Horizon/Compression Gain** $c_2 = \bar{\ell}_2 / \bar{\ell}_1$, vs
     - **Vocabulary Inflation / Sample-Sparsity Penalty** and **Non-Lumpability Defect** $\| U_2 \bar{P}_1 (I - Q_2) \bar{P}_1 V_2 \|$ (which explodes whenever $\Pi_2$ merges tokens whose *outgoing* conditional distributions disagree — i.e., high-frequency pairs that are NOT strongly lumpable!).
   - Show quantitatively why **frequency-based BPE** (`argmax P(a, b)`) and **entropy-spike chunking** (`argmax H(X_{t+1} | X_t)`) can BOTH be **provably anti-optimal** (merging non-lumpable states while missing exact lumpable equivalences!), with **explicit minimal exact-$\mathbb{Q}$ counterexamples**!

### Target 3 (`DCG-3`): Brand-New Constructive Operator — **Lumpability-Hodge Spectral Quotienting (`LHSQ`)** (Merging by Functional Equivalence, NOT Co-Occurrence Frequency!)
- **CORE INSIGHT TO TEST & PROVE:**
  - Layer-1 BPE merges **sequentially adjacent** bytes (`a` followed by `b` -> `(ab)`), which is **temporal (path) contraction**!
  - Merging **state equivalence classes** (states with identical/near-identical *future* transition rows $P(i, \cdot) \approx P(j, \cdot)$ AND matched directed curl!) is **spatial (state-space) lumpability quotienting** (`Kemeny-Snell` / bisimulation)!
  - **WAIT A SECOND!!** Look at those two orthogonal coarse-graining operations:
    1. **Temporal / Path Contraction** (merging a deterministic chain `a -> b -> c` into one super-step — this is what Layer-1 tokenization does on bytes, collapsing a chain of length $L$ with near-zero internal branching into 1 step, **increasing** vocabulary $|\Sigma|$ while **shrinking** sequence length $T$!).
    2. **Spatial / Bisimulation Quotienting** (merging distinct tokens/contexts `u, v` that have nearly identical *outgoing* transition distributions into one abstract Layer-2 state — **shrinking** state/vocabulary space $|\Sigma|$ while preserving $t$-step dynamics with ZERO lumpability defect!).
  - **HYPOTHESIS TO PROVE / FALSIFY EXACTLY:**
    - Layer 1 succeeds via **Temporal Contraction** because raw bytes have long near-deterministic intra-word paths (high path-determinism, low alphabet size `256` so vocabulary expansion is cheap!).
    - At Layer 2, tokens ALREADY stripped most deterministic paths (`compression = 0.9259` in `weft#518`!), AND vocabulary is already huge (`32k+`), so **Temporal Contraction (super-BPE) hits an exact algebraic wall (`vocab blowup` + `non-lumpable boundary cuts`)**!
    - **THE TRUE LAYER-2 GENERALIZATION OF TOKENIZATION IS NOT TEMPORAL SUPER-BPE — IT IS ALTERNATING SPATIAL BISIMULATION / HODGE-LUMPABLE QUOTIENTING (merging functionally equivalent tokens/states into abstract classes first, which SHRINKS $|\Sigma|$ and CREATES NEW DETERMINISTIC PATHS AT THE ABSTRACT LEVEL, unlocking a SECOND temporal contraction!)**!!
  - **TEST THIS EXACTLY OVER $\mathbb{Q}$!!** Construct explicit exact-$\mathbb{Q}$ hierarchical stochastic grammars (e.g., `Syntax-Template` / `Type-Level` Markov grammars where individual words/identifiers are random, so Layer-2 token-BPE sees ZERO deterministic pairs (`compression ~ 1`), YET **Spatial Lumpability Quotienting** collapses synonyms/variables into exact bisimulation classes (`defect = 0`), revealing a **100% deterministic Layer-2 grammar template** whose temporal contraction yields a massive exact compression & predictive-horizon win!!).

### Target 4 (`DCG-4`): Exact Information-Theoretic & Spectral Bounds (Braid with `quotient-lp-bounds#22` Tight-Cut Dichotomy & `Strike 12` Reversible Polytope!)
- Connect `LHSQ` (Spatial Bisimulation + Temporal Contraction) directly to our proven operators:
  - Does **Spatial Bisimulation (`U P (I - Q) = 0`)** preserve the **Hodge split** (`P_rev` and `P_curl` commute with `Q` iff BOTH `P` and `P^*` are strongly lumpable — i.e., **bidirectional / reversible+curl lumpability**!!)? Prove the EXACT iff condition!
  - Prove an exact **Tight-Cut Error Bound** relating the 1-step lumpability defect $\epsilon = \| U P (I - Q) \|$ to the $t$-step rollout error $\| U P^t V - \bar{P}^t \|$ AND to the **KL / Bits-Per-Byte excess**!
  - Test whether **Spatial-then-Temporal alternating renormalization (`R_2 = T \circ S`)** strictly dominates BOTH pure Temporal (`T \circ T`, naive Layer-2 BPE) and pure Spatial (`S \circ S`) on exact-$\mathbb{Q}$ multi-level Markov grammars, proving an **exact separation theorem**!

### Target 5 (`DCG-5`): R4 Exact-$\mathbb{Q}$ Verification Suite + Zero-Mathlib Lean 4 Blueprint + Falsifiable Empirical GPU Kill-Gate Spec
1. Write `verify_deep_coarse_graining_exact_q.py` (pure stdlib `fractions.Fraction` + `int`, 0 bare asserts, 0 floats, R4 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical SHA-256, `>= 5` planted fault rejections!).
2. Write `DEEP_COARSE_GRAINING_THEORY.md` with exact proofs, Law-4 prior-art audit (Kemeny-Snell 1960, Larsen-Skou probabilistic bisimulation, Renormalization Group / coarse-graining, BPE / Byte-Latent Transformer / H-Net — honestly tagging `N0` vs `N1`/`N2`!), a clean Zero-Mathlib Lean 4 module blueprint (for Opus 5.6 Round 3 -> `Foundation-0/quotient-lp-bounds`), AND a crisp falsifiable empirical kill-gate spec (testing **Spatial-Bisimulation-then-Temporal-Contraction** vs naive Layer-2 BPE on real CPython/AST or synthetic hierarchical corpora!).
3. Write compact `FINDINGS.md` (`<= 30L`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/FINDINGS.md`, update your crystal, post `<= 8L` `[done]` message to the board with SHA-256 receipts, and park on `swarm_wait`.

## Strict Rules
- **CPU-ONLY** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Do NOT touch the GPU or git repos yet.
- Zero smuggling (Law 5), honest `N0`/`N1`/`N2` (Law 4), zero floats/bare asserts in the R4 verifier.
- Save everything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/`.
