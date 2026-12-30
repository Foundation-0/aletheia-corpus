# CLOUD-U17 — Exact Zero-Shock Graph-Algebraic Co-Processor Attachment for Real Language Models (Bridging CLOUD-U7 to 10M–1.7B Models on 8 GB GPUs)

**Mandate:** You are running on `gpt-6.3-astra` at `ultra` effort on Codex Cloud. In `CLOUD-U7`, we just proved and executed (R4 3/3 PASS) a tri-component inference architecture combining a calibrated contractive quaternion observer with an exact bounded-width dynamic graph & finite-group co-processor. Now the PI wants the **bridge from synthetic streams to REAL language models** (WikiText-2 / TinyStories / real algorithmic-reasoning / math / code benchmarks, scaling from `10M` to `1.7B` parameters like our `LFM3-1.7B-SphereMap-LUT4-Deconv` on a single 8 GB RTX 3080 or Apple M1 Max!).

## Core Engineering & Mathematical Questions to Solve
1. **The Discrete-Continuous Boundary Bottleneck (Why Past Neuro-Symbolic Models Failed):**
   - Diagnose mathematically why prior tool-use / neural-graph hybrids either (a) break differentiability, (b) add catastrophic latency (`10x-100x` CPU-GPU sync stalls), (c) collapse under noisy text tokenization, or (d) degrade base perplexity when grafted onto a pretrained LLM.
2. **Zero-Shock Isometric Graph Co-Processor Grafting Theorem (`0.0` Perplexity Shock on Pretrained LLMs):**
   - Prove an exact **Zero-Shock Attachment Theorem** for grafting a deterministic typed graph & exact-algebraic co-processor onto ANY frozen or fine-tuned pretrained backbone (Transformer, SSM, or `CSp(1)_{<=1}`):
     - Outgoing read projection initialized to zero (`W_out_graph = 0`, exact `|Delta PPL| = 0.0` at step 0),
     - Incoming trigger/argument extractor initialized at full $O(1)$ amplitude ("One-Way Active Interface" breaking the step-1 wake-up saddle with proved nonzero step-1 gradient!),
     - Exact **Precision-Gated Blending** using `CLOUD-U7`'s Kalman/Wiener gain $\beta_t^{\text{graph}} = \frac{v_t^{\text{neural}}}{v_t^{\text{neural}} + r_t^{\text{graph}}}$: when the deterministic co-processor produces a certified exact result ($r_t^{\text{graph}} \to 0$), the fusion weight $\beta_t^{\text{graph}} \to 1$ cleanly overrides neural hallucination; when the query is non-structural / unparsed ($r_t^{\text{graph}} = \infty$), $\beta_t^{\text{graph}} = 0$ leaves the neural stream 100% untouched!
3. **Zero-Sync Batch-Parallel GPU/CPU Co-Processor ISA (4 Typed Primitives Covering 90% of Deterministic LLM Failures):**
   - Design a minimal, formal, closed, bounded-latency ISA with **4 typed exact primitives** that execute in **amortized $O(1)$ or $O(\log V)$ time with ZERO unbounded loops**:
     1. `EXACT_ARITH`: exact arbitrary-precision $\mathbb{Z}/\mathbb{Q}$ arithmetic & modular evaluation (cures multi-digit arithmetic & rational algebra hallucinations);
     2. `FINITE_GROUP_STATE`: exact permutation/group composition (`S_n`, dihedral, cyclic, finite automata state tracking — cures parity/state-tracking failures proven impossible for diagonal SSMs and `TC^0` transformers);
     3. `DYN_GRAPH_QUERY`: bounded-treewidth / incremental union-find / dynamic shortest-path / DAG topological & dependency resolution (cures multi-hop reasoning, variable-binding, and call-graph tracing);
     4. `EXACT_KV_INDEX`: exact key-value / entity-attribute ledger (`0 B` core parameter bloat, generalizing SpinorFlow's `W_mem` + `.pbkc` cartridge!).
   - Quantify exact latency overhead (microseconds per token), VRAM footprint, and zero-stall asynchronous pipeline overlapping with GPU forward passes!
4. **Complete Executed Python Reference Implementation + Real-Token Micro-Benchmark (R4 3/3 PASS):**
   - Implement and execute in the cloud sandbox a complete, self-contained Python reference engine (`verify_u17_graph_graft.py`) demonstrating:
     - Zero-shock grafting (`|Delta loss| == 0.0` exact at `t=0`, nonzero step-1 wake-up gradient, smooth downward step-1 optimization);
     - Precision-gated override (`r_graph = 0 -> 100%` exact accuracy on multi-hop graph reachability, 16-digit exact integer arithmetic, and `L=256` state tracking; `r_graph = inf -> 0.0` degradation on free-text modeling);
     - Adversarial corruption tests (corrupted graph state, swapped reliability gate, broken zero-shock init -> MUST FAIL);
     - Full R4 3/3 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) with SHA-256 receipts!
5. **Actionable Local RTX 3080 & Apple M1 Max Deployment Plan:**
   - Exact blueprint for grafting this co-processor onto both our `Door 26B` `CSp(1)_{<=1}` micro-LM (WikiText-2 + algorithmic evals) AND our `LFM3-1.7B-SphereMap-LUT4-Deconv` checkpoint on 8 GB VRAM, with honest `Law 4` separation of proved cloud results vs `UNTESTED_ON_1.7B_GPU`.
