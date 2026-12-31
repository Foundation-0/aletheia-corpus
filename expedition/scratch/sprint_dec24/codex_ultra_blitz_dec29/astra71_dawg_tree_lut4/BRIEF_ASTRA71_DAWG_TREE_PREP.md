# Brief: ASTRA-71-PREP (CPU-Only Engineering & Verification Phase) — Online Suffix-Automaton (DAWG) Multi-Branch Tree Speculative Decoding + Batched `K`-Token `chunk_lut4` CUDA Kernel for `SphereMap v4-Turbo` (`Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`)

## 1. Mission & Strategic Goal
Our shipped `Dory-2.0-4B-SphereMap-v4-LUT4` runtime (`Moissanite-Labs/kernels#78`) achieved **`36.885 tok/s`** standard decode and **`59.458 tok/s`** (`0.7823 tok/J`) with simple linear `Zero-Weight Suffix-PLD` (`0.0` bit-exact logit diff). Meanwhile, `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` (`$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`) added **`M2` Local Student-Covariance Deconvolution** (`+4–6 pp` KL recovery at `0 B / 0 FLOPs`).

**The Graph-Theoretic Speed Breakthrough:** Linear `Suffix-PLD` can propose only ONE flat suffix chain per decode step. When real prompts (codebases, RAG documents, edits, structured math/JSON) have multiple plausible branches after a shared prefix, flat suffix matching stalls or mispredicts.
By replacing flat suffix lookup with an **Online Suffix Automaton (DAWG — Directed Acyclic Word Graph)** (`O(L)` linear build/update time & memory, `0 B` model weights!) that drafts a **Top-`K` Multi-Branch Speculative Token Tree (`K in {8, 12, 16}` nodes)** AND verifying all `K` tree nodes in **ONE single batched `chunk_lut4` weight-reuse forward pass** with an exact tree-attention mask, we convert memory-bandwidth-bound `BS=1` GEMV into compute-amortized batched `K`-column LUT4 verification — aiming for **2×–3× 100% mathematically lossless (`0.0` token diff) decode speedup** on real workloads on a single 8 GiB RTX 3080!

## 2. CRITICAL CONSTRAINT FOR THIS PREP PHASE: **STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)!**
The RTX 3080 GPU is currently occupied by `ASTRA-70`. **DO NOT touch CUDA runtime / allocate GPU memory / launch GPU kernels during this phase!** (You MAY inspect all `.cu` files, run `nvcc --compile` / `nvcc --ptx` / `nvcc -c` CPU-only compilation checks to guarantee zero CUDA syntax/type/register errors, and run 100% exact CPU mathematical, algorithmic, and reference-parity tests!) The moment `ASTRA-70` frees the RTX 3080, Phase 2 (`ASTRA-71-GPU`) will execute the pre-built benchmark harness immediately!

## 3. Existing Verified Artifacts (READ-ONLY — NEVER Modify!)
- Checkpoint & runtime: `$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` (`dory_lut4_v4.py`, `modeling_dory2.py`, `generate_v4_turbo.py`, `v4_turbo/`, `tokenizer.json`, `config.json`)
- Shipped CUDA kernels & PLD reference: `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src/` (`chunk_lut4_gemv.cu`, `v4_turbo_lut4.cu`, `dispatcher.cu`, `decode.py`)

## 4. Exact Engineering & Mathematical Deliverables (All Inside `astra71_dawg_tree_lut4/`)

### A. Exact Online Suffix Automaton (DAWG) + Multi-Branch Tree Drafter (`src/dawg_tree.py`)
- Implement a clean, zero-dependency, deterministic **Online Suffix Automaton (Blumer–Ukkonen–DAWG)** over integer token IDs with:
  - Exact `O(1)` amortized per-token `extend(tok_id)` maintaining exact suffix links, `endpos` occurrence counts, recency timestamps (`last_pos`), and outgoing transition counts!
  - **Multi-Branch Best-First Tree Drafter (`draft_tree(context, max_nodes=K, max_depth=D, max_branch=B)`):**
    - Follows the longest suffix match (and falls back cleanly along suffix links when needed!) to expand a **rooted directed tree of `<= K` candidate tokens** (parent array `parent[0..K-1]`, token array `tokens[0..K-1]`, depth array `depth[0..K-1]`, position offsets `pos_delta[0..K-1]`, and exact **`K x K` ancestor boolean attention mask** `tree_mask`!).
    - **Adaptive Zero-Overhead Bypass (CRITICAL KILL-GATE PROTECTION!):** If the DAWG finds NO suffix match above minimum match length `min_match >= 2` (e.g., cold creative open-ended prose), return `K = 1` (single-token standard decode!) so overhead on zero-overlap generation is **strictly `< 1%`**!
  - **Exact Bit-Exact Lossless Tree Verifier (`verify_greedy_tree` & `verify_stochastic_tree`):**
    - Given target-model logits `logits[0..K-1]` at every tree node, walk the exact unique accepted path from root (`node 0`) down the tree: at node `u`, compute `next_tok = argmax(logits[u])`; if a child `v` of `u` has `tokens[v] == next_tok`, accept `v` and continue; otherwise emit `next_tok` as the bonus token and stop — guaranteeing **`>= 1` and `<= D + 1` tokens emitted per single forward pass** with **MATHEMATICALLY IDENTICAL token stream (`0` token diffs!) to standard greedy decoding**!
    - Also implement exact **KV-Cache Compaction / Gather Indexer** (returns the exact `accepted_node_indices` so the KV cache writes ONLY the accepted path positions contiguously, discarding unaccepted branches with ZERO KV fragmentation!).
    - Also check **Dory-2.0-4B hybrid architecture compatibility** (`modeling_dory2.py`): inspect carefully whether `Dory-2.0-4B` has **Attention + Conv/SSM/Recurrent layers** (e.g., short-conv or Mamba/delta-net layers where tree branching needs snapshot/rollback of conv state, OR pure attention / sliding-window attention!). **DESIGN THE EXACT STATE ROLLBACK / TREE-MASK SUPPORT FOR `Dory-2.0-4B`'s ACTUAL LAYER TYPES** (read `modeling_dory2.py` + `decode.py` carefully so there are ZERO architecture surprises on GPU!).

### B. Batched `K`-Token Tree-Verify `chunk_lut4` CUDA Kernel (`src/tree_lut4_gemm.cu` + `src/build_check.sh`)
- Inspect `chunk_lut4_gemv.cu` and `v4_turbo_lut4.cu` carefully!
- Design and write `tree_lut4_gemm.cu`: a clean, register-tiled CUDA kernel that loads each 4-bit SphereMap LUT weight block **ONCE from global VRAM** and computes `Y[0..K-1, out_dim]` for `K in {1, 2, 4, 8, 12, 16}` tree activation vectors simultaneously (reusing the exact same LUT decode & scale convention as `chunk_lut4_gemv.cu` — **0 B extra checkpoint weights, 100% drop-in compatible with `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`!**).
- Verify clean **CPU-only CUDA compilation** (`nvcc -c --gpu-architecture=sm_86` or `sm_89` matching local RTX 3080 `sm_86`! Check local `nvcc --version` without allocating GPU memory!) with **0 errors and 0 warnings**, AND verify exact analytical arithmetic intensity & bandwidth-savings calculation (`K`-fold weight-read amortization!).

### C. Real, Diverse, Non-Toy Benchmark Suite (`bench/real_workloads.json` + Offline Exact-Oracle Acceptance Simulation!)
- Build a real, self-contained, leak-free benchmark corpus (`24` real tasks across `4` distinct regimes, using real local open-source code/docs from public repos — ZERO `/home/` paths or internal IDs!):
  1. **Code Refactoring & Editing (`6` tasks):** Real Python/CUDA source context + realistic edit/completion prompt.
  2. **Multi-Document / Technical RAG & Synthesis (`6` tasks):** Real technical specification / multi-excerpt context + grounded summary/QA prompt.
  3. **Structured Trace / JSON / Symbolic Math Derivation (`6` tasks):** Real structured derivation / schema continuation.
  4. **Cold Creative / Open-Ended Prose (`6` tasks — ZERO-OVERHEAD KILL-GATE CONTROL!):** Prompts with low surface n-gram repetition to prove the adaptive DAWG bypass causes `< 1%` latency regression when there is nothing to speculate!
- Using the exact `Dory-2.0-4B` tokenizer (`$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/tokenizer.json`, CPU-only!), run a **deterministic offline replay benchmark** comparing:
  - `Linear Suffix-PLD` (exact algorithm from `decode.py`, `K = 4, 8`)
  - **`DAWG-Tree` (`K = 8, 12, 16`, depth `<= 8`, adaptive bypass)**
  on exact **mean accepted tokens per verify step**, **CPU drafter latency (`us/step`)**, **DAWG memory footprint (`KB`)**, and **adaptive bypass rate on cold prose**!

### D. Ready-to-Run RTX 3080 Phase-2 Benchmark Harness (`src/run_gpu_bench71.py` + `PREREGISTRATION_GPU71.json`)
- Write the complete, ready-to-launch RTX 3080 Phase-2 benchmark script `run_gpu_bench71.py` (with `host_resource_guard.py`, 5ms NVML board-only telemetry, bit-exact greedy parity verification vs standard `v4-Turbo` `0/N` token mismatches, paired `v4-Turbo Base` vs `v4-Turbo + Linear Suffix-PLD` vs `v4-Turbo + DAWG-Tree (K=8, 12, 16)` across all `24` real tasks, and clean GPU teardown `0 B` / `< 50 MiB`), **SEALED and syntax/dry-run verified on CPU** so we can launch it on RTX 3080 the instant `ASTRA-70` completes!

### E. Independent CPU Verification & Mutation Suite (`verify_astra71_prep.py` + `mutate_astra71_prep.py`)
- Independent 0-shared-code CPU verifier (`0` bare `assert`s via `ast` walk!) proving:
  1. DAWG exactness against brute-force suffix/substring oracle on randomized + adversarial token sequences (`100%` match on all substring queries, `endpos` counts, and longest-suffix links).
  2. Exact bit-for-bit greedy tree-verification equivalence against sequential greedy rollout across `>= 500` randomized mock logit trees (including multi-branch ties, root misses, full-depth hits, and KV compaction indices!).
  3. Exact `tree_mask` ancestry invariants (reflexive, transitive, causal, exact path isolation between sibling branches!).
  4. `nvcc -c` compile check clean (`RC=0`) on `tree_lut4_gemm.cu`.
  5. `mutate_astra71_prep.py`: `>= 80` nonvacuous mutations -> **`100%` killed, `0` survivors**; `3x R4` parity (`R4_PARITY.json`), `SHA256SUMS.txt` (`RC=0`).

## 5. Deliverable
Write complete concise report: `ASTRA71_DAWG_TREE_PREP_REPORT.md` (with `Dory-2.0-4B` layer-architecture compatibility analysis, exact DAWG vs linear-PLD offline replay tables across all 4 real regimes, CUDA kernel compile & arithmetic-intensity receipt, `3x R4` + mutation + `SHA256SUMS.txt` receipts, and exact 1-command Phase-2 RTX 3080 launch spec).
