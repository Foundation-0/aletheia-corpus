# ASTRA-59-KERNELS103-GRAPH-ARCH: Exact-Operator Architecture, SOP-27 Why-Peel, & Ready-to-Run RTX 3080 Stage-1 4-Arm Harness for `Moissanite-Labs/kernels#103`

## Mission & Hardware Discipline
- **CPU-ONLY TASK** (`CUDA_VISIBLE_DEVICES=""`): Another frontier worker (`ASTRA-58-GPU`) currently holds the RTX 3080 GPU. Do **NOT** touch CUDA / GPU execution! Build, mathematically analyze, and rigorously CPU-verify the complete, self-contained **Stage-1 `4–16 KiB` 4-arm GPU experiment codebase** (`torch`-ready via `$HOME/.venvs/aletheia-gpu/bin/python3`, verified on CPU with synthetic & real `#102` frozen fixtures) so the next GPU worker (`ASTRA-60-GPU`) can run it on the RTX 3080 immediately upon release!
- **Working directory (CWD):** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence`
- **Deliverable Report:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/ASTRA59_KERNELS103_REPORT.md`

## Primary Inputs (Read Verbatim — Zero Skimming!)
1. `RAW_KERNELS_103.md` and `KERNELS_103_DIGEST.md` (in your CWD — full raw $T^0$ of `Moissanite-Labs/kernels#103`)
2. `INTERPOSE_HITS.json` (in your CWD)
3. Prior empirical context in our local workspace (inspect directly as needed, read-only):
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra55_gpu_np_cascade_epigate_512k/ASTRA55_GPU_REPORT.md` (note the exact SOP-25 smoking gun: zero-shot semantic prompt $P_s$ got `144/144 = 100%` on held-out `"roster"`/`"registry"`/`"accredited"` items while the ID-trained linear probe $H_s$ overfit lexical cues `-3.0..-6.2` and drowned out $P_s$; meanwhile `SPAN-PTR-v2` hit `99.76%` = `5,746/5,760` exact span pointer extraction on `OOD-55`!)
   - Locate our `kernels#102` (and `#98–#101`) local fixtures/code in `$HOME/Projects/expedition/scratch/sprint_dec24/` or `$HOME/Projects/expedition/publish/` / `Moissanite-Labs/kernels` clones if present locally (do NOT use network to clone if already local; check `find` bounded, or read local `#102` study files).

## Required Deliverables (All in Your CWD)

### 1. SOP-27 Future-Back Inversion, Bare-Operator Synthesis & Braiding (`ASTRA59_KERNELS103_REPORT.md`)
- **Stage A → Stage B Bare Operators (Law 5, 0 vocabulary smuggling):**
  Strip `"graph-aware tokenizer"`, `"local transformer"`, `"global graph memory"` down to exact typed operators:
  - $T_{\mathrm{span}}$: strictly causal finite-state / boundary-scoring proposal operator mapping token stream $x_{1:t}$ to typed candidate tuples `(span_id, entity_cand, rel_cand, offset_range)` with provable $O(1)$ per-token memory and zero lookahead beyond the declared causal window;
  - $F_{\mathrm{local}}$: bounded-window ($W \ll T$) contextual scope/polarity/coreference operator mapping window $(x_{t-W+1:t}, T_{\mathrm{span}}(t), \mathrm{read}(G_{t-1}))$ to typed ledger transition `(op ∈ {WRITE, RETRACT, REJECT, ABSTAIN}, s, r, o, confidence)` — explicitly separating **candidate proposal** (surface syntax) from **epistemic commitment** (contextual inference);
  - $G_{\mathrm{mem}} \oplus R_{\mathrm{state}}$: constant-size $S$-slot relational ledger ($S=32$ in Stage-1, $O(S)$ VRAM independent of $T$) coupled with recurrent state $R_{\mathrm{state}}$ for non-graph continuity and cross-clause entity feedback (`G_{t-1} → F_local`).
- **SOP-27 Recursive "Why?" Peel (to Certified Bedrock, T1–T4 Sieve):**
  - Why did `#102` lose `215/216` clean chains to pointer binding while `ASTRA-55` got `99.76%` extraction yet failed `OOD-55` via $H_s$ lexical overfitting?
  - Stand in the solved future (constant-VRAM `1M+`-token exact relational reasoning at matched latency): what hidden assumption in ordinary subword BPE + full-context KV attention vs recurrent-only models is actually blocking us?
  - **Crucial Cross-Pollination Braid:** Connect `kernels#103` explicitly with:
    1. `ASTRA-55/58` (`P_F -> P_T` probe-free zero-shot semantic gating + `SPAN-PTR-v2`),
    2. `weft-loom#61` (graph-conditioned intelligence & reconfigurable neural inference),
    3. `kernels#97–#100` (constant-size VRAM, fused CUDA NL5 router, priority eviction, span-confidence),
    4. External factual memory separation (`W_mem` + clause buffer + salience gating) vs core recurrence.
  - Identify **exact failure modes & obstructions** where a bounded local window $W$ FAILS (e.g., long-distance anaphora `"the second mentor mentioned earlier"`, delayed contradiction/retraction outside window $W$, entity aliasing across clauses) and specify the exact **graph-feedback read-before-write extension** (`G_{t-1}` injected into `F_local` as virtual summary slots, preserving $O(W + S)$ cost!) to test in Arm 3b!

### 2. Complete, Verified Stage-1 `4–16 KiB` 4-Arm Benchmark & 2×2 Diagnostic Replay Codebase (`stage1_harness/`)
Build a clean, modular, `WEIGHTS=0` Python codebase inside `stage1_harness/` (using pure stdlib for all exact invariants, fixtures, causal checks, ledger transitions, metrics, and replay; plus a clean optional PyTorch GPU runner `run_gpu_stage1.py` ready for RTX 3080 execution under `$HOME/.venvs/aletheia-gpu/bin/python3`!):
- **`causal_span_tokenizer.py`**: Implements the strictly causal proposal stream `T_span` (comparing ordinary BPE/byte tokens vs whole-word/span pooling vs causal typed-span stream) with:
  - **Strict no-cheat invariant:** ZERO gold offsets, ZERO test-entity name lookup tables, ZERO future token lookahead (`prefix_causality_test`: output at step $t$ is BIT-IDENTICAL for every suffix $x_{t+1:T}$!).
  - Explicit time/memory/token overhead accounting (`parser_us_per_tok`, `peak_bytes`).
- **`graph_ledger.py`**: Exact deterministic 32-slot relational ledger supporting `WRITE`, `RETRACT`, `REJECT`, `ABSTAIN`, hop-1..4 multi-hop retrieval, conflict/correction semantics, and exact first-broken-link diagnosis.
- **`benchmark_gen.py`**: Generates BOTH:
  - `#102`-compatible short-context fixtures (`4–16 KiB` tokens, 1–4 required hops, 32-slot ledger), AND
  - A **brand-new held-out OOD grammar** (disjoint entity names, unseen relation phrasings, minimal-pair affirmative vs negated vs hypothetical vs quoted vs retracted sentences, ambiguous coreference, AND cross-clause references exceeding local window $W$!).
- **`diagnostic_replay.py`**: Implements the exact **2×2 diagnostic replay** specified in `kernels#103`:
  - `(actual vs annotated operands) × (locked vs annotated write/retract decisions)`, clearly tagging annotated arms as `ORACLE_CEILING_ONLY` (never counted as learned inference!), plus anti-gaming gate (refuse-all-writes trivially FAILS!).
- **`arms_spec.py` & `run_gpu_stage1.py`**: Exact matched-budget definitions and runnable PyTorch training/eval harness for all **4 comparison arms + 2 baselines + cross-clause feedback extension**:
  - `Arm 0`: `#102` pointer/head baseline (ordinary tokens + recurrent backbone + shallow pointer),
  - `Arm 1`: causal span-aware tokenizer `T_span` + matched lightweight head,
  - `Arm 2`: bounded local transformer `F_local` (window $W$) + ordinary tokens,
  - `Arm 3a`: bounded local transformer `F_local` + causal span-aware tokens `T_span`,
  - `Arm 3b`: `Arm 3a` + constant-size graph-feedback read (`G_{t-1} → F_local`) for cross-clause coreference/retraction,
  - `Baseline A`: full attention with same extractor & graph access (exact VRAM/latency ceiling comparison),
  - `Baseline B`: recurrence alone (no graph ledger),
  - Built-in NVML board energy logger (`nvml_avg_power_w`, `energy_j_per_correct`, separate GPU-board vs system numbers), `peak_vram_mib`, `tok/s`, and `0 B` GPU teardown check!
- **CPU Dry-Run & Exact-Invariant Verification Suite (`verify_stage1_harness.py`, `mutate_stage1_harness.py`, `run_r4.py`):**
  - Pure-stdlib exact verifier (zero floats, zero bare `assert`s) testing:
    1. Bit-exact prefix causality of `T_span` (zero future leakage),
    2. Zero test-entity / gold-offset contamination,
    3. Exact 32-slot ledger transitions (write, overwrite/correction, retract, reject, abstain, 1–4 hop traversal, first-broken-link pinpointing),
    4. Exact 2×2 replay separation & anti-gaming rejection of refuse-all-writes and accept-all-writes trivial policies,
    5. Parameter-budget parity check across Arms 0–3,
    6. Minimal CPU smoke test of `run_gpu_stage1.py --smoke-cpu` (tiny dimensions, verifying forward/backward/ledger/NVML-stub end-to-end exit 0 with zero NaN!).
  - Mutation test (`>= 25` targeted mutants covering future-leakage, gold-lookup cheating, refuse-all gaming, negation flip, retraction drop, broken hop count -> **100% killed**!).
  - `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, exit 0, `0` stderr, identical stdout) + `SHA256SUMS`.

### 3. Draft Peer-Response Blueprint for `Moissanite-Labs/kernels#103` (`KERNELS_103_RESPONSE_DRAFT.md`)
Write a clear, concise, grounded technical response blueprint (no internal IDs, no host paths, no model/CLI names, British spelling, honest uncertainty — ready for final `apros` polish before posting!) explaining:
- How `#102` + our latest `512K` epistemic-gating findings directly sharpen the `#103` hypothesis (lexical overfitting in linear hidden probes vs zero-shot semantic local scoping),
- The exact bare-operator decomposition (`T_span` / `F_local` / `G_mem + R_state`) and the cross-clause `G_{t-1} → F_local` feedback arm (`Arm 3b`),
- The exact preregistered `4–16 KiB` 4-arm + 2×2 replay protocol and strict kill gates we are queueing on the RTX 3080 next.
