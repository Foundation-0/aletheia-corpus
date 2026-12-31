# Brief: ASTRA-70 — Inverting Long-Context Graph Memory: Non-Destructive Append-Only Provenance Graph (`PROV-GRAPH`) + Lazy Query-Time Full-LLM Adjudication (`T1/T2/T3` + Zero-Retune `OOD-58` `16K–512K` + Cross-Clause Real-Prose Framing)

## 1. Strategic Inversion (SOP-27 Future-Back)
Across ~20 prior iterations (`ASTRA-28` through `ASTRA-67`), eager destructive write-gating (`WRITE / OVERWRITE / DELETE` decided irreversibly at ingest time by a frozen 1.5B probe or compound NLI gate) hit a structural wall: **`0/72` on `OOD-58` @ `512K`** and `SHORT_GATE_INFEASIBLE` on `T1/T2/T3` (`Z2` maxed out at `540/648`), because forcing a tiny ingest gate to adjudicate natural-language pragmatics (quotes, diaries, hypotheticals, subtle denials, cross-sentence framing) irreversibly before query time destroys multi-hop chains on any single false delete or missed write.

**This experiment drops that invisible assumption cleanly:**
- **Keep `SPAN-PTR-v2`, original BPE stream, and frozen offline BF16 `Qwen2.5-1.5B-Instruct` (`0 B` extra weights, ZERO fine-tuning/LoRA, ZERO probe training on `T1/T2/T3/OOD-58`) 100% FIXED.**
- **Replace eager destructive `ledger48` write-gating with a Non-Destructive Append-Only Causal Provenance Graph (`PROV-GRAPH`) + Lazy Query-Time Full-LLM Adjudication:**
  1. **Streaming Ingest (`O(1)` GPU VRAM, ZERO NLI/gate calls at ingest!):** Whenever `SPAN-PTR-v2` emits a valid `(x, r, y)` proposal on closed clause `C_t` at token position `t`, **DO NOT** overwrite, delete, or classify pragmatics! Simply **APPEND** an immutable directed provenance edge `(x, r, y, t, clause_text, prev_clause_text)` into a compact host-RAM adjacency index (indexed by `(x, r)`, `x`, and `y`). GPU VRAM stays strictly flat (`O(1)`) across `16K -> 512K` tokens; host-RAM graph size is `< 250 KB` even at `512K` tokens!
  2. **Lazy Query-Time Multi-Hop Subgraph Expansion (`< 1 ms` CPU):** Given a $k$-hop query `(x_0, [r_1, ..., r_k])`, traverse the append-only provenance graph to gather ONLY the tiny chronological dossier of clauses touching the active query path (`~4–20` clauses out of `512,000` tokens = `< 600` tokens total — ~1,000× lossless compression!).
  3. **Full-LLM Native Short-Window Adjudication (`0` learned gate params, `0 B` extra weights!):** Hand ONLY that tiny chronological dossier to the **already-resident frozen `Qwen2.5-1.5B-Instruct`** in a single short attention pass (ZERO KV cache over the 512K stream!) to resolve updates, revocations, quotes, diaries, hypotheticals, denials, and cross-clause frames natively!

## 2. Inherited Read-Only Paths (NEVER Modify Sibling Files!)
- `../astra67_sparse_nli_gate/` (`T1`, `T2`, `T3` exact generators/streams/operands/`Arm 0a`/`Arm 4` baselines)
- `../astra66_residual_adapter/` & `../astra64_scope_gate/`
- `../../astra58_gpu_prompt_cascade_512k/` (`engine55.py`, `fit58.py`, `bank55.py`, `semantic58.py`, `ledger48.py`, and exact `OOD-58` `72`-query fixtures up to `512K`!)
- All new code, seals, CSVs, JSONs, and reports live strictly inside this directory (`astra70_prov_graph_lazy_adjudication/`).

## 3. Experimental Arms (ALL Using Frozen `Qwen2.5-1.5B-Instruct`, ZERO Extra Model Weights!)
1. **`Arm P1` (`PROV-GRAPH + Hop-by-Hop Chronological LLM Adjudicator`, `0` learned gate params):**
   - At each hop `h = 1..k` from current entity `e`, pull **ALL** chronological provenance clauses indexed under `(e, r_h)` from the append-only graph (deduplicated, ordered by exact token offset `t`).
   - Collect the finite candidate set `C = [unique proposed objects y appearing in those clauses, plus "NONE"]`.
   - Present the chronological clauses (with explicit `[Step 1] ... [Step m]` ordering, and predecessor clause when cross-clause context is enabled) to frozen `Qwen2.5-1.5B-Instruct` with ONE fixed, preregistered, zero-exemplar prompt asking which candidate currently holds `(e, r_h)` as a direct fact stated by the narrator (excluding quotes, diaries, letters, hearsay, hypotheticals, denials, and revoked/superseded roles), or `NONE` if none currently holds.
   - Score **exact candidate log-probabilities** (using deterministic teacher-forced log-likelihood over the small candidate option labels `A/B/C/...` or exact entity/NONE choices, FP32 tied `lm_head`, FP64 aggregation — **ZERO unconstrained decoding hallucination!**), pick the highest-scoring candidate, and advance deterministically to hop `h+1` (stopping immediately with `NONE` if the hop resolves to `NONE`!).
2. **`Arm P2` (`PROV-GRAPH + Single-Pass Subgraph Full-LLM Adjudicator`, `0` learned gate params):**
   - Expand the full $k$-hop BFS candidate subgraph from `(x_0, [r_1, ..., r_k])` in one CPU pass (`<= 24` chronological clauses sorted by `t`), collect candidate leaf answers + `NONE`, and adjudicate the entire multi-hop chain in **ONE single short-window forward pass** on frozen `Qwen2.5-1.5B-Instruct`!
3. **`Arm BM25_FlatRAG` (CRITICAL GRAPH-THEORY CONTROL — Matched Token Budget, NO Graph Traversal!):**
   - Indexes every clause in the stream with standard **BM25 lexical retrieval** (zero graph edges!). At query time, retrieves the top-`K` clauses (`K = 16`, matched/generous token budget vs `PROV-GRAPH`) matching the query text `(x_0, r_1, ..., r_k)`, sorts them chronologically, and feeds them to the **EXACT SAME frozen `Qwen2.5-1.5B-Instruct` adjudicator**!
   - **Purpose:** Directly isolates the exact value of **multi-hop graph traversal** vs flat lexical RAG on `2`, `3`, and `4`-hop chains where intermediate bridge entities (`e_2, e_3`) are NOT named in the query!
4. **`Arm Sliding4K` (Recency KV Control):** Feeds the final `4,096` tokens of the stream directly to frozen `Qwen2.5-1.5B-Instruct` (using the same candidate/answer scoring).
5. **`Arm 0a` (Inherited Eager Probe Baseline):** Exact `ASTRA-64/66/67` & `OOD-58` eager probe control (`466/648` on `T1–T3`, `0/72` on `OOD-58` @ `512K`).
6. **`Arm Scrambled_Null` (Anti-Leakage Control):** Identical to `P1` but with entity labels deterministically scrambled across the provenance graph -> must collapse to near-zero accuracy!
7. **`Arm 4` (`Annotated_Ceiling` / Gold Oracle):** Gold actions applied to the exact same `SPAN-PTR-v2` operands.

## 4. Three Preregistered Benchmark Suites (Seal ALL Generators & Prompts in `PREREGISTRATION.json` BEFORE Touching GPU!)

### Suite 1 — Direct Apples-to-Apples Triple Holdout (`T1`, `T2`, `T3` @ `4K/8K/16K`, `648` Total Questions, `3` Seeds)
- Exact bit-for-bit `T1`, `T2`, `T3` streams and `SPAN-PTR-v2` operands from `ASTRA-67` (`3` seeds × `72` queries × `3` batteries = `648` questions).
- **ZERO training/fitting/tuning on `train`, `val`, `T1`, `T2`, or `T3` for `P1`/`P2`/`BM25_FlatRAG`!** (We may optionally run ONE quick sanity calibration check of prompt option-label bias ONLY on `val` if needed, sealed in `LOCK.json` BEFORE opening `T1/T2/T3/OOD-58`, OR keep `P1`/`P2` **strictly `0`-param zero-shot** — prefer **strictly `0`-param zero-shot** so there is literally zero possibility of template overfitting! If we test a 1-scalar `NONE` margin offset tuned on `val` ONLY, report both raw zero-shot `P1_Zero` and `val`-offset `P1_Cal` separately!)

### Suite 2 — Zero-Retune `OOD-58` + Constant-VRAM Scaling (`16K`, `64K`, `128K`, `256K`, `512K` Original BPE!)
- Run the exact locked **`OOD-58` (`72` queries)** suite from `../../astra58_gpu_prompt_cascade_512k/` at **`16K`, `64K`, `128K`, `256K`, AND `512K`** original BPE tokens (note: `ASTRA-58` eager gates scored **`0/72`** at `512K`!).
- Measure for EVERY length `{16K, 64K, 128K, 256K, 512K}`:
  - Exact retrieval accuracy overall AND broken down by hop depth (`2`, `3`, `4` hops) for `P1`, `P2`, `BM25_FlatRAG`, `Sliding4K`, `Scrambled_Null`, and `0a`!
  - Exact **peak GPU allocated MiB**, **reserved MiB**, and **NVML peak MiB** (proving flat `O(1)` GPU VRAM from `16K` to `512K`!).
  - Exact **host-RAM provenance-graph size (bytes / KB)**, **subgraph compression ratio** (`total_stream_tokens / adjudicated_tokens`), **ingest `tok/s`**, **query adjudication latency (`ms`)**, and **real 5ms NVML board-only power (`mean_W`, `Wh`, `J/tok`, `tok/J`)**!

### Suite 3 — Cross-Sentence / Paragraph-Framed Real-Prose Stress Benchmark (`DOC-FRAME-72`, Brand-New Sealed!)
- Deterministically construct a `72`-query (`3` seeds × `24` multi-hop queries @ `16K` tokens) stress benchmark where **epistemic status is determined by a PRECEDING context sentence** (e.g., *"The next excerpt comes from an unverified fictional draft:"* / *"Ignore the following outdated draft entry:"* / *"Official binding update effective today:"*), followed by an otherwise bare affirmative clause (`"Y is now X's r."`)!
- **Why this matters:** ANY strictly clause-local eager gate (including `ASTRA-64/66/67/69`) is **information-theoretically blind** on `DOC-FRAME-72`!
- Compare **`P1_ClauseOnly`** (provenance stores only `C_t`) vs **`P1_PrevCtx`** (provenance stores `(C_{t-1}, C_t)`, `0` extra GPU work during ingest!) vs **`BM25_FlatRAG`** — directly proving that non-destructive provenance with 1-sentence local context resolves cross-sentence discourse scope that clause-local write-gates mathematically cannot!

## 5. Preregistered Kill & Promotion Gates (Honest, Strict, Fail-Closed!)
- **`K1 (Beat Eager Probe & Flat-RAG on T1–T3 AND OOD-58)`:** Best zero-extra-weight `PROV-GRAPH` arm (`P1` or `P2`) must:
  - Strictly beat `Arm 0a` (`466/648`) AND `Arm BM25_FlatRAG` on `T1/T2/T3`, AND
  - Achieve **`>= 75.0%` (`>= 54/72`)** on zero-retune **`OOD-58` @ `512K`** (up from `0/72` for eager gates!) while beating `Arm BM25_FlatRAG` by **`>= +20 pp`** on `3–4` hop queries!
- **`K2 (True Constant-VRAM Scaling `16K -> 512K`):** Peak allocated GPU memory at `512K` must stay within **`<= +5%`** of `16K` (`<= 3,600 MiB` on RTX 3080 8 GiB, zero OOMs!).
- **`K3 (Cross-Sentence Discourse Unlock on `DOC-FRAME-72`):** `P1_PrevCtx` must beat `P1_ClauseOnly` by **`>= +25 pp`** with **`<= 5%`** false acceptance of paragraph-framed non-factual quotes/drafts!
- **`K4 (Causality, Nulls, GPU Hygiene & Verification):**
  - Exact prefix invariance (`0` prefix drift under suffix edits); `Scrambled_Null <= 5%` on every suite;
  - RTX 3080 guarded via `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3600` (`CUDA_VISIBLE_DEVICES=0`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `cuda:0` init BEFORE `reset_peak_memory_stats()`);
  - Real 5ms NVML board-only telemetry (`board_only: true`, explicit disclaimer); clean GPU teardown (`allocated_bytes == 0`, `reserved_bytes == 0`, `post_mib < 50`, `WEIGHTS = 0`);
  - Independent CPU verifier `verify_astra70.py` (`0` bare `assert`s via `ast` walk), mutation suite `mutate_astra70.py` (`>= 120` nonvacuous mutations -> **`100%` killed, `0` survivors**), `3x R4` parity (`R4_PARITY.json`), `SHA256SUMS.txt` (`RC=0`).

## 6. Deliverables
- Complete, honest, numbers-first report: `ASTRA70_PROV_GRAPH_LAZY_ADJUDICATION_REPORT.md` (with `STAGE1_VERDICT.json`, `BY_SUITE.csv`, `BY_HOP.csv`, `SCALING_512K.csv`, `HARDWARE.csv`, `BOARD_TOTAL.json`, `GPU_TEARDOWN.json`, `R4_PARITY.json`, `SHA256SUMS.txt`, and concise `KERNELS_103_INVERSION_DRAFT.md` in Raz's voice with zero internal IDs, zero em/en dashes, zero host paths).
