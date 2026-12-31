# ASTRA-72-PREP (CPU-ONLY Phase 1): Symmetry-Cancelled Lazy Query-Time Adjudication + Deterministic Provenance Resolution (`SYMCANCEL-PROV-GRAPH`)

**HARD CONSTRAINT — CPU-ONLY PHASE 1:** Do **NOT** touch the GPU! Run strictly with `CUDA_VISIBLE_DEVICES=""`. Another GPU benchmark is currently running on GPU 0. Your job in Phase 1 is to design, implement, mathematically verify, mutation-test, and stage the exact zero-calibration Phase 2 GPU runner + synthetic bias-cancellation proofs + frozen-fixture replay harness, completely ready for immediate RTX 3080 execution once GPU 0 is free.

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra72_symcancel_adjudicator/`
Read-only input archive: `../astra70_prov_graph_lazy_adjudication/` (`SHA256SUMS.txt` verified `43/43 OK`, `PREREGISTRATION.json` `f0d4a013b797`). Do **NOT** modify ANY file inside `../astra70_prov_graph_lazy_adjudication/` or `../astra71_dawg_tree_lut4/`!

---

## 1. Scientific Diagnosis from `ASTRA-70` (Why This Is Non-Circular)

`ASTRA-70` proved cleanly (`K1/K2/K4 PASS`, `247/247` mut, `3x R4`) that an **append-only provenance graph (`PROV-GRAPH`)** already solves long-context storage, `O(1)` VRAM (`3,189.11 MiB` flat `16K..512K`, `13,962 B` graph), `2,628×` prompt compression, and exact multi-hop candidate recall (`P1 = 70/72` matching the gold ceiling at `512K`; `P2 = 500/648` short holdouts vs `466` eager / `162` BM25 / `199` Sliding4K).

`ASTRA-70` failed **strictly on `K3` (`DOC-FRAME-72`)** and lost `-41` on `Edit+Stress` for a single diagnosed mechanism:
- On `DOC-FRAME-72`, concatenating both competing entries in chronological order into a single zero-shot multiple-choice prompt caused frozen `Qwen2.5-1.5B-Instruct` to exhibit massive **recency / order bias**: it selected the nonbinding draft `31/72` times (`43.06%`), rising to **`31/36` (`86.1%`) whenever the nonbinding entry came last**, and flipped its answer in only **`3/36`** pairs when the preceding binding/nonbinding framing sentences were swapped!
- On `Edit+Stress`, one-pass `P2` did not separate **latest binding update / retraction** from **later nonbinding quote / denial / draft**, because it threw all surviving clauses into one undifferentiated flat multiple-choice prompt.

## 2. The Bare-Operator Architecture (`SYMCANCEL-PROV-GRAPH`, Zero Extra Weights, Zero Holdout Calibration)

Instead of retraining write gates or tuning thresholds on holdouts, apply **exact observational symmetry cancellation** + **deterministic graph temporal resolution** strictly at query time on the tiny retrieved candidate subgraph (`0` ingest NLI calls, `0 B` extra model weights, identical `3,189 MiB` flat VRAM at `512K`):

1. **Arm `S1-ISO-SYMCANCEL` (Isolated Per-Edge 3-Way Cyclic Symmetry-Cancelled Classification + Deterministic Temporal Graph State Machine):**
   - At query time, deterministic graph traversal collects ONLY the candidate edges on the queried key / reachable relation-path subgraph (identical to `ASTRA-70` `PROV-GRAPH` — zero mutation to the append-only graph!).
   - For each retrieved candidate edge $e = (s, r, o, t, \text{clause}, \text{prev})$ **strictly in isolation** (never concatenated with competing edges — eliminating multi-entry recency competition by construction!), classify $e$ into 3 semantic actions:
     - `BINDING_WRITE`: an official/factual/binding assignment or correction;
     - `BINDING_RETRACT`: an official/factual retraction, revocation, or cancellation of a prior assignment;
     - `NONBINDING`: a discarded draft, fiction, speculation, unverified quote, rumor, or denial that does not establish or revoke current state.
   - **Exact Cyclic-Shift Symmetry Cancellation (`C_3` orbit average):** Evaluate the 3 cyclic assignments of the single-token option letters `(A, B, C)` to `(BINDING_WRITE, BINDING_RETRACT, NONBINDING)`:
     $$\bar{\ell}_c(e) = \frac{1}{3}\sum_{\pi \in C_3} \Big(\log P(\pi(c) \mid \text{prompt}_\pi(\text{prev}, \text{clause})) - \frac{1}{3}\sum_{c'} \log P(\pi(c') \mid \text{prompt}_\pi(\text{prev}, \text{clause}))\Big)$$
     **Exact Algebraic Property:** Any additive option-letter bias $(b_A, b_B, b_C)$ cancels **IDENTICALLY to zero**! (Verify this over exact `Fraction` arithmetic!)
   - **Deterministic Graph State Machine (per key / per hop):** Replay ONLY the surviving `BINDING_WRITE` and `BINDING_RETRACT` edges for each queried `(s, r)` in **exact chronological token-offset order `t`**:
     - `BINDING_WRITE(o)` sets current active value to `o`;
     - `BINDING_RETRACT` clears current active value to `NONE` (or retracts the targeted object if specified);
     - `NONBINDING` edges are deterministically ignored (`no-op`).
     - Notice: on clean `OOD-58` `512K`, where each hop has 1 unique binding edge, `S1` preserves `P1`'s `70/72` ceiling! On `Edit+Stress`, latest binding correction overwrites earlier binding write, binding retraction returns `NONE`, and a later nonbinding diary quote/draft is masked out so the earlier binding write survives! On `DOC-FRAME-72`, each of the two competing clauses is scored **independently** with its own preceding framing sentence (zero recency contamination from the other clause!).
2. **Arm `S1-UNBALANCED` (Mandatory Causal Ablation — Single Fixed `(A,B,C)` Mapping, NO Cyclic Symmetry Cancellation):**
   - Exact same isolated prompt & deterministic state machine, using ONLY the single fixed letter mapping `A=BINDING_WRITE, B=BINDING_RETRACT, C=NONBINDING`. Directly measures the exact causal lift of `C_3` symmetry cancellation!
3. **Arm `S2-PAIRWISE-ANTISYM` (Exact Order+Label-Antisymmetric Pairwise Contrast on Competing Candidate Pairs):**
   - Directly implements `ASTRA-70`'s recommended paired control: given two competing edges `(e_1, e_2)` (each with its own predecessor), score all 4 combinations of presentation order (`[e_1, e_2]` vs `[e_2, e_1]`) × label swap (`(A,B)` vs `(B,A)`), forming the exact `Z_2 × Z_2` antisymmetric score $\Delta_{\text{sym}}(e_1, e_2) = -\Delta_{\text{sym}}(e_2, e_1)$ where BOTH position/recency bias AND option-letter bias cancel identically to zero! (Tested on `DOC-FRAME-72` both original & explicit order-reversed pairs, and as a tie-breaker on multi-candidate hops!)
4. **Arm `S3-HYBRID-GRAPH` (Unified Single Arm):**
   - Deterministic `S1-ISO-SYMCANCEL` state machine across ALL hops + `S2-PAIRWISE-ANTISYM` tie-breaker ONLY when two surviving edges for the same `(s, r)` share identical binding status and ambiguous ordering (or tested side-by-side against pure `S1-ISO-SYMCANCEL` so every component is cleanly ablated!).
   - **Zero calibration on holdouts:** Use fixed zero-exemplar prompts locked in `PREREGISTRATION_GPU72.json` BEFORE Phase 2 GPU execution! (Do NOT fit any scalar threshold, temperature, logistic regression, or prompt tuning on `T1-T3`, `OOD-58`, or `DOC-FRAME-72`!)

---

## 3. Phase 1 CPU Deliverables (All Executed Strictly Offline, `CUDA_VISIBLE_DEVICES=""`)

1. **Pure-Python Exact Architecture & Algebraic Symmetry-Cancellation Module (`src/symcancel72.py`):**
   - Implements the exact append-only `PROV-GRAPH` reader (compatible with `ASTRA-70`'s sealed `DOC_*.json.gz`, `QUERIES.csv`, `FRAME_AUDIT.csv`, and archived pointer tapes — read-only!), `C_3` cyclic-shift symmetry canceller, `Z_2 × Z_2` order+label antisymmetric pairwise scorer, and deterministic temporal graph state machine (`BINDING_WRITE` / `BINDING_RETRACT` / `NONBINDING`).
   - Includes **exact rational (`fractions.Fraction`) mathematical verification** (`src/verify_symcancel72.py`) proving:
     - Exact zero additive letter bias under `C_3` cyclic averaging over arbitrary rational bias vectors $(b_A, b_B, b_C) \in \mathbb{Q}^3$;
     - Exact zero additive position + letter bias under `Z_2 × Z_2` order+label antisymmetrization over arbitrary rational bias vectors $(p_1, p_2, b_A, b_B) \in \mathbb{Q}^4$;
     - Exact deterministic state-machine replay invariants (write -> overwrite -> retract -> nonbinding-ignored -> multi-hop chain composition -> scrambled-null rejection -> strict prefix causality) on synthetic + real `ASTRA-70` read-only fixtures (verifying exact SHA-256 lock against `../astra70_prov_graph_lazy_adjudication/SHA256SUMS.txt`!).
     - Exact **oracle ceiling check** on `ASTRA-70`'s actual sealed `T1-T3` (`648` queries), `OOD-58` (`360` queries `16K..512K`), and `DOC-FRAME-72` (`72` queries) when fed gold edge classifications (`BINDING_WRITE` / `BINDING_RETRACT` / `NONBINDING`): verify what the theoretical ceiling of the `S1` deterministic graph state machine actually is on `ASTRA-70`'s exact pointer tapes (must verify zero bugs in state-machine semantics BEFORE spending GPU time!).
2. **Phase 2 RTX 3080 GPU Runner (`src/run_gpu_bench72.py`):**
   - Syntax-checked, `--dry-run` verified on CPU (validating fixture loading, prompt construction, `C_3` and `Z_2 × Z_2` exact prompt counts, batch-chunked `8,192`-row FP32/FP64 full-vocab log-sum-exp scoring matching `ASTRA-70`, NVML 5ms power/energy telemetry, `memory_allocated()==0` & `nvidia-smi < 50 MiB` teardown, and `host_resource_guard.py` wrapper script `src/guard72.sh`).
   - Supports `--gpu` mode for Phase 2 to evaluate `S1-ISO-SYMCANCEL`, `S1-UNBALANCED`, `S2-PAIRWISE-ANTISYM` (on `DOC-FRAME-72` original + order-reversed pairs), and `S3-HYBRID-GRAPH` on frozen offline `Qwen2.5-1.5B-Instruct` BF16 (ZERO extra weights, `0` calibration, reusing `ASTRA-70`'s sealed pointer tapes & fixtures so `ASTRA-70` baselines `P1/P2/0a/BM25/Sliding4K/Scrambled/Annotated` are directly comparable row-for-row!).
   - Also adds an **explicit order-reversed `DOC-FRAME-72` diagnostic** (same 36 pairs with the two competing sentences' presentation order swapped while holding evidence and candidate sets identical) to measure pure order-invariance directly on GPU!
3. **Preregistered Phase 2 GPU Kill Gates (`PREREGISTRATION_GPU72.json` + SHA-256 lock):**
   - `KG-1`: Exact algebraic bias cancellation (`0` residual over $\mathbb{Q}$), `100%` mutation kill, `3x R4` parity, `0` prefix drift, `0 B` extra weights.
   - `KG-2` (`DOC-FRAME-72` — fixes `ASTRA-70` `K3`): `S1-ISO-SYMCANCEL` or `S2-PAIRWISE-ANTISYM` scores `>= 50/72` (beating clause-only `32/72` by `>= +25 pp`), isolated nonbinding false acceptance `<= 10%` (`<= 7/72`, down from `43.06%`), and correct pair-flip count `>= 22/36` (up from `3/36`), with `0` order-flip inconsistency for `S1` & `S2`!
   - `KG-3` (Unified Single-Arm Short + `512K`): `S1-ISO-SYMCANCEL` beats `ASTRA-70` `P2` (`500/648`) AND `0a` (`466/648`) on `T1-T3`, recovers `Edit+Stress` (`> 162/216` beating eager `0a`), AND holds `>= 68/72` on zero-retune `512K` `OOD-58` with `3,189 MiB` flat VRAM (`<= 3,300 MiB` allocated, `0.00%` growth)!
   - `KG-4` (Controls & Latency): `Scrambled_Null <= 2/648`, clean teardown (`0 B` allocated, `< 50 MiB` GPU), mean `512K` query latency `< 150 ms`.
4. **Adversarial Mutation Suite (`src/mutate_symcancel72.py`) & `3x R4` Parity (`R4_PARITY.json`):**
   - `>= 40` core mathematical & state-machine mutations (breaking `C_3` cyclic weights, breaking `Z_2 × Z_2` sign flips, mutating temporal overwrite/retract/nonbinding rules, leaking future offsets, corrupting fixture SHA checks, etc.) — **`100%` kill rate required**, `0` survivors, `0` bare `assert`s across all authored `.py` files!
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on both `src/verify_symcancel72.py` and `src/mutate_symcancel72.py` (`RC=0`, empty stderr, byte-identical stdout & JSON).
5. **Sealing & Report (`ASTRA72_SYMCANCEL_PREP_REPORT.md` + `SHA256SUMS.txt`):**
   - Seal all deliverables in `SHA256SUMS.txt` (`sha256sum -c` `RC=0`).
   - Confirm GPU untouched (never imported `torch.cuda` / never allocated GPU memory).
   - Write `ASTRA72_SYMCANCEL_PREP_REPORT.md` with executive verdict (`PASS_CPU_READY_FOR_GPU` or `FAIL_ORACLE_CEILING`), exact oracle-ceiling numbers on `ASTRA-70`'s sealed tapes (`T1-T3`, `OOD-58`, `DOC-FRAME-72`), exact $\mathbb{Q}$ bias-cancellation verification, prompt templates locked in `PREREGISTRATION_GPU72.json`, dry-run query/forward counts & estimated RTX 3080 runtime, mutation & `3x R4` tables, and `SHA256SUMS` manifest.
