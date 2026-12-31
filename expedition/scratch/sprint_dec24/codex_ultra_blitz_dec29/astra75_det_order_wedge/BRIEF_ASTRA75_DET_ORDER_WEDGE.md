# ASTRA-75 · Deterministic Tape-Order Provenance Graph + Single-Pass Frozen-State `W_edge` Adapter (`LPI-431` / `kernels#103`)

## Scientific Motivation (SOP-25 Bedrock Isolation from `ASTRA-74`)
The predecessor run (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra74_margin_k4_adjudicator/ASTRA74_MARGIN_K4_REPORT.md` & `AUDIT74.json`) proved two clean structural facts on the exact frozen checkpoint **`Qwen2.5-1.5B-Instruct`** (`revision 989aa7980e4cf806f80c7fef2b1adb7bc71aa306`):
1. **Temporal-Ordering Anti-Pattern:** Asking a frozen 1.5B LLM to judge which of two competing binding writes is newer via $K_4$ pairwise tournaments scored **101/214 (47.2%, coin-flip)** and inflated `edit_stress` latency to **1,072.8 ms/query**, while throwing raw nonbinding decoys into round-robin tournaments caused **230/328 `T1–T3` misses** and **116/174 `edit_stress` misses**. Yet every candidate record on the provenance pointer tape already carries an **exact monotonic tape position `pos(e)`**! Resolving write supersession and retraction order is a **100% deterministic finite-state operation on `(pos(e), class(e))`**, NOT an LLM task!
2. **Zero-Shot Letter-Prompt Ceiling:** All **22/22 `DOC-FRAME-72`** misses (`20` singleton ignored, `2` falsely retracted) and **71/81 `OOD-58`** misses (`53` singleton ignored, `18` falsely retracted) are zero-shot multiple-choice (`A/B/C`) prompt classification failures on frozen `Qwen2.5-1.5B-Instruct`. Parameter-free `MGC3 (ln 2)` improved `OOD-58` to **316/360** (beating `FIXED 311/360` and `C3 279/360`), showing symmetry cancellation recovers letter-bias errors near margin $\ln 2$, but cannot manufacture semantic binding-vs-nonbinding discrimination missing from zero-shot letter logits.

## Core Architectural Hypothesis (Neural Semantic Extractor × Deterministic Provenance Graph)
Separate **probabilistic local clause semantics** from **deterministic temporal/relational graph state**:
1. **Deterministic Graph Layer (`DET-ORDER`, exact integer/`Fraction`, `0` LLM pairwise passes):**
   - For each reachable subject–relation bucket, classify each candidate edge $e$ into `{WRITE, RETRACT, NONBINDING}` once (no $O(k^2)$ pair tournaments!).
   - Sort candidate edges deterministically by monotonic tape offset `pos(e)` (tie-broken strictly by canonical record ID).
   - Replay the exact deterministic state machine:
     - `NONBINDING` -> no-op (state unchanged).
     - `WRITE(val)` -> set active binding value for `(subj, rel)` to `val` (superseding any earlier write!).
     - `RETRACT` -> clear active binding value (or clear matching value if scoped retraction; inspect exact ground-truth semantics in the predecessor benchmark generator `astra74` / `astra72` BEFORE freezing the transition spec, with zero eval leakage!).
   - Multi-hop resolution walks the deterministic resolved graph from the parsed query root.
2. **Two Head-to-Head Edge Classifiers (Frozen `Qwen2.5-1.5B-Instruct`, `0` backbone weight updates):**
   - **Arm A — Zero-Weight Control (`FIXED + DET-ORDER` & `MGC3(ln 2) + DET-ORDER`):** Exact zero added parameters (`0 B` extra weights), parameter-free margin gate $\tau = \ln 2$ (`1` pass on high-margin edges, `3`-pass $C_3$ only when $m \le \ln 2$), feeding `DET-ORDER`. Isolates the **pure gain of deterministic temporal graph resolution** with zero learned parameters!
   - **Arm B — Single-Pass Tiny Frozen-State Adapter (`W_edge + DET-ORDER`, `<= 8,192` float32 params / `<= 32 KiB`):**
     - **ZERO `A/B/C` letter prompt! ZERO $C_3$/$K_4$ multi-pass overhead!**
     - Feed each candidate span `(clause text, subject, relation)` through **1 single forward pass** of frozen `Qwen2.5-1.5B-Instruct` (no backbone gradients, `torch.no_grad()`), extracting a compact normalized hidden feature $\phi(e)$ (e.g., last-token final-layer normalized state $\hat{\mathbf{h}}_L \in \mathbb{R}^{1536}$, or dual-layer $[\hat{\mathbf{h}}_{L/2} ; \hat{\mathbf{h}}_L - \hat{\mathbf{h}}_{L/2}]$ compressed via fixed/SVD or linear head to 3 logits `{WRITE, RETRACT, NONBINDING}`, strictly `<= 8,192` total trainable scalar parameters — e.g. $3 \times 1536 + 3 = 4,611$ parameters!).
     - **STRICT ZERO-LEAKAGE SYNTHETIC TRAINING PROTOCOL (MANDATORY AUDIT GATE):**
       - Train `W_edge` (convex L2-regularized multinomial logistic / ridge classifier, deterministic seed, CPU-trainable in `<5s` on frozen cached features) **STRICTLY on a fresh synthetic provenance corpus** (`N_train ~ 400–800` synthetic clauses + `N_val ~ 150` synthetic validation clauses for selecting L2 $\lambda$ ONLY).
       - **HARD DISJOINTNESS INVARIANT (machine-checked BEFORE Phase 2 GPU eval!):**
         1. **0 shared entities, 0 shared relation names, 0 shared value tokens** between synthetic train/val and ALL eval suites (`DOC-FRAME-72`, `T1`, `T2`, `T3`, `edit_stress`, `OOD-58`, `OOD 16K..512K`, `DEV74`)!
         2. **0 shared 4-grams or phrasing templates** between synthetic train/val and ALL eval suites! Use genuinely distinct domains (e.g., maritime shipping manifests, botanical herbarium ledgers, astronomical observatory logs, library cataloguing records) with diverse declarative writes, negations/retractions, hypotheticals/rumors/questions/drafts (`NONBINDING`), and distractors!
         3. Log an exact `DISJOINTNESS_AUDIT.json` proving `0` entity overlap, `0` relation overlap, and `0` template/4-gram overlap against every benchmark suite!
   - **Arm C — Optional Secondary Control (`MGC3(ln 2)` fallback on low-margin `W_edge` edges, OR `W_edge` alone as sole primary arm):** Pick **ONE sole preregistered primary arm** (`Arm B: W_edge + DET-ORDER`) AND **ONE sole zero-weight reference arm** (`Arm A: MGC3(ln 2) + DET-ORDER`) BEFORE running Phase 2! Never cherry-pick after seeing test scores!

## Strict Two-Phase Execution Discipline

### Phase 1 — CPU-Only Design, Exact Verification, Disjointness Audit & Preregistration (ZERO GPU)
1. Inspect predecessor read-only artifacts in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra74_margin_k4_adjudicator/` (exact checkpoint path/revision `Qwen2.5-1.5B-Instruct`, exact benchmark suites `DOC-FRAME-72`, `T1-T3`, `edit_stress`, `OOD-58` at `16K..512K`, `Scrambled_Null`, and exact ground-truth graph transition rules). Do NOT modify any file in `astra74_margin_k4_adjudicator/`!
2. Implement clean modular code in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra75_det_order_wedge/src/`:
   - `det_graph.py` — Exact deterministic tape-order provenance state machine (`DET-ORDER`) + multi-hop resolver (`int`/`Fraction` only for all algebraic checks; zero floats in state logic).
   - `synthetic_train_gen.py` — Fresh, completely disjoint synthetic provenance training & validation corpus generator + automated zero-overlap `DISJOINTNESS_AUDIT.json` verifier.
   - `wedge_probe.py` — Deterministic convex L2-regularized 3-class linear probe (`<= 8,192` params, exact closed-form/L-BFGS convergence check, parameter-count cap enforced fail-closed).
   - `verify_astra75.py` — Exact CPU verification suite (`int`/`Fraction`, zero floats, zero bare `assert`s): verifies `DET-ORDER` temporal supersession, retraction semantics, order-invariance under non-binding insertion/permutation, `MGC3(ln 2)` exact threshold identity, `DISJOINTNESS_AUDIT` = 0 overlaps, probe parameter count `<= 8,192`, and exact rational replay tests.
   - `mutate_astra75.py` — Adversarial mutation suite (`>= 45` mutants covering `det_graph.py`, `MGC3(ln 2)`, disjointness guard, and manifest completeness; `100%` killed, `0` survivors, `0` misattributed).
   - `run_r4.py` — Full `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout & JSON, empty stderr, AST hygiene across all Python files).
3. Seal `PREREGISTRATION_GPU75.json` + `PREREGISTRATION_GPU75.sha256` + `SHA256SUMS.txt` BEFORE touching the GPU!

### Preregistered Kill Gates (Fail-Closed — Report Honestly, Never Move Goalposts!)
- **`KG-1` (Exactness & Hygiene):** `0` rational residual on `DET-ORDER` + `MGC3(ln 2)`, `100%` mutant kill rate (`>= 45` mut, `0` survivors), `3x R4` byte-identical, `0` backbone weight updates, `W_edge` params `<= 8,192`, `DISJOINTNESS_AUDIT`: **`0` entity / `0` relation / `0` 4-gram overlap** with all eval suites.
- **`KG-2` (DOC-FRAME-72 & Edit Supersession):**
  - Primary arm (`W_edge + DET-ORDER`): `DOC-FRAME-72` full **`>= 64/72`** (`>= 88.9%`, vs `50/72` in `ASTRA-74`), `0` order flips, `<= 2` decoys; AND `edit_stress` **`>= 180/216`** (`>= 83.3%`, vs `42/216` in `ASTRA-74`!).
  - Zero-weight reference arm (`MGC3(ln 2) + DET-ORDER`): report full paired comparison cleanly!
- **`KG-3` (Short Multi-Hop & 512K OOD Scaling):**
  - Primary arm (`W_edge + DET-ORDER`): `T1–T3` **`>= 540/648`** (`>= 83.3%`, vs `320/648` in `ASTRA-74`), `OOD-58` **`>= 330/360`** (`>= 91.7%`, vs `316/360` `MGC3(ln 2)` and `279/360` primary in `ASTRA-74`), `OOD-512K` **`>= 66/72`**.
- **`KG-4` (Resource, Latency, Null & NVML Integrity):**
  - Peak PyTorch CUDA allocation **`<= 3,300 MiB`** with **`0 B` growth range** across `16K..512K`;
  - Mean query latency @ `524,288` tokens **`< 120 ms`** AND mean `edit_stress` latency **`< 150 ms`** (a **`>= 7×` speedup** over `ASTRA-74`'s `1,072.8 ms`!!);
  - `Scrambled_Null` **`<= 2/648`** (short) and **`<= 2/360`** (OOD);
  - Real `5 ms` NVML power telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + board-only disclaimer);
  - Clean GPU teardown: `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

### Phase 2 — Single Guarded RTX 3080 Run (ONE Pass Only!)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `PYTHONDONTWRITEBYTECODE=1`.
- Wrap the single GPU run with `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1800 -- ...`.
- In that SINGLE GPU pass:
  1. Extract frozen hidden features for synthetic train/val (`N_train + N_val`) and fit `W_edge` deterministically (`L2` $\lambda$ selected STRICTLY on synthetic val — NEVER touch eval suites during fitting!).
  2. Freeze `W_edge` and evaluate **Arm A1 (`FIXED + DET-ORDER`)**, **Arm A2 (`MGC3(ln 2) + DET-ORDER`)**, **Arm B (`W_edge + DET-ORDER`, sole primary)**, and **Scrambled_Null** across ALL suites (`DOC-FRAME-72`, `T1`, `T2`, `T3`, `edit_stress`, `OOD-58` at `16K..512K`) with full NVML telemetry + post-run disjoint error attribution (`AUDIT75.json`, same 7-bucket failure taxonomy as `ASTRA-74`!).
  3. Explicitly free CUDA tensors, call `gc.collect()` + `torch.cuda.empty_cache()`, verify `memory_allocated() == 0` and `nvidia-smi < 50 MiB`.
- Write complete, razor-honest report to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra75_det_order_wedge/ASTRA75_DET_ORDER_WEDGE_REPORT.md`
  plus `DELIVERY_SHA256SUMS.txt` verified with `sha256sum -c`.
